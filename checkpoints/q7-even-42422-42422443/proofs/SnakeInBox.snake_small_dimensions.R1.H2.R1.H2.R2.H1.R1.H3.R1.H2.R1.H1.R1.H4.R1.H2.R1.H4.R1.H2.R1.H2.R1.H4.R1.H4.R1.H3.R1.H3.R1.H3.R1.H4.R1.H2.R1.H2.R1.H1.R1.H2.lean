import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s31986 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3440973) (lf 882790193923866650) (lf 155655)) (node (lf 1318945) (lf 138547525812320) (lf 1318945) (lf 1318945)) (node (lf 5436416069) (lf 8486340043499488362550) (lf 5436416069) (lf 5436416069)) (node (lf 1892455) (lf 8191075021639542636556) (lf 1892455) (lf 1892455))) (node (node (lf 10403029131) (lf 3506559) (lf 8117504231320823922724) (lf 10403029131)) (node (lf 12416524453) (lf 981902372551442460) (lf 12416524453) (lf 12416524453)) (node (lf 13624729743) (lf 9298185951520720978006) (lf 13624729743) (lf 13624729743)) (node (lf 7449927727) (lf 7305586271203111387150) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 94566926254124) (lf 8117459212916736180292) (lf 14161240211)) (node (lf 12282388627) (lf 9298275992726942973982) (lf 12282388627) (lf 12282388627)) (node (lf 122610110882003) (lf 1022405086678351898) (lf 122610110882003) (lf 122610110882003)) (node (lf 2039929) (lf 8191048004439824875540) (lf 2039929) (lf 2039929))) (node (node (lf 837756402512576650) (lf 1026920779659116598) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1548349) (lf 9150404811357684154414) (lf 1548349) (lf 1548349)) (node (lf 53332555702301) (lf 1044959922616074328) (lf 53332555702301) (lf 53332555702301)) (node (lf 3211543) (lf 6125039690877872898070) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3440987) (lf 8117306070738196004896) (lf 1597579)) (node (lf 12013854883) (lf 981871586225405980) (lf 12013854883) (lf 12013854883)) (node (lf 6107537483) (lf 9298194941127789690934) (lf 6107537483) (lf 6107537483)) (node (lf 16712016103) (lf 76969975087116) (lf 16712016103) (lf 16712016103))) (node (node (lf 918813498284261508) (lf 117656670355484) (lf 999890383050096678) (lf 918813498284261508)) (node (lf 12550758563) (lf 1135033558256893980) (lf 12550758563) (lf 12550758563)) (node (lf 1712273) (lf 1135043453861691488) (lf 1712273) (lf 1712273)) (node (lf 811091) (lf 720654008926339086) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 837765197128482862) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 31339772698647) (lf 7527091331768779194412) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1022438072430329888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531562716496056) (lf 6936714443421567451156) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 33537319477269) (lf 102263507648570) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576148527) (lf 9150566940944269787182) (lf 34638576148527) (lf 34638576148527)) (node (lf 6376054815) (lf 5903624713299868942348) (lf 6376054815) (lf 6376054815)) (node (lf 3522851) (lf 7305739397988488773654) (lf 3522851) (lf 3522851)))) (node (node (node (lf 581639) (lf 3424615) (lf 936836688792502304) (lf 581639)) (node (lf 1368103) (lf 819750793317302300) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 1026922976333529146) (lf 51132458688525) (lf 51132458688525)) (node (lf 909355) (lf 8117414146134136815628) (lf 909355) (lf 909355))) (node (node (lf 11745353871) (lf 138547525812252) (lf 999920069864292400) (lf 11745353871)) (node (lf 103915460059277) (lf 9297942726354516951070) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832836819) (lf 1022399588314824718) (lf 14832836819) (lf 14832836819)) (node (lf 1859795) (lf 999877188910448654) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 100064618266676) (lf 3825410071) (lf 3825410071)) (node (lf 1107986675685179542) (lf 8043699245025388494892) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 16711885001) (lf 1130506871703568422) (lf 16711885001) (lf 16711885001)) (node (lf 909375) (lf 828743699457835028) (lf 909375) (lf 909375))) (node (node (lf 18144022421519) (lf 1026932871938015237) (lf 18144022421519) (lf 18144022421519)) (node (lf 1597507) (lf 1135007169977434164) (lf 1597507) (lf 1597507)) (node (lf 6510338081) (lf 675616913140924428) (lf 6510338081) (lf 6510338081)) (node (lf 3244337) (lf 6125039693076896153626) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3424633) (lf 747687702258040868) (lf 1187973)) (node (lf 8486322024707362447494) (lf 138546787024924) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 121510062301325) (lf 1026932871938179148) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 8191327223218675843084) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715085) (lf 94566925893676) (lf 990895278289043516) (lf 10805715085)) (node (lf 96218744414351) (lf 9297996769550045495326) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098999269854691524) (lf 1022438071625023508) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2023543) (lf 6124994653782087483412) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 125353386082356) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 9150611975841031946284) (lf 16711622809) (lf 16711622809)) (node (lf 121510733373595) (lf 138002668585022) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 7969930269934786052116) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614550798358) (lf 1026940568519524357) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8412634141899923931268) (lf 119853210615860) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892579) (lf 7674539165976971395084) (lf 1892579) (lf 1892579)) (node (lf 3309881) (lf 846761396367917082) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 990876586591371290) (lf 286739)) (node (lf 10625473221738958618640) (lf 1135032458745249797) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 7047094345) (lf 9298077847537477845046) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563297027211302) (lf 738667308863750156) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476787339) (lf 94566925828124) (lf 91263626248230) (lf 11476787339)) (node (lf 1400875) (lf 119853210615836) (lf 1400875) (lf 1400875)) (node (lf 114362766901390) (lf 1035947767908532314) (lf 114362766901390) (lf 114362766901390)) (node (lf 1933544) (lf 8191029986742780477454) (lf 1933544) (lf 1933544))) (node (node (lf 29139004497941) (lf 1026915281966759980) (lf 8191327260602071187536) (lf 29139004497941)) (node (lf 33538930286629) (lf 9150368781461153497132) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804653084887) (lf 137999044558874) (lf 135804653084887) (lf 135804653084887)) (node (lf 113643491687329514818043960) (lf 720657307461222420) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 981886983751221386) (lf 1135007170581987382) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 33539064438813) (lf 837765194645454894) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353243) (lf 5534662810227242549260) (lf 16980353243) (lf 16980353243)) (node (lf 3326231) (lf 7674566193072293806102) (lf 3326231) (lf 3326231)))) (node (node (node (lf 7158066364012550996100) (lf 3277151) (lf 87965091364896) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 94561490010140) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758980291) (lf 8486421110491804434490) (lf 13758980291) (lf 13758980291)) (node (lf 15638241481) (lf 990868890009862156) (lf 15638241481) (lf 15638241481))) (node (node (lf 1171471) (lf 8926265372) (lf 990893079265738800) (lf 1171471)) (node (lf 26941055131661) (lf 7527046288075924013086) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 1022398488668962828) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 7969714093854136991758) (lf 2023669) (lf 2023669))) (node (node (lf 100615985488019) (lf 981880385204600878) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855638) (lf 8412535047308448284716) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 1044959918857977888) (lf 1777753) (lf 1777753)) (node (lf 2056379) (lf 6789149498030877360148) (lf 2056379) (lf 2056379))) (node (node (lf 51131384602653) (lf 1026922978682372154) (lf 51131384602653) (lf 51131384602653)) (node (lf 4228341807) (lf 1116988373153349678) (lf 4228341807) (lf 4228341807)) (node (lf 14967070879) (lf 6789068428839538032652) (lf 14967070879) (lf 14967070879)) (node (lf 3309861) (lf 846759197478977558) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3441003) (lf 1044923081460006944) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 981880382318559260) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132458639373) (lf 8486529196882861523002) (lf 51132458639373) (lf 51132458639373)) (node (lf 13355938164704931299370) (lf 972854491232059404) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 2214731791) (lf 963857190736281630) (lf 1044936275599540280) (lf 2214731791)) (node (lf 1062952877763674276) (lf 1116979577059967006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14832787605) (lf 1022405085873045518) (lf 14832787605) (lf 14832787605)) (node (lf 2007157) (lf 846754799432466446) (lf 2007157) (lf 2007157))) (node (node (lf 5972893717) (lf 112155286732805) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813337) (lf 9150503889449974857772) (lf 31339772813337) (lf 31339772813337)) (node (lf 52233044189211) (lf 16844832816) (lf 52233044189211) (lf 52233044189211)) (node (lf 1024097) (lf 7969840197942238478356) (lf 1024097) (lf 1024097))) (node (node (lf 52229017165839) (lf 1135019265209892940) (lf 52229017165839) (lf 52229017165839)) (node (lf 13624713411) (lf 1026922976333217844) (lf 13624713411) (lf 13624713411)) (node (lf 6510321745) (lf 7674521151578461880332) (lf 6510321745) (lf 6510321745)) (node (lf 3424565) (lf 720660606935629850) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1253521) (lf 3375485) (lf 90164114620452) (lf 1253521)) (node (lf 3288670247) (lf 1116992771199516700) (lf 3288670247) (lf 3288670247)) (node (lf 130305886822541) (lf 8486529206778466173004) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 5903624714399380570126) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 837764092583575557) (lf 990899676335603774) (lf 1204243)) (node (lf 11745411214) (lf 8043744273325080887326) (lf 11745411214) (lf 11745411214)) (node (lf 1098999269451923604) (lf 1130488178931875862) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974951) (lf 8117243013746342936596) (lf 974951) (lf 974951))) (node (node (lf 50029859676187) (lf 138546787024901) (lf 50029859676187) (lf 50029859676187)) (node (lf 11584834534455804051498) (lf 9298276000423524368428) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 9224371956933029675162) (lf 138003608223806) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3260685) (lf 8560262109091584475156) (lf 3260685) (lf 3260685))) (node (node (lf 122606352326811) (lf 1117012563415990362) (lf 122606352326811) (lf 122606352326811)) (node (lf 12027736550504451858438) (lf 1135026961187029044) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 57731139018789) (lf 8559982881516640485388) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473723) (lf 999883785980215322) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 8117459189826991996954) (lf 1335429)) (node (lf 88521290481808) (lf 1135033558861054054) (lf 88521290481808) (lf 88521290481808)) (node (lf 14564270279) (lf 981884780768084022) (lf 14564270279) (lf 14564270279)) (node (lf 1108013067185963174) (lf 8191093036038052151308) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 7453250302387237781643) (lf 3489890311) (lf 1044926379994775590) (lf 7453250302387237781643)) (node (lf 3959775243) (lf 125351037239324) (lf 3959775243) (lf 3959775243)) (node (lf 1712209) (lf 9150612001129799385178) (lf 1712209) (lf 1712209)) (node (lf 15839592656) (lf 6789095451536813932558) (lf 15839592656) (lf 15839592656))) (node (node (lf 10182836931263069331460) (lf 1035922481355735084) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 93089501971846011145191444) (lf 918828887084269612) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415255) (lf 1130525562596212762) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641238745) (lf 7305631310497920057364) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129505521691) (lf 918836587625283642) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570810925) (lf 8043699246124900122670) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034775) (lf 6789041407241773760524) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 738672806421889046) (lf 3440925) (lf 3440925)))) (node (node (node (lf 565253) (lf 3375461) (lf 8117396142730743578656) (lf 565253)) (node (lf 88255274414891845003001860) (lf 963864884028997660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794251) (lf 963872581281824826) (lf 1794251) (lf 1794251)) (node (lf 16712016041) (lf 7305739392490930634764) (lf 16712016041) (lf 16712016041))) (node (node (lf 9961448981879765196806) (lf 125353386082332) (lf 936852081955274800) (lf 9961448981879765196806)) (node (lf 33538124849165) (lf 8412490003615593103390) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794259) (lf 1130491476795719692) (lf 1794259) (lf 1794259)) (node (lf 2007219) (lf 738668408375377934) (lf 2007219) (lf 2007219))) (node (node (lf 6715326495144419672198) (lf 1026916381478387758) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101717107859607) (lf 7896044227642150830124) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 124805576114212) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 139104664395965) (lf 828743699055116308) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 51131384569869) (lf 1135009369605242938) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228309023) (lf 9298194936729743179822) (lf 4228309023) (lf 4228309023)) (node (lf 53332690051153) (lf 7674512144379207122956) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375405) (lf 990874387568115734) (lf 3375405) (lf 3375405)))) (node (node (node (lf 598041) (lf 3285391) (lf 7969930276531855818784) (lf 598041)) (node (lf 127005338443943) (lf 1116988373152940060) (lf 127005338443943) (lf 127005338443943)) (node (lf 100344827939109294114897932) (lf 9298194943326812946490) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941675) (lf 7969876222341210996748) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 86867861291015) (lf 7969930289725995352120) (lf 3288473613)) (node (lf 1062952877763625100) (lf 7896026205547059920926) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14832836757) (lf 1022424877082640398) (lf 14832836757) (lf 14832836757)) (node (lf 8389566517) (lf 936826793187852302) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780631) (lf 117656804573236) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 9298122878036193493036) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12765570287955625000986) (lf 1022424879901212728) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3227907) (lf 936830091722735636) (lf 3227907) (lf 3227907))) (node (node (lf 52228882915351) (lf 117656804655190) (lf 52228882915351) (lf 52228882915351)) (node (lf 55530236715075) (lf 963882476215304244) (lf 55530236715075) (lf 55530236715075)) (node (lf 53332287299617) (lf 5903651734897633214476) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 8117288053041151606810) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646745) (lf 3473789) (lf 8117396144929766834212) (lf 1646745)) (node (lf 3825541157) (lf 1035930175722176540) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132620) (lf 981902372954128470) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941677) (lf 8117234003248553295886) (lf 1941677) (lf 1941677))) (node (node (lf 10134659219) (lf 918828887084204039) (lf 990906273405468734) (lf 10134659219)) (node (lf 1369121227842846736) (lf 9150566932148176764958) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 52232775721031) (lf 137998776123414) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798647) (lf 693635709696950292) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590957989897410068490) (lf 837769595309211702) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11584834533905444192282) (lf 95663954493486) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1810525) (lf 1022438074846249028) (lf 1810525) (lf 1810525)) (node (lf 3244303) (lf 693636809208578070) (lf 3244303) (lf 3244303))) (node (node (lf 87421577519247) (lf 125353386082400) (lf 87421577519247) (lf 87421577519247)) (node (lf 127008023044291) (lf 138546787385396) (lf 127008023044291) (lf 127008023044291)) (node (lf 130307766132933) (lf 6789122472035066576908) (lf 130307766132933) (lf 130307766132933)) (node (lf 3547567) (lf 8191183115727181119514) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 8191327230915257237530) (lf 1335431)) (node (lf 11208532131) (lf 774706000279355420) (lf 11208532131) (lf 11208532131)) (node (lf 14564335817) (lf 1116992771199860790) (lf 14564335817) (lf 14564335817)) (node (lf 57731273498697) (lf 8117315066942334484492) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000833945388945089052676) (lf 102263507337244) (lf 882796790993633318) (lf 81000833945388945089052676)) (node (lf 11611234443) (lf 1035953265466703900) (lf 11611234443) (lf 11611234443)) (node (lf 12396644407632368042000) (lf 1117018059967332448) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958515) (lf 7969687072256372719630) (lf 958515) (lf 958515))) (node (node (lf 84022336846697872777953286) (lf 1135001673023848492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1499191) (lf 1035922479140732972) (lf 1499191) (lf 1499191)) (node (lf 135804653068439) (lf 124805307678752) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933528) (lf 8191075026037589147668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 33537051025421) (lf 981886979388424197) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091067) (lf 8043744282121173909550) (lf 16980091067) (lf 16980091067)) (node (lf 53332690001951) (lf 8117206980551277395980) (lf 53332690001951) (lf 53332690001951)) (node (lf 3490079) (lf 82467533226006) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1613957) (lf 3506533) (lf 8117414157129253093408) (lf 1613957)) (node (lf 8412490009117514285188) (lf 1035922479140667420) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 981886979791339578) (lf 1679437) (lf 1679437)) (node (lf 893003) (lf 8191183108030599725068) (lf 893003) (lf 893003))) (node (node (lf 11745239183) (lf 136348502523932) (lf 118753161887792) (lf 11745239183)) (node (lf 90673421238057828838834188) (lf 6715398556030482104350) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 990868890479984652) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 8117315068041846112270) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 1116988374160179246) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 828762948696850582) (lf 8486340038001930223660) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12691900407449987383320) (lf 1022439172210409508) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1139548161054572732) (lf 972858889278455828) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 18144022454295) (lf 981896877879017548) (lf 18144022454295) (lf 18144022454295)) (node (lf 12617973920) (lf 963870381587218484) (lf 12617973920) (lf 12617973920)) (node (lf 6510338137) (lf 8559955859918876213260) (lf 6510338137) (lf 6510338137)) (node (lf 3522861) (lf 8191246163922941165590) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1187975) (lf 3424627) (lf 8191327234213792120864) (lf 1187975)) (node (lf 127005875364007) (lf 6442876956) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 9298122895628379537484) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056363) (lf 8191246158425383026700) (lf 2056363) (lf 2056363))) (node (node (lf 5436219409) (lf 1134993976576671774) (lf 8191345261806441168952) (lf 5436219409)) (node (lf 26941189316623) (lf 7896044219945569435678) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443482309) (lf 1022407285298987028) (lf 16443482309) (lf 16443482309)) (node (lf 2040053) (lf 8191291195521168441358) (lf 2040053) (lf 2040053))) (node (node (lf 12416393365) (lf 8926265396) (lf 12416393365) (lf 12416393365)) (node (lf 16711622839) (lf 9298140892434703007788) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350227) (lf 1022438074309378108) (lf 122610379350227) (lf 122610379350227)) (node (lf 3178761) (lf 1044916484390240276) (lf 3178761) (lf 3178761))) (node (node (lf 34636696838159) (lf 1117010364392734806) (lf 34636696838159) (lf 34636696838159)) (node (lf 125907840311491) (lf 981902372551442484) (lf 125907840311491) (lf 125907840311491)) (node (lf 827491) (lf 6789095450437302304780) (lf 827491) (lf 827491)) (node (lf 3178809) (lf 6936714446720102334490) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1006739467) (lf 3383707) (lf 8191201135623248773156) (lf 1006739467)) (node (lf 7046897705) (lf 112156629106716) (lf 7046897705) (lf 7046897705)) (node (lf 14027415695) (lf 1026938369496318038) (lf 14027415695) (lf 14027415695)) (node (lf 16980484301) (lf 6124994650483552600078) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403111059) (lf 981879282806915077) (lf 1044953867785797694) (lf 10403111059)) (node (lf 3959857203) (lf 1116979577060327454) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 1130524462816133142) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130743) (lf 7305604288900155785236) (lf 16712130743) (lf 16712130743))) (node (node (lf 120407194820747) (lf 981884783385329718) (lf 120407194820747) (lf 120407194820747)) (node (lf 1126003273486450842) (lf 8043600166933097791534) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 68725718605901) (lf 1022439174492110918) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227925) (lf 7674539171474529533974) (lf 3227925) (lf 3227925))) (node (node (lf 999887088878043286) (lf 136348368306272) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 4899528773) (lf 7527109351664846848054) (lf 4899528773) (lf 4899528773)) (node (lf 130307497435301) (lf 7305631306099873546252) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227975) (lf 7674692296060883664922) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 891797393312825370) (lf 155659)) (node (lf 18144022470681) (lf 1035953267547095140) (lf 18144022470681) (lf 18144022470681)) (node (lf 5973286981) (lf 9150422830154240180278) (lf 5973286981) (lf 5973286981)) (node (lf 57731273252903) (lf 8560009903114404757516) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11476770955) (lf 3539327) (lf 8117540260117842952228) (lf 11476770955)) (node (lf 15637749925) (lf 117654187327516) (lf 15637749925) (lf 15637749925)) (node (lf 14966939791) (lf 9298194958719975735382) (lf 14966939791) (lf 14966939791)) (node (lf 909359) (lf 7674521152677973508110) (lf 909359) (lf 909359))) (node (node (lf 7748434236364146507923) (lf 94564442800135) (lf 8191345268403510935620) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 6715398563727063498796) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748167) (lf 1130491477735243802) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121032793) (lf 8559982885914686996500) (lf 8121032793) (lf 8121032793))) (node (node (lf 981871590588432522) (lf 1035927978779656246) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 33539064504365) (lf 9297978763947629002798) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057693) (lf 1130525567025397852) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227927) (lf 720658406972850198) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335443) (lf 3473755) (lf 747685502295261216) (lf 1335443)) (node (lf 12013887651) (lf 86867861291036) (lf 12013887651) (lf 12013887651)) (node (lf 6107521091) (lf 9298276005921082507318) (lf 6107521091) (lf 6107521091)) (node (lf 15638257865) (lf 891789696731316236) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 117656804573212) (lf 846777889042399280) (lf 7527046280383705464964)) (node (lf 12550758539) (lf 1135043453861691420) (lf 12550758539) (lf 12550758539)) (node (lf 14027432137) (lf 9298194966416557129828) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 6936696425724523053070) (lf 811059) (lf 811059))) (node (node (lf 100615985504407) (lf 837765197262700590) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307680295) (lf 7896026213243641315372) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076770979996205891734) (lf 1130524463487221792) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121530463204868280) (lf 738671706910261268) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 51129505521685) (lf 102263641866298) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576148511) (lf 9298140893534214635566) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393756520478) (lf 6051198665889813790732) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3195173) (lf 7969822184643240591382) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1171591) (lf 3457383) (lf 972865486348337184) (lf 1171591)) (node (lf 30239724199971) (lf 837765192095219740) (lf 30239724199971) (lf 30239724199971)) (node (lf 51132727140421) (lf 1035930175722487866) (lf 51132727140421) (lf 51132727140421)) (node (lf 811083) (lf 8191201122429109239820) (lf 811083) (lf 811083))) (node (node (lf 6420178585566483398790) (lf 774706006386376734) (lf 972878680487870520) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 819741997224329246) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564352197) (lf 1130485979371716622) (lf 14564352197) (lf 14564352197)) (node (lf 1859763) (lf 828740400922951694) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 102258474123269) (lf 5972893719) (lf 5972893719)) (node (lf 1107986125593821334) (lf 918828888426643500) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711884953) (lf 137999849865254) (lf 16711884953) (lf 16711884953)) (node (lf 778303) (lf 8117396136133673811988) (lf 778303) (lf 778303))) (node (node (lf 34636831121431) (lf 1026932874152804428) (lf 34636831121431) (lf 34636831121431)) (node (lf 4765294659) (lf 918836583665713204) (lf 4765294659) (lf 4765294659)) (node (lf 53332555800657) (lf 6789077436038792790028) (lf 53332555800657) (lf 53332555800657)) (node (lf 3260721) (lf 720660605996105754) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3449251) (lf 8560036937906308562980) (lf 1253509)) (node (lf 8486322024707295297670) (lf 837769590141796380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130306155323533) (lf 1035940071327137868) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693613) (lf 8191345237617185357836) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 94567060111404) (lf 999902477678002236) (lf 14026940557)) (node (lf 11745444006) (lf 918821191845249054) (lf 11745444006) (lf 11745444006)) (node (lf 990910679371776148) (lf 1130524462681915412) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 991351) (lf 6789077440436839301140) (lf 991351) (lf 991351))) (node (node (lf 7969822190145161576596) (lf 126452763508788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1116994424628641944) (lf 9298185928430976794668) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 122610245066907) (lf 138003205521470) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 8117504222524730900500) (lf 3178765) (lf 3178765))) (node (node (lf 86441664369572614550798350) (lf 1026940570734198874) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 1026940568519524404) (lf 1630279) (lf 1630279)) (node (lf 1859779) (lf 7969687071156861091852) (lf 1859779) (lf 1859779)) (node (lf 3359035) (lf 84666556481562) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 999883785980330010) (lf 77978150488493595035746308)) (node (lf 10625756950164884619280) (lf 1135032459349426276) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047159881) (lf 963870382258569270) (lf 7047159881) (lf 7047159881)) (node (lf 135805324288199) (lf 7674584201973245181964) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13624270987) (lf 94567060045852) (lf 972868784883105830) (lf 13624270987)) (node (lf 3154485291) (lf 1026940568519524380) (lf 3154485291) (lf 3154485291)) (node (lf 122059750981774) (lf 1117012562409160794) (lf 122059750981774) (lf 122059750981774)) (node (lf 15839592656) (lf 5903651735997144842254) (lf 15839592656) (lf 15839592656))) (node (node (lf 83417800140907063963435012) (lf 1026915279751708679) (lf 8191345275000580702288) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 9297942734051098345516) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610110881943) (lf 1022424877887946778) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905775456473) (lf 6789122476433113088020) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 18143888236565) (lf 1135007170716205110) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860077) (lf 8412553062806469427246) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353229) (lf 5903597691702104670220) (lf 16980353229) (lf 16980353229)) (node (lf 3195163) (lf 7969714098252183502870) (lf 3195163) (lf 3195163)))) (node (node (node (lf 106501) (lf 3318163) (lf 936836688792387616) (lf 106501)) (node (lf 55528894341157) (lf 819749693805658140) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698520779) (lf 9150503897146556252218) (lf 14698520779) (lf 14698520779)) (node (lf 15638241449) (lf 999876089398820876) (lf 15638241449) (lf 15638241449))) (node (node (lf 81604190059559036492267526) (lf 9060483100) (lf 999900278654697520) (lf 81604190059559036492267526)) (node (lf 33538393350181) (lf 7895981169550786134046) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586627) (lf 1022401787203895308) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 8117288046444081840142) (lf 2056437) (lf 2056437))) (node (node (lf 118208171532435) (lf 95666437881902) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730988573316399126) (lf 8486322023603420708908) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348809) (lf 1022408385884373028) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 747678906165018644) (lf 2072701) (lf 2072701))) (node (node (lf 33537050976269) (lf 1035930177937129530) (lf 33537050976269) (lf 33537050976269)) (node (lf 4228341791) (lf 1135002771931267118) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 6936642381429482881036) (lf 14967038111) (lf 14967038111)) (node (lf 3211559) (lf 8191201127926667378710) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598023) (lf 3457387) (lf 7674728328156437577760) (lf 598023)) (node (lf 88859811120682653817520134) (lf 95663954444316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 9150611983537613340730) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1941731) (lf 990868890009976844) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 981871589111578654) (lf 7969885253729721565240) (lf 3288473615)) (node (lf 1062944631225090188) (lf 1134993975837884446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14161584277) (lf 1130491476929937422) (lf 14161584277) (lf 14161584277)) (node (lf 8121131109) (lf 8191201123528620867598) (lf 8121131109) (lf 8121131109))) (node (node (lf 5972959257) (lf 112159112134708) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136309) (lf 8043744281021662281772) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278171) (lf 124807723647024) (lf 51133398278171) (lf 51133398278171)) (node (lf 991329) (lf 8117414150532183326740) (lf 991329) (lf 991329))) (node (node (lf 52231030448159) (lf 1135019265344110668) (lf 52231030448159) (lf 52231030448159)) (node (lf 14161600707) (lf 1035930175722176564) (lf 14161600707) (lf 14161600707)) (node (lf 53332555735073) (lf 7969669056758351577100) (lf 53332555735073) (lf 53332555735073)) (node (lf 3473717) (lf 7305631313796454940698) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1384593) (lf 3391869) (lf 936838887815643172) (lf 1384593)) (node (lf 3825541159) (lf 1135007169977434140) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 9150621000632472748108) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941733) (lf 6124985643284297842702) (lf 1941733) (lf 1941733))) (node (node (lf 1543675923) (lf 837764097616855084) (lf 990900775847247934) (lf 1543675923)) (node (lf 96218677297294) (lf 963857188119035934) (lf 96218677297294) (lf 96218677297294)) (node (lf 1098999269854576788) (lf 1022405086409916438) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 974935) (lf 8191029990041315360788) (lf 974935) (lf 974935))) (node (node (lf 50031738724379) (lf 138547391594548) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 819750793317351470) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9224371956933029609626) (lf 1022425980218163268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293453) (lf 8191345242015231868948) (lf 3293453) (lf 3293453))) (node (node (lf 88521357582479) (lf 1135026961791287386) (lf 88521357582479) (lf 88521357582479)) (node (lf 127008023060679) (lf 125351037239348) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 6051252709085342334988) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506491) (lf 6936804518712649908250) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 8117504225823265783834) (lf 1597573)) (node (lf 1335331) (lf 1135033558995271782) (lf 1335331) (lf 1335331)) (node (lf 15638012103) (lf 9298140897932261146678) (lf 15638012103) (lf 15638012103)) (node (lf 1108012517094375590) (lf 6936723446222775697420) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 9060122652) (lf 828753595062485030) (lf 1155085)) (node (lf 11745468587) (lf 126450683084828) (lf 11745468587) (lf 11745468587)) (node (lf 12396644407632368042000) (lf 9298185953719744233562) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974965) (lf 6936669404126758780942) (lf 974965) (lf 974965))) (node (node (lf 83572884127876) (lf 1116987274514333740) (lf 83572884127876) (lf 83572884127876)) (node (lf 93091568025198314593337380) (lf 963864884029063212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976631447) (lf 1022408385615937568) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641238713) (lf 7674566191972782178324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15944730714125) (lf 963872580610506757) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 918829987938271278) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510338139) (lf 6936615359831718608908) (lf 6510338139) (lf 6510338139)) (node (lf 3473693) (lf 8191093041535610290198) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1155205) (lf 3391845) (lf 846764695037116448) (lf 1155205)) (node (lf 88255274414894044227608580) (lf 981879282806915100) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1663115) (lf 8486466146488078221370) (lf 1663115) (lf 1663115)) (node (lf 9150634525732254580904) (lf 7674674273965792755724) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 87420906365067) (lf 126452763508764) (lf 990895278289027120) (lf 87420906365067)) (node (lf 90671650296583557193433100) (lf 9150359766565317345310) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1728707) (lf 1022420478901846028) (lf 1728707) (lf 1728707)) (node (lf 2056439) (lf 8191093037137563779086) (lf 2056439) (lf 2056439))) (node (node (lf 7895918115861830975622) (lf 1026916381612605486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135802102669479) (lf 8043618180232095678508) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498008) (lf 137999715647524) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 139104127525053) (lf 846758097833033748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280076) (lf 1135009369739460666) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228243487) (lf 9298276001523035996206) (lf 4228243487) (lf 4228243487)) (node (lf 6510338141) (lf 7969660049559096819724) (lf 6510338141) (lf 6510338141)) (node (lf 3440941) (lf 999881586957074454) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598057) (lf 3482023) (lf 8117504229121800667168) (lf 598057)) (node (lf 127005875314855) (lf 1135002771930857500) (lf 127005875314855) (lf 127005875314855)) (node (lf 121510062301387) (lf 9298276008120105762874) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859787) (lf 8117450174931155845132) (lf 1859787) (lf 1859787))) (node (node (lf 5435957261) (lf 86870479077406) (lf 8117504242315940200504) (lf 5435957261)) (node (lf 1433647) (lf 8043600158137004769310) (lf 1433647) (lf 1433647)) (node (lf 16443449541) (lf 1130525561790906382) (lf 16443449541) (lf 16443449541)) (node (lf 7852564533) (lf 972855590743687182) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 119852807651333) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 981879283209945132) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765570287955624935450) (lf 1130524465097834552) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3416479) (lf 972858889278570516) (lf 3416479) (lf 3416479))) (node (node (lf 34636696870927) (lf 1026938371710943318) (lf 34636696870927) (lf 34636696870927)) (node (lf 55530505183301) (lf 112156629106740) (lf 55530505183301) (lf 55530505183301)) (node (lf 6510288929) (lf 6051225687487578062860) (lf 6510288929) (lf 6510288929)) (node (lf 3473719) (lf 8191075029336124031002) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646761) (lf 3506557) (lf 846766894060372004) (lf 1646761)) (node (lf 7046766629) (lf 1116994970222805020) (lf 7046766629) (lf 7046766629)) (node (lf 8707854107422429315212) (lf 8412697199984778100822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484325) (lf 8191020979543525720078) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403094675) (lf 918828891043889196) (lf 999913472794427454) (lf 10403094675)) (node (lf 1369121227708629008) (lf 9298140884738121613342) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 52232775720983) (lf 1022424877619511318) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 6789095454835348815892) (lf 7986667575) (lf 7986667575))) (node (node (lf 102815008776339) (lf 918834388467810358) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648923) (lf 1026916379263402030) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817037) (lf 1022439174357893188) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260687) (lf 6789095455934860443670) (lf 3260687) (lf 3260687))) (node (node (lf 122606218076311) (lf 126452763508832) (lf 122606218076311) (lf 122606218076311)) (node (lf 15503909063) (lf 1135032458745249844) (lf 15503909063) (lf 15503909063)) (node (lf 130307766132901) (lf 6936696424625011425292) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178821) (lf 846761396502233114) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3342681) (lf 8191345245313766752282) (lf 1597575)) (node (lf 11476967587) (lf 783713199668314140) (lf 11476967587) (lf 11476967587)) (node (lf 15638077641) (lf 1135007169977778230) (lf 15638077641) (lf 15638077641)) (node (lf 15638257893) (lf 8191102043237306908684) (lf 15638257893) (lf 15638257893))) (node (node (lf 81000834017446539126980612) (lf 102263641554972) (lf 891803990382592038) (lf 81000834017446539126980612)) (node (lf 11745452195) (lf 1117018059967332380) (lf 11745452195) (lf 11745452195)) (node (lf 1712333) (lf 1135032458745249888) (lf 1712333) (lf 1712333)) (node (lf 974947) (lf 8117261024846317568014) (lf 974947) (lf 974947))) (node (node (lf 84023517438318590189256710) (lf 1135001673158066220) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 1116987273641361452) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 137999447212064) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521933496) (lf 8560009907512451268628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237069837) (lf 981886982274367546) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 963865984212058158) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338079) (lf 8190993956846249820172) (lf 6510338079) (lf 6510338079)) (node (lf 3522847) (lf 990874387568001046) (lf 3522847) (lf 3522847)))) (node (node (node (lf 122887) (lf 3539301) (lf 8191201133424225517600) (lf 122887)) (node (lf 1026913085091496068) (lf 1116987273641295900) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132727140427) (lf 8486484160886587736122) (lf 51132727140427) (lf 51132727140427)) (node (lf 892971) (lf 846753699920838668) (lf 892971) (lf 892971))) (node (node (lf 96217938911371) (lf 138546786828293) (lf 120952453578800) (lf 96217938911371)) (node (lf 90673421238059478307602444) (lf 6862972508620426952734) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 1022438071088152588) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 8191102044336818536462) (lf 2056419) (lf 2056419))) (node (node (lf 1253401) (lf 1135002772535476270) (lf 1253401) (lf 1253401)) (node (lf 1107986675685277862) (lf 9150422824656682041388) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14564384969) (lf 137999849750566) (lf 14564384969) (lf 14564384969)) (node (lf 1139548160517701820) (lf 990873288056373268) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 18144022454287) (lf 112159112298572) (lf 18144022454287) (lf 18144022454287)) (node (lf 1540256) (lf 981884780365135924) (lf 1540256) (lf 1540256)) (node (lf 53332690018337) (lf 5903633720499123699724) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440943) (lf 8191291199919214952470) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1253511) (lf 3473779) (lf 8560262115688654241824) (lf 1253511)) (node (lf 6715398561535624495238) (lf 125351036878876) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 121510062301381) (lf 981896875395989580) (lf 121510062301381) (lf 121510062301381)) (node (lf 1663147) (lf 7969930265536739541004) (lf 1663147) (lf 1663147))) (node (node (lf 9731956877) (lf 783720902088310828) (lf 8560280143281303289912) (lf 9731956877)) (node (lf 34637904994319) (lf 8043618172535514284062) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832672917) (lf 1022418280415428628) (lf 14832672917) (lf 14832672917)) (node (lf 16980549861) (lf 8191327224318187470862) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 9060483124) (lf 14563877013) (lf 14563877013)) (node (lf 136901614297257) (lf 1026915279752134700) (lf 136901614297257) (lf 136901614297257)) (node (lf 122610379350219) (lf 1130524465366270012) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 7305793440084505690132) (lf 3211529) (lf 3211529))) (node (node (lf 52228882882575) (lf 1135024762768031830) (lf 52228882882575) (lf 52228882882575)) (node (lf 15369543875) (lf 117654187327540) (lf 15369543875) (lf 15369543875)) (node (lf 843875) (lf 6936669403027247153164) (lf 843875) (lf 843875)) (node (lf 3211577) (lf 738675005445144602) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1812045835) (lf 3408255) (lf 990882084149510180) (lf 1812045835)) (node (lf 11342766245) (lf 1026932871938015260) (lf 11342766245) (lf 11342766245)) (node (lf 14966988999) (lf 1035945568885276758) (lf 14966988999) (lf 14966988999)) (node (lf 16980484269) (lf 675618012652552206) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013723795) (lf 981879285692973100) (lf 999920069864292414) (lf 12013723795)) (node (lf 3959873587) (lf 1134993975838244894) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1022439171270885398) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 7674539170375017906196) (lf 16577781975) (lf 16577781975))) (node (node (lf 120409073901723) (lf 100064484393014) (lf 120409073901723) (lf 120409073901723)) (node (lf 1126003273486385306) (lf 819750796135940142) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 51133398229021) (lf 1044959921408114758) (lf 51133398229021) (lf 51133398229021)) (node (lf 3277077) (lf 7969687076654419230742) (lf 3277077) (lf 3277077))) (node (node (lf 999887088878043278) (lf 136347495694343) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5436416071) (lf 8043618185729653817398) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229124) (lf 7674566187574735667212) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260743) (lf 7969840201240773361690) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286731) (lf 3490125) (lf 936833390257618970) (lf 286731)) (node (lf 18144022470673) (lf 1035953267681312868) (lf 18144022470673) (lf 18144022470673)) (node (lf 7047028805) (lf 9297996782744185028662) (lf 7047028805) (lf 7047028805)) (node (lf 108203214782563847118798918) (lf 6125057699778824273932) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624254603) (lf 86870478536732) (lf 8191345250811324891172) (lf 13624254603)) (node (lf 15637881001) (lf 1117010363385823260) (lf 15637881001) (lf 15637881001)) (node (lf 14966907023) (lf 9298276023513268551766) (lf 14966907023) (lf 14966907023)) (node (lf 15906709713) (lf 7969669057857863204878) (lf 15906709713) (lf 15906709713))) (node (node (lf 1220629) (lf 94567060471852) (lf 8117540278809540624454) (lf 1220629)) (node (lf 12550824083) (lf 6862972516317008347180) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748119) (lf 1022420479841370138) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121032761) (lf 6051252713483388846100) (lf 8121032761) (lf 8121032761))) (node (node (lf 981886983952621714) (lf 1035927978913873974) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504349) (lf 7896044228741662457902) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725718491165) (lf 1044959923018727518) (lf 68725718491165) (lf 68725718491165)) (node (lf 3277079) (lf 6936696430122569564182) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597587) (lf 3490139) (lf 747685503234785312) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1116979577059786780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6107521035) (lf 918836585008037946) (lf 6107521035) (lf 6107521035)) (node (lf 15638257833) (lf 936825693676109836) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828891447050372) (lf 119852807454725) (lf 101159230963760) (lf 918828891447050372)) (node (lf 6862972516324592599178) (lf 6715389548831227346974) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432081) (lf 9298276031209849946212) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 720654009865863182) (lf 679987) (lf 679987))) (node (node (lf 118208171548823) (lf 918829990421299246) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307581975) (lf 8043600165833586163756) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1022439171941974048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072827) (lf 7231862348601457147924) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477261) (lf 1026922976333217797) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228341815) (lf 1026916379263762478) (lf 4228341815) (lf 4228341815)) (node (lf 14967070935) (lf 6124985642184786214924) (lf 14967070935) (lf 14967070935)) (node (lf 3227941) (lf 8117396137233185439766) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1237127) (lf 3359083) (lf 990879885126254624) (lf 1237127)) (node (lf 56628540203047) (lf 918829986595848220) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 1116994970223116346) (lf 44535388872717) (lf 44535388872717)) (node (lf 811051) (lf 882782497342472204) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 819742002660163614) (lf 990893079265787960) (lf 1187857)) (node (lf 130304812884133) (lf 963857187447668766) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564352149) (lf 1022401787338113038) (lf 14564352149) (lf 14564352149)) (node (lf 1728691) (lf 8117396132835138928654) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 102263507337268) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 8412634126500250615852) (lf 1515577) (lf 1515577)) (node (lf 1117012018962432152) (lf 1022424878693253158) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1720439936224313406) (lf 846758097967349780) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 52229017165847) (lf 1117004866700378188) (lf 52229017165847) (lf 52229017165847)) (node (lf 5570650179) (lf 981886979388424244) (lf 5570650179) (lf 5570650179)) (node (lf 6510321753) (lf 6936651388628737638412) (lf 6510321753) (lf 6510321753)) (node (lf 3309873) (lf 6789122479731647971354) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3187075) (lf 828752495148138532) (lf 1384581)) (node (lf 1384489) (lf 981884780365135900) (lf 1384489) (lf 1384489)) (node (lf 130306960629957) (lf 1117004865827766348) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 5534689832924518449166) (lf 8389501005) (lf 8389501005))) (node (node (lf 14027071633) (lf 819749699107340332) (lf 1044938474622795836) (lf 14027071633)) (node (lf 96218677297294) (lf 9150503881753393463326) (lf 96218677297294) (lf 96218677297294)) (node (lf 1098999269854691476) (lf 1022439171136667668) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 8121147495) (lf 6936651393026784149524) (lf 8121147495) (lf 8121147495))) (node (node (lf 1269787) (lf 126452897726516) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 124809334456382) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 8117540251321749930004) (lf 3195149) (lf 3195149))) (node (node (lf 88521357615255) (lf 1026940570868416602) (lf 88521357615255) (lf 88521357615255)) (node (lf 12027664485213765386246) (lf 1035947767908483124) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859747) (lf 8117261023746805940236) (lf 1859747) (lf 1859747)) (node (lf 3391803) (lf 972862187813339162) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3260753) (lf 1044919782925123610) (lf 1138821)) (node (lf 10805829785) (lf 1135032459483644004) (lf 10805829785) (lf 10805829785)) (node (lf 13490512069) (lf 8486466144289054965814) (lf 13490512069) (lf 13490512069)) (node (lf 128108608413863) (lf 7969732107153134878732) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 95666571690012) (lf 990883183661023270) (lf 11476885643)) (node (lf 3959791659) (lf 1117012562409111580) (lf 3959791659) (lf 3959791659)) (node (lf 122059750949006) (lf 1135026961187078234) (lf 122059750949006) (lf 122059750949006)) (node (lf 1933520) (lf 6125012664882062114830) (lf 1933520) (lf 1933520))) (node (node (lf 10182728842672787832836) (lf 1026915282100977708) (lf 8191345279398627213400) (lf 10182728842672787832836)) (node (lf 31339638464533) (lf 819749693805723692) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415303) (lf 1022438072027676698) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 6936696429023057936404) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888236557) (lf 918836583665713157) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860061) (lf 9150422825756193669166) (lf 68723570860061) (lf 68723570860061)) (node (lf 138553297944780) (lf 6051171644292049518604) (lf 138553297944780) (lf 138553297944780)) (node (lf 3244315) (lf 8117288050842128351254) (lf 3244315) (lf 3244315)))) (node (node (node (lf 172037) (lf 3473761) (lf 990879885126139936) (lf 172037)) (node (lf 88253503491431971867082756) (lf 837764092583575580) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758980235) (lf 9298077849736501100602) (lf 13758980235) (lf 13758980235)) (node (lf 136904835899593) (lf 6936804511016068513804) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9961376916589078724614) (lf 125351036682245) (lf 1044936275599491120) (lf 9961376916589078724614)) (node (lf 26941055082509) (lf 8043555122140730982430) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586579) (lf 1130488178260787212) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 8191075022739054264334) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 95666572099630) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107957927) (lf 9297978762848117375020) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1022418281489170468) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389369917) (lf 7231871355800711905300) (lf 8389369917) (lf 8389369917))) (node (node (lf 51129237020685) (lf 1116994971095728186) (lf 51129237020685) (lf 51129237020685)) (node (lf 34638307647519) (lf 9150611976940543574062) (lf 34638307647519) (lf 34638307647519)) (node (lf 122610177982622) (lf 666609714825691148) (lf 122610177982622) (lf 122610177982622)) (node (lf 3227943) (lf 936831191234363414) (lf 3227943) (lf 3227943)))) (node (node (node (lf 598021) (lf 3506539) (lf 8117450185926272122912) (lf 598021)) (node (lf 100616656707747) (lf 1026916379263352860) (lf 100616656707747) (lf 100616656707747)) (node (lf 100344827939109294114947084) (lf 9298185936127558189114) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056429) (lf 999876089398935564) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 86867861291013) (lf 8117459206319666413624) (lf 5435957263)) (node (lf 1062952877763674252) (lf 6863008537417445982238) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14832836805) (lf 1130494775464869902) (lf 14832836805) (lf 14832836805)) (node (lf 8121131061) (lf 882783596854099982) (lf 8121131061) (lf 8121131061))) (node (node (lf 5973155865) (lf 112159246352436) (lf 5973155865) (lf 5973155865)) (node (lf 11511025036863824265240) (lf 963864884700430380) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 52232909905995) (lf 124809468690480) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 8191201126827155750932) (lf 3162371) (lf 3162371))) (node (node (lf 17044242358287) (lf 981902375437156438) (lf 17044242358287) (lf 17044242358287)) (node (lf 8338874188302428700867) (lf 1116994970222805044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321697) (lf 8117243009348296425484) (lf 6510321697) (lf 6510321697)) (node (lf 3522869) (lf 7674566195271317061658) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646737) (lf 3416479) (lf 990882084149395492) (lf 1646737)) (node (lf 7046766631) (lf 981886979388424220) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 9298194953222417596492) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2072813) (lf 6936642382528994508814) (lf 2072813) (lf 2072813))) (node (node (lf 1812111379) (lf 837764097751072812) (lf 999907975236206654) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 9298122870339612098590) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1761367) (lf 1130491477466808342) (lf 1761367) (lf 1761367)) (node (lf 974903) (lf 5903651739295679725588) (lf 974903) (lf 974903))) (node (node (lf 50031738740763) (lf 138547525812276) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455803985946) (lf 837765192095268910) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 9224362949183415074970) (lf 1022431477776384068) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383))) (node (node (lf 122606352326807) (lf 1135026961925505114) (lf 122606352326807) (lf 122606352326807)) (node (lf 14430036163) (lf 126450683084852) (lf 14430036163) (lf 14430036163)) (node (lf 107598678076773038304280612) (lf 6125039685380314759180) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522875) (lf 828746997992718362) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138823) (lf 3178841) (lf 8191291202118238208026) (lf 1138823)) (node (lf 2617548835) (lf 1135043454465704056) (lf 2617548835) (lf 2617548835)) (node (lf 14027399365) (lf 1026920777310273590) (lf 14027399365) (lf 14027399365)) (node (lf 1908841) (lf 747674508118507532) (lf 1908841) (lf 1908841))) (node (node (lf 42334217805837) (lf 100064618266652) (lf 8560118003799113007142) (lf 42334217805837)) (node (lf 11611234467) (lf 136347495694364) (lf 11611234467) (lf 11611234467)) (node (lf 1513254010118275088) (lf 9298276025712291807322) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 958563) (lf 693632412101591054) (lf 958563) (lf 958563))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 1237015) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 981879282806980652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1022420480244023328) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641107641) (lf 7969714097152671875092) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537051025429) (lf 963872583764852794) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 9150503890549486485550) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690034719) (lf 639588117061419020) (lf 53332690034719) (lf 53332690034719)) (node (lf 3490077) (lf 8117315072439892623382) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1220741) (lf 3424613) (lf 7674692299359418548256) (lf 1220741)) (node (lf 125905692598437) (lf 94564442800156) (lf 125905692598437) (lf 125905692598437)) (node (lf 14698504387) (lf 9150548933142830039098) (lf 14698504387) (lf 14698504387)) (node (lf 909421) (lf 7969822179145682452492) (lf 909421) (lf 909421))) (node (node (lf 96217938927759) (lf 126452897726492) (lf 999902477677985840) (lf 96217938927759)) (node (lf 90673421238059478307651620) (lf 9297933719155262193694) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1728659) (lf 76972458229772) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 6936723447322287325198) (lf 2023651) (lf 2023651))) (node (node (lf 7896026202252887867526) (lf 1035923580867362862) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669463) (lf 837764095133827116) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900403601495359512) (lf 1022424878559035428) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1139548161054703836) (lf 81368021598228) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 963882479369502796) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685090977) (lf 837769590141796404) (lf 12685090977) (lf 12685090977)) (node (lf 53332690051105) (lf 8117234002149041668108) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457325) (lf 8191237156723686408214) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760605869320014184452) (lf 3359091) (lf 8191291205416773091360) (lf 79791760605869320014184452)) (node (lf 100617059360931) (lf 102258474123292) (lf 100617059360931) (lf 100617059360931)) (node (lf 114912724082829) (lf 963882476886474828) (lf 114912724082829) (lf 114912724082829)) (node (lf 1859755) (lf 7969885229540465754124) (lf 1859755) (lf 1859755))) (node (node (lf 3288604689) (lf 1116979578067157022) (lf 8117540271112959230008) (lf 3288604689)) (node (lf 26941189349391) (lf 819742000042917918) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564237461) (lf 1022401787740766228) (lf 14564237461) (lf 14564237461)) (node (lf 16980582645) (lf 990869989521604622) (lf 16980582645) (lf 16980582645))) (node (node (lf 14563877015) (lf 119855693643828) (lf 14563877015) (lf 14563877015)) (node (lf 12416639145) (lf 8412697176895033917484) (lf 12416639145) (lf 12416639145)) (node (lf 12765561280206010400794) (lf 1022424880169648188) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3514795) (lf 990873288056487956) (lf 3514795) (lf 3514795))) (node (node (lf 52228882915343) (lf 1026938371845161046) (lf 52228882915343) (lf 52228882915343)) (node (lf 11953832472922519257092) (lf 1035940071326974004) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510223393) (lf 6125012663782550487052) (lf 6510223393) (lf 6510223393)) (node (lf 3506487) (lf 8560009910810986151962) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7379454317793767374980) (lf 3539325) (lf 7674692301558441803812) (lf 7379454317793767374980)) (node (lf 3825606697) (lf 1135009369000722460) (lf 3825606697) (lf 3825606697)) (node (lf 14027415751) (lf 9150566962934502342742) (lf 14027415751) (lf 14027415751)) (node (lf 15906676941) (lf 5682272792713718054926) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013707411) (lf 963864887183458348) (lf 990910671452045374) (lf 12013707411)) (node (lf 1466419) (lf 1026907583170740254) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1022425977131155478) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 6936669407425293664276) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 963870384741597238) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916399583387) (lf 6863008546213539004462) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057755) (lf 1044959921273897028) (lf 68725987057755) (lf 68725987057755)) (node (lf 3178773) (lf 6936669408524805292054) (lf 3178773) (lf 3178773))) (node (node (lf 122606218076303) (lf 126452897726560) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466154191170060422) (lf 1135033558256894004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644005) (lf 720652910354235404) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195205) (lf 7231970438291049119770) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 6125057710773940551712) (lf 1204363)) (node (lf 12013838499) (lf 819741997224149020) (lf 12013838499) (lf 12013838499)) (node (lf 15638143177) (lf 9150611981338590085174) (lf 15638143177) (lf 15638143177)) (node (lf 136904835916005) (lf 828739301008605196) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81000834017453136398098436) (lf 112155286536197) (lf 972868784883220518) (lf 81000834017453136398098436)) (node (lf 12550791339) (lf 1135032458745249820) (lf 12550791339) (lf 12550791339)) (node (lf 14027432081) (lf 1117019159478976608) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 8191048001141289992206) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 95666437521454) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 1135001672419278892) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1022424878290599968) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1121531563521802424) (lf 6125057704176870785044) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 51131384569883) (lf 981886982408585274) (lf 51131384569883) (lf 51131384569883)) (node (lf 16980091053) (lf 9298122879135705120814) (lf 16980091053) (lf 16980091053)) (node (lf 6376087639) (lf 5534689831825006821388) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 999881586956959766) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3359079) (lf 882793492458749984) (lf 188423)) (node (lf 1026915284114751620) (lf 1135001672419213340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 51132458688581) (lf 9150566947541339553850) (lf 51132458688581) (lf 51132458688581)) (node (lf 909411) (lf 7674692288364302270476) (lf 909411) (lf 909411))) (node (node (lf 10671480971) (lf 138547391594524) (lf 122052099424304) (lf 10671480971)) (node (lf 103915460059301) (lf 783713203023888414) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 1130524462145044492) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 78069486714894) (lf 2056403) (lf 2056403))) (node (node (lf 1677910037) (lf 1135002772669693998) (lf 1677910037) (lf 1677910037)) (node (lf 1107986675685277846) (lf 9297996777246626889772) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 16711885015) (lf 1130504672680280102) (lf 16711885015) (lf 16711885015)) (node (lf 974959) (lf 999880487445331988) (lf 974959) (lf 974959))) (node (node (lf 34636831121435) (lf 112156629106695) (lf 34636831121435) (lf 34636831121435)) (node (lf 1507488) (lf 100062001020980) (lf 1507488) (lf 1507488)) (node (lf 6510338129) (lf 6051207673089068548108) (lf 6510338129) (lf 6510338129)) (node (lf 3178801) (lf 8191345243114743496726) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384583) (lf 3506547) (lf 8191345248612301635616) (lf 1384583)) (node (lf 8486285992611741450374) (lf 126450682724380) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912724033677) (lf 9150566957436944203852) (lf 114912724033677) (lf 114912724033677)) (node (lf 1126029664382959786) (lf 8117504218126684389388) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 10805715087) (lf 783720902222528556) (lf 882808885621538876) (lf 10805715087)) (node (lf 34637770711055) (lf 837756398552432670) (lf 34637770711055) (lf 34637770711055)) (node (lf 16443482261) (lf 1022420479438716948) (lf 16443482261) (lf 16443482261)) (node (lf 2072821) (lf 8191345238716696985614) (lf 2072821) (lf 2072821))) (node (node (lf 12416458905) (lf 125351036878853) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297241) (lf 1116987273641721900) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610379350171) (lf 1130525564877914172) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 8560172037099036901396) (lf 3227913) (lf 3227913))) (node (node (lf 52231030431767) (lf 119855693693018) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 1035945568885194804) (lf 125907840344261) (lf 125907840344261)) (node (lf 811043) (lf 693631312589963276) (lf 811043) (lf 811043)) (node (lf 3227961) (lf 747682204699901978) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1812062219) (lf 3441023) (lf 999889283538468900) (lf 1812062219)) (node (lf 12416524455) (lf 1117004865827602460) (lf 12416524455) (lf 12416524455)) (node (lf 14027382927) (lf 1117010363385905238) (lf 14027382927) (lf 14027382927)) (node (lf 15906480301) (lf 6936651389728249266190) (lf 15906480301) (lf 15906480301))) (node (node (lf 14161207443) (lf 981879285827190828) (lf 1044956066809086014) (lf 14161207443)) (node (lf 12550856883) (lf 9298185920734395400222) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038939215151174) (lf 1130525562327777302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 7969687075554907602964) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 100064618610742) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 8412535048407959912494) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 68725718605853) (lf 1044959922079203408) (lf 68725718605853) (lf 68725718605853)) (node (lf 3293461) (lf 8117261029244364079126) (lf 3293461) (lf 3293461))) (node (node (lf 999887088878010510) (lf 136348502524000) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 5973286983) (lf 837769592691966006) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041039229092) (lf 7969714092754625363980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 8117414153830718210074) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 548875) (lf 3178833) (lf 972862187813453850) (lf 548875)) (node (lf 53328528793629) (lf 1117018060839911524) (lf 53328528793629) (lf 53328528793629)) (node (lf 5973352521) (lf 918834385984782390) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798886) (lf 6936714439023520940044) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403045515) (lf 94560953008133) (lf 828753594659766310) (lf 10403045515)) (node (lf 1044936279962468516) (lf 1135024762163740700) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 122059750981830) (lf 1026940568519573594) (lf 122059750981830) (lf 122059750981830)) (node (lf 15839592656) (lf 8117243010447808053262) (lf 15839592656) (lf 15839592656))) (node (node (lf 29139004465171) (lf 1026915279751708677) (lf 8117540284307098763344) (lf 29139004465171)) (node (lf 837769598262853778) (lf 783720899605282860) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610110881991) (lf 1130506870898262042) (lf 122610110881991) (lf 122610110881991)) (node (lf 8120901689) (lf 6125039689778361270292) (lf 8120901689) (lf 8120901689))) (node (node (lf 981886983952621706) (lf 1135007169977434117) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570860085) (lf 8043618181331607306286) (lf 68723570860085) (lf 68723570860085)) (node (lf 14832853197) (lf 5460875833932270125068) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 720658407912374294) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597603) (lf 3539291) (lf 8117315077937450762272) (lf 1597603)) (node (lf 1351717) (lf 1134993975837704220) (lf 1351717) (lf 1351717)) (node (lf 1679563) (lf 8412634134196832010298) (lf 1679563) (lf 1679563)) (node (lf 16712016101) (lf 972854491231944716) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891648401540) (lf 119855693643804) (lf 936849882931986480) (lf 918828891648401540)) (node (lf 1417261) (lf 6862963501421172195358) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 9298276032309361573990) (lf 1728595) (lf 1728595)) (node (lf 13651122103079349665842) (lf 7674566188674247294990) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 118209782161559) (lf 963865986695086126) (lf 118209782161559) (lf 118209782161559)) (node (lf 93696104730989123407855654) (lf 819749696624312364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1130525562998865952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056411) (lf 8117306064141126238228) (lf 2056411) (lf 2056411))) (node (node (lf 51129505521677) (lf 1026922978548154426) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638576082975) (lf 1035923578652721198) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245099679) (lf 666609713886167052) (lf 122610245099679) (lf 122610245099679)) (node (lf 3260709) (lf 8191183113528157863958) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1368199) (lf 3391851) (lf 999887084515213344) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 963865983540641820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 51132727140365) (lf 1135009369001033786) (lf 51132727140365) (lf 51132727140365)) (node (lf 614443) (lf 936825693676224524) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 837756401169678366) (lf 999900278654746680) (lf 1140973581)) (node (lf 130304812884109) (lf 86867861471262) (lf 130304812884109) (lf 130304812884109)) (node (lf 14832787653) (lf 1130488178395004942) (lf 14832787653) (lf 14832787653)) (node (lf 9224480056518695862450) (lf 8191183109130111352846) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410069) (lf 102263641554996) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 8486421102795223040044) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 124807186710576) (lf 1794139) (lf 1794139)) (node (lf 1024121) (lf 7674692292762348781588) (lf 1024121) (lf 1024121))) (node (node (lf 34636831121423) (lf 1135019264605519877) (lf 34636831121423) (lf 34636831121423)) (node (lf 13356277955) (lf 102261024309300) (lf 13356277955) (lf 13356277955)) (node (lf 53332555800609) (lf 675616914080448524) (lf 53332555800609) (lf 53332555800609)) (node (lf 3375413) (lf 6936696432321592819738) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3219847) (lf 846766893926055972) (lf 1646725)) (node (lf 2751782949) (lf 100062001020956) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1135019264605683788) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 5682263785514463297550) (lf 8389500973) (lf 8389500973))) (node (node (lf 936836693155233932) (lf 819749699241558060) (lf 7969930291925018607676) (lf 936836693155233932)) (node (lf 11745443982) (lf 9298077834343338311710) (lf 11745443982) (lf 11745443982)) (node (lf 1098997070428668052) (lf 1022401787874983958) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 8121147447) (lf 675621312126959636) (lf 8121147447) (lf 8121147447))) (node (node (lf 32437673631771) (lf 136348368306228) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115739) (lf 9298194935630231552044) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675210) (lf 138003473989694) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 8191327227616722354196) (lf 3244301) (lf 3244301))) (node (node (lf 88521357615247) (lf 1117012563281772634) (lf 88521357615247) (lf 88521357615247)) (node (lf 12027736542807803314182) (lf 1117012562409111604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 8191048000041778364428) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 990876586591256602) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 8117450182627737239578) (lf 1204357)) (node (lf 10805829777) (lf 1117019160485757030) (lf 10805829777) (lf 10805829777)) (node (lf 14027399367) (lf 9298122883533751631926) (lf 14027399367) (lf 14027399367)) (node (lf 1108013067185963206) (lf 8117306059743079727116) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 13624369291) (lf 8925904924) (lf 999890383049981990) (lf 13624369291)) (node (lf 3959808043) (lf 1135026961187029020) (lf 3959808043) (lf 3959808043)) (node (lf 122059348295822) (lf 8486529214475047567450) (lf 122059348295822) (lf 122059348295822)) (node (lf 1900752) (lf 693632411162066958) (lf 1900752) (lf 1900752))) (node (node (lf 10182836929063844724740) (lf 1035922481221517356) (lf 8560289170271767347292) (lf 10182836929063844724740)) (node (lf 33538661720085) (lf 837764092583641132) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441649815) (lf 1130524463084568602) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 720657308400746516) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477275) (lf 918836587491065914) (lf 33537319477275) (lf 33537319477275)) (node (lf 33538661785629) (lf 9297996778346138517550) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 6124958620587021942796) (lf 1826911) (lf 1826911)) (node (lf 3375389) (lf 8191075027137100775446) (lf 3375389) (lf 3375389)))) (node (node (node (lf 303109) (lf 3514795) (lf 828750296527601696) (lf 303109)) (node (lf 88255274378863047984037892) (lf 918828887084204060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 8043744288718243676218) (lf 1663171) (lf 1663171)) (node (lf 16712016073) (lf 828739301411323916) (lf 16712016073) (lf 16712016073))) (node (node (lf 9961448974183116652550) (lf 125353251864604) (lf 103358254252080) (lf 9961448974183116652550)) (node (lf 33538393350157) (lf 774706003769131038) (lf 33538393350157) (lf 33538393350157)) (node (lf 1761491) (lf 1022405085738827788) (lf 1761491) (lf 1761491)) (node (lf 2007251) (lf 6936714440123032567822) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 1026916379263352837) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 7527109346167288709164) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987498056) (lf 1022420480512458788) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 14020088509751603462204) (lf 8117315071340380995604) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 51131384569877) (lf 1116994971229945914) (lf 51131384569877) (lf 51131384569877)) (node (lf 4228309039) (lf 9298185929530488422446) (lf 4228309039) (lf 4228309039)) (node (lf 53332690051161) (lf 7305577262904345001996) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260711) (lf 972859988790198294) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598033) (lf 3539307) (lf 8117459193125526880288) (lf 598033)) (node (lf 100617059377319) (lf 1035923578652311580) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939107644646129676) (lf 9150620990736868098106) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941707) (lf 1044912086343729164) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 86870344859678) (lf 8191246182614638837816) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 7527091324072197799966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443482329) (lf 137998239252494) (lf 16443482329) (lf 16443482329)) (node (lf 8389566565) (lf 891790796243058702) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 117656670355508) (lf 10268893333) (lf 10268893333)) (node (lf 94300641405253634983526424) (lf 9150548925446248644652) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12765570287955625001034) (lf 1022420481854636088) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195139) (lf 882786895388983316) (lf 3195139) (lf 3195139))) (node (node (lf 34636696870935) (lf 117656670437462) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 1135009369000722484) (lf 1613893) (lf 1613893)) (node (lf 6510288977) (lf 8191029985643268849676) (lf 6510288977) (lf 6510288977)) (node (lf 3408183) (lf 7969714100451206758426) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384601) (lf 3441021) (lf 999889283538354212) (lf 1384601)) (node (lf 3288670245) (lf 102261024309276) (lf 3288670245) (lf 3288670245)) (node (lf 8707800064226900869260) (lf 9298276018015710412876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941709) (lf 666610814337318926) (lf 1941709) (lf 1941709))) (node (node (lf 1812127763) (lf 918828890909671468) (lf 972891874627551294) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 981871586628550686) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232775721043) (lf 1130494776001740822) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798679) (lf 6125012668180596998164) (lf 7986798679) (lf 7986798679))) (node (node (lf 85232590831888008332066826) (lf 837769595174993974) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11584825526706189451290) (lf 963865983540690990) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9224371956382669815962) (lf 1022435875822960708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211535) (lf 6125012669280108625942) (lf 3211535) (lf 3211535))) (node (node (lf 122606352326799) (lf 125353251864672) (lf 122606352326799) (lf 122606352326799)) (node (lf 15503777987) (lf 136347495694388) (lf 15503777987) (lf 15503777987)) (node (lf 107598678076771388835266596) (lf 720652909414711308) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3350935) (lf 8117396139432208695322) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 8117540254620284813338) (lf 1204359)) (node (lf 87650737709102135901454371) (lf 1135043454599921784) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012101) (lf 1035927976699232310) (lf 15638012101) (lf 15638012101)) (node (lf 66527500755045) (lf 7969741114352389636108) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 80999653353768227677749252) (lf 102258473926661) (lf 846767993571999782) (lf 80999653353768227677749252)) (node (lf 12550774955) (lf 138546787385372) (lf 12550774955) (lf 12550774955)) (node (lf 1513262256791027728) (lf 1035953265466703968) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 958547) (lf 7674539167076483022862) (lf 958547) (lf 958547))) (node (node (lf 47832447049751) (lf 1135001672419213317) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025196665124454420) (lf 94564442865708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 1130506871300915232) (lf 122609976533143) (lf 122609976533143)) (node (lf 136904835801273) (lf 8117288049742616723476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 51129237069845) (lf 963872583899070522) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685107373) (lf 9298077843139431333934) (lf 12685107373) (lf 12685107373)) (node (lf 6510338135) (lf 7969633027961332547596) (lf 6510338135) (lf 6510338135)) (node (lf 3408159) (lf 8191102048734865047574) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1351813) (lf 3457381) (lf 7969840204539308245024) (lf 1351813)) (node (lf 774711505958748292) (lf 1026915279751708700) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14698504331) (lf 9298122885732774887482) (lf 14698504331) (lf 14698504331)) (node (lf 893027) (lf 8117396131735627300876) (lf 893027) (lf 893027))) (node (node (lf 10671497359) (lf 136348368306204) (lf 114354578505776) (lf 10671497359)) (node (lf 90673421238059478307651596) (lf 783713200071098398) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 1022424876948422668) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 7305658328797149446158) (lf 2023635) (lf 2023635))) (node (node (lf 7896026205551489900678) (lf 1116988374025961518) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 100617327796375) (lf 8412553061706957799468) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048137830297584074776) (lf 1130524463755657252) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1139548161054703804) (lf 936830091722620948) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1302559) (lf 981896874993221637) (lf 1302559) (lf 1302559)) (node (lf 1540280) (lf 918834384642424884) (lf 1540280) (lf 1540280)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506477) (lf 8117459187627968741398) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1106053) (lf 3391859) (lf 8117540257918819696672) (lf 1106053)) (node (lf 127005875298467) (lf 119852807651356) (lf 127005875298467) (lf 127005875298467)) (node (lf 112713566560397) (lf 9150548943038434689100) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056395) (lf 8117459182130410602508) (lf 2056395) (lf 2056395))) (node (node (lf 5436088337) (lf 1134993976442454046) (lf 8191327247407931654200) (lf 5436088337)) (node (lf 34637904994343) (lf 9297978755151535980574) (lf 34637904994343) (lf 34637904994343)) (node (lf 16443449493) (lf 1022405086275698708) (lf 16443449493) (lf 16443449493)) (node (lf 16712114405) (lf 999877188910563342) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780629) (lf 119855827861556) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 9150566939844758159404) (lf 12416639129) (lf 12416639129)) (node (lf 12765570287405265141786) (lf 1022435875286089788) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3383707) (lf 999880487445446676) (lf 3383707) (lf 3383707))) (node (node (lf 52231030431771) (lf 1035945571099918422) (lf 52231030431771) (lf 52231030431771)) (node (lf 13758931139) (lf 1117004865827602484) (lf 13758931139) (lf 13758931139)) (node (lf 106389051217826615441096736) (lf 693631311650439180) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3522871) (lf 6789140494130157486106) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3359103) (lf 8117414159328276348964) (lf 1138699)) (node (lf 7046832169) (lf 981896874993221660) (lf 7046832169) (lf 7046832169)) (node (lf 14966989003) (lf 9298140915524447191126) (lf 14966989003) (lf 14966989003)) (node (lf 15906676909) (lf 5903633721598635327502) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161191059) (lf 963864887317676076) (lf 999917870841004094) (lf 14161191059)) (node (lf 3691421747) (lf 1035914782559698974) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 1022435872735952918) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 693635710636474388) (lf 16712130775) (lf 16712130775))) (node (node (lf 102815008776331) (lf 981884783251111990) (lf 102815008776331) (lf 102815008776331)) (node (lf 1126003273486450858) (lf 7527091332868290822190) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 53332555816989) (lf 1022435875957178438) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195157) (lf 693636810148102166) (lf 3195157) (lf 3195157))) (node (node (lf 720663361889681550) (lf 136347495694341) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1646665) (lf 1135043453861691444) (lf 1646665) (lf 1646665)) (node (lf 128108474179749) (lf 7231844329804901122060) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162439) (lf 7305757414586021543962) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 738678303980027936) (lf 1335435)) (node (lf 11476983971) (lf 963857187447488540) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 9298185933928534933558) (lf 1663051) (lf 1663051)) (node (lf 128108608659625) (lf 846753699786522636) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 774698310208405636) (lf 112159112134684) (lf 990883183661137958) (lf 774698310208405636)) (node (lf 11745452171) (lf 1117019159478976540) (lf 11745452171) (lf 11745452171)) (node (lf 1712329) (lf 1135033558256894048) (lf 1712329) (lf 1712329)) (node (lf 974899) (lf 6125039686479826386958) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279848181766) (lf 819750798753185838) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638441930775) (lf 6863008545114027376684) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 1022425977802244128) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9187586568371679461560) (lf 738671705970737172) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 18143888187405) (lf 102261024309253) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551150198956) (lf 981880382721572910) (lf 138551150198956) (lf 138551150198956)) (node (lf 6376087583) (lf 5682263784414951669772) (lf 6376087583) (lf 6376087583)) (node (lf 3277089) (lf 828744798969462806) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3408231) (lf 891800691847708704) (lf 319495)) (node (lf 1026915284316102788) (lf 95661001654300) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 42336231399437) (lf 9298140900131284402234) (lf 42336231399437) (lf 42336231399437)) (node (lf 909387) (lf 7969840193544191967244) (lf 909387) (lf 909387))) (node (node (lf 11745222795) (lf 138546786828295) (lf 127550328651824) (lf 11745222795)) (node (lf 95119232770189) (lf 8486285987109820284958) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 1022439170599796748) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 990869989521489934) (lf 2056371) (lf 2056371))) (node (node (lf 2214797335) (lf 100064484048948) (lf 2214797335) (lf 2214797335)) (node (lf 9076626847213796245654) (lf 7896125292435443646508) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384921) (lf 1022420480646676518) (lf 14564384921) (lf 14564384921)) (node (lf 909407) (lf 6936804515414115024916) (lf 909407) (lf 909407))) (node (node (lf 52229017165851) (lf 112159246516300) (lf 52229017165851) (lf 52229017165851)) (node (lf 12617973920) (lf 1035927976698888244) (lf 12617973920) (lf 12617973920)) (node (lf 53332689952801) (lf 6124994649384040972300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8560289131788860375062) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3252619) (lf 6789149506826970382372) (lf 1646727)) (node (lf 8486322021408760414342) (lf 136347495333916) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 130306960662733) (lf 9298140910026889052236) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389501029) (lf 8117540246923703418892) (lf 8389501029) (lf 8389501029))) (node (node (lf 14026940559) (lf 94561490010117) (lf 972880879511126076) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 9150422816960100646942) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16443285653) (lf 1022424877485293588) (lf 16443285653) (lf 16443285653)) (node (lf 2007269) (lf 5903633724897170210836) (lf 2007269) (lf 2007269))) (node (node (lf 14563942553) (lf 125353251864628) (lf 14563942553) (lf 14563942553)) (node (lf 16711622825) (lf 1135001672419639340) (lf 16711622825) (lf 16711622825)) (node (lf 121510733439131) (lf 124807723647038) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260681) (lf 8117459186528457113620) (lf 3260681) (lf 3260681))) (node (node (lf 52231030431759) (lf 119855827910746) (lf 52231030431759) (lf 52231030431759)) (node (lf 15369609413) (lf 1135024762163740724) (lf 15369609413) (lf 15369609413)) (node (lf 1876195) (lf 7305604284502109274124) (lf 1876195) (lf 1876195)) (node (lf 3277113) (lf 828746997589999642) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597722763) (lf 3473791) (lf 7969930278730879074340) (lf 9597722763)) (node (lf 15637749927) (lf 1135019264605519900) (lf 15637749927) (lf 15637749927)) (node (lf 14966988943) (lf 1135024762163822678) (lf 14966988943) (lf 14966988943)) (node (lf 909415) (lf 675618013592076302) (lf 909415) (lf 909415))) (node (node (lf 12013756563) (lf 94564442800133) (lf 1044957166320730174) (lf 12013756563)) (node (lf 12282388643) (lf 9298194927933650157598) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151126) (lf 1044959918186889238) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 8117261028144852451348) (lf 16577650871) (lf 16577650871))) (node (node (lf 120409073868939) (lf 1026920779524898870) (lf 120409073868939) (lf 120409073868939)) (node (lf 1126002723126591642) (lf 8486322024702932336686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 68725987057741) (lf 1022439175700070488) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162391) (lf 8191048005539336503318) (lf 3162391) (lf 3162391))) (node (node (lf 999886538786652302) (lf 138547391594592) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 7047028807) (lf 8412553067204515938358) (lf 7047028807) (lf 7047028807)) (node (lf 9003074083391570215076) (lf 8117288045344570212364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375437) (lf 8191201130125690634266) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p31986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefa5d7c6b30d5645bc38e854322de360c5d7868d13e31aac359871b0c5e18c44f8924781ca0ef24f8c74913e131ce2c98c72a48b08041de523b93ca278c03a49f193de27c403a516f9b062ebc34482850c5e18841b083590d1a1d24922916f13de48ea922c6590e52016406f924505ce35246678261174a0b646a1524598820e9460a5243999a34ec16d8d42a477196417180752476010c49992419a92350c16c8cce8f9f449c3e7523b86c21ca48b1923b13520ea4499475f8a7201543af8818a47b48f43ae523f880e052c2e885390932205e40b923d90be202a91dc659230e01d402182ea8f4b217c3d24d838c4e1a22649c0df00e92ebe3948c4d0e4e324c1c086bf0d662a740b58d830ae22ebc91d8c810b3a209468883a50756307c57e8359067a07b41de523b975e1c9c6498729189a2a740b586bf1a120e941d58c1f15fa0d648db4baf8e4e1ca45d781849ac314f429048258dd616742548551104a20bc3f5888106da061e3208744830b061c00e8184975f2ebc6b087272476324a6b0cbaf1b0607a468d8727193616342ea849b1ac148ee6b4859319352ebe3948c4d0d7e1acc32c83a507560ea460f8afd175e0d6417381f10679360e3938c930e52313454e816b0cb2326c2c985771b06343c6b383ab07522bf45d781f505cd48e6146838b06d948de1b6922f0aad48d61a1833b01f2054c09951ab84de08b2275c4312355138e27186af09d548ce90d856d0cba12fc25e8299052a00a2918c305060610a2917c7ed0fe2209a90cc6f3243146a639391a89023218c4085111896244428b4c16b0af645a2916d1f50cda2fda915c7f10fd91f4e3e9922990a6210a913c39f077546be1d291aea44b0bec1d18368a4470fcc3075221a2ae21a290fc4a90b22153a90ec16d0b2a154a90dc6530d8215b290cc1170655485e0c881a31ded472639491c8a42b126c2445213882e01d2908c42b0962161c2b6479f8f3e483e3af8054a22f1ca432d82a10546445a3eec85f0fb91f8641587e089ff12a427f520d8c1a18ca905c66f0d191d5e3ab87b0a41319bc343520790961922902c67110d710c432e442d8e521b141818305085a15ba1bfc7290ad21b141bf47538ea621aa901c2fd236d0dee394829d06f5480614e865ca3ff030424551fd8d621b14272481d90f220728fbd1fd23ee1ca436e91eea3fb0e648fb51fb80da01c410851f987e6444a8fbcbf723eb1d245f751f3822e3eca0f1c0a903c547c607c8138a3df19b439b51ed8e520bf41bb51eb8e520bf41bc51e9896612d401451e78e520dfa8f2c72902f64712292c6ff025e0d0a28fc5250d6e147a8f1c433085e00a28f0c5db0c11477e2f083f30df6184a8eec27f04f617f28e0c66d2381476e2f085e504b9476622691a70ffe1a84422c757108a19228ebc805105e1eda8eac61b0d11474e394837aa3a31ca439b86b106ed1d563aa8824a39f21b440f51cd811e05f4216c435005110a62168429005145368a6881ea39700940c151b3a36621f28e4c2fd06fd471e2f185e50051471625b85a70add200e4298802a38719f48c551c18e521b741cc8736a37f177c36d86730bf946f606091bb853a0b9a8dcc5df0cee462a8dbc6ff025e0cf28dac6c50a4d1eee3dd91b390c6210288ed11d0c9146c6324882310a6212a8a2d1450e8946be17d8368a35b0a3c17d8370a35712dc2b351a98dba162439a51a78a9e113440e88790ffd469640e887910d1468e06e83bca3430d4402a87df0ebf21443af519f806e09ec10c823aa33b03dc07a86c6a33704c437f8132a33300d41808112a2271bf488945018a02142436351978b9e125a8cac03502b201d28c9c60d082645f28c8c2190471463e0238293052a09728c6d03f07fe41228c5c729052e19728c4c26d04e640728bec04722f9461e023827d00e9461613a834ca30703cc0ac8112a30310ac32e5175a2ea0bb28bfc06d00d601648bec25f004e0fd28bdc049082601d28bcc0f3022545de04f80a10cfa0b2204fc033013d45d63df87a390ce1e8a8b6c04722d945c613d9170a2e70ed48575171808e086412f516f808e09f48b6c25f002201d23fbc8650fed1e5e3f2886d0f2d45ae3f187eb0eae1d5443488250aa2154c34b86390e5d4506210816b22821d5c3f1881d22d30dbc8b3c6a50aa945063c787ff228206ca8b2c7250ce61b6c39b516386be0d8403a51618dda0ec43a246378c6e18ec353836922bf216443187e6a2bb05ec8a35137875644dc8add1290e8920063d98801224a191c22751518b1245428acc17502f200a28abc8790fc5093617f8355049a0cea8aac24f05d1454e106812303f945462d4914f8e4e12c42b3514d8ea621ea8a5c12f03fd452637b871ca22b44542b751478e520a5c1cb837aa24b19a48925145a2520db2890c5d90da6198c89051438e520e6439b865106ed45062ea844ca27f1c9433d86dd073a1cda89ec5df0bf544ee3c1885f0ee144e637f86c6a26f0eac0b3913587120a341b6513382da0dc2898c11703c144be39384b70b4a10c42b3512d8e4e12dc2d284310add44ae2ef83df0bfd44a643d912790da1f92892c0950571448e17c8368a24308ac2f7511f8eda2194403511d90da211a88dc2fd0606097a43bc87910ed446604a81b2a22f15b488ac4bd097e00a2889c5e104b2184a888c5890acd) (ReplayFast.packedGroup 6 0x494e30a86888f6b214c3da524383263402891cfc31e12064c6f74fc1851e448a783cfc11bda064c78350e58c421bd430850dd8c421a227a7c6d90e353c76254859d0aa1391687285e921b9381601a8033007234ae7a7903d033e39125f9cbf305f226825f9c9a11256215e1478368908320dc6f981931f8d20de0c5819f1bb51f9628186c68f6700e42fd8a0b0bb21a2430a862114221ecc32a896b0da61f9480e89190cc608ac374867f0bda20c443c883d0c0e090417147e58f6625ac34486211422015c008803700ca24ec12e8841106e26243f282451a55210603280570d121884008825d127621044b5883797e638123d9c6890c42284430a80390bf6282c42b901d12323c744b5867f0dd2198c2ec86d30bda20c441a883710f2218c42987e3107a1ecc3e5860704820b8c144829d13620be41c192429e3b08ac4b548579e3a1a243108a110c2a00e42fd8a0b0bb2015c008806505aa24ec12e86810fca21044c486f1048a181c41e883f10f221b441888570c4228444c486f10c2a00e42fd8a0b0bb200d4019800f002200dc4b586d305ee17b43538663094e246416586d909ce0a5c3859251860e1b1a420c96b06b21be449d806500ae1a24310801104ba1f945088615007217ec50585d90da60cec1a082f505fa26c414788411232198c1c185ed106220d441b887910c6214c3f187b30f96490e1b782b9062e064c45e48418d02018c03088408fcb1a243108a110d02185401c85fb1416176492189890de20914303883f10da1f94928896aa48f0a3c9235251806600dc11582f712320b2c1688289052e0e044d8924787420da2921c6890c42284434080390bf6282c03180610df20d641a0896b04562464420c9ff04221ba4420812f0b2e276a78ec6890c42284430a80390bf6282c2ec8f1d203a246433186e90cfe25ac369822b0bda20c441b887910a620f43e5860704820eec1de82e307020d141ac829d0626493c4d85241862648f641b88530f95407601980371ebb0a4c1654f1d8d12188402b801100ca24ec12e923d1c0b1a243108a11006a00cc01b8ced1312091478e8e051eba407291ec93b12d62fce344862114221a0430a80390bf6282c2ec8033006e08ac48c82cb05a20a2414b838113620be467689890de209141d0860717e60da28afd15f0d4d3d760cf88bc86370c6c02a4f5b88fa1a1a796c03500723cb47ad86031eb934ee1ac833a99db0d641de493390f21f8c1b4484986b21be438d45fb8bbe17ea420c033006e0b441c0896b05960a2414b89b107521d1417c887b224e0da22fdc6d70c4e17ea16ac2d5006600dc34489330cb21a34165849b0c4218542ec87270d7a1acc3948ced0cc234ec4f589b114222464210828d0dd219fc32488491096218c4298841104618141f1842113fe15cc90f921d13b6235c2d58d3d8a7a147269dc661006a00e430a86bd0d5613a42b88ce90d9e1764666839104561cbc4fa85ec99df214c41b4ced93921d244dd4ce98e922402666c74912b1332e33f86048ebb217c3ae80549987125c91e805493eb20d4431886e9357054c03a42d585aa1a324c2c5430e3926064c08cd3198e145c0dc8cc2930307040dd8ce90a2e34424b6cd271a06332c28b81cd19d924d640a877f90ca1dfa16ac93312da1a2431089810d661aac16a871d094227d41ac80470cb2010c1728729199a26ac49a898507424902666c0470cb2010c1729247008e010c921824524a527d635986ab22c61c723bbc8670eed211e201853886371d943ad42d589421c5c31086310c2a1b3c32f85d90d7e1acc32c854300ea0114021804724a20b9419f924724a627d434086f1048a181c6668d3d1a7633bc41f884105b60b5418d886d10c6211c42b887d0c921a9c2a6874493eb1d244fa52538e9225f2928c7270e92277a923c749125926a6075811a92db1a2431889810d1a25b44d44d6382aa04c23eec7dd0f81350e3938a0d991a167463f4a0587ea123a4d4c6b30d561c744d486591a920ef40af80e500ea010c02382e7199e350c16c893c935326a4923807502be0ef24b6c68d130225b41ac89a90cb2281417380df22c528163948a05074a0ebc5c74a058e52283460249a98d7e1acc3948045008e26cc1a183a5131525b634487170d1a188431889330bce260432c836106b225b45029163230e010c509898b05ca26a449e4a058d1a196407180e501be0b2c8cf8d4905c6358c6a18d1b199e174c16c8baa92db179c11f924d123628144b6524f85f20bec5e0524990c61f428d9c6d322df218c42c86a68edb21943b64d338dd219fc2918d330a413506374867f09161224699c58f07c61d148d9860497e748a43f4476590ce1d925d7c3a5141b0ea45c14a05845634ca4f8c38b070e23824d4c2451a8524ce6c18981126618c434449818d661aac317868712c3106438c493393e245bc5d786590e521a3434486210e2e2834499896101c60b344c09249179126061c38bf292c325848b189a7070e257a4b0c9a9070e2582499c65906b2493c8b68d4124a2010c502898105ca091449952518d7a1aac8b191950072139a927c0e5077528365058a0d249b128403a524b81ca01d24f8cbaf22de1aac359871b0c6218bc34689f11416283403a80e5077d2fce5f9838d14b545be5d7916ea4930e4459b516f86c21acc355871d02be)) (q (ReplayFast.packedGroup 6 0x1dce42887728ff7214440647f990a21fea005c85f00151eb642f87ac8f07217c3c1477990be1de23f8c85f0ff1085e3f882168faf1fc43eb47cd8fe21f323dcc7f10f711e6e3f8879a902720bc4094805905e20123ccc82f0f311e564178794906b214c903482b90c621823e4c8630f91206e43188348fdf1fbc40d47fd8fde1ff23e2c82b0f891ea641587a88e9f219c3a747f590ce1fd23c5c8670f151d36432874c8d4f217435347a190b61a9a3b0c8550d4d192642786488eb7213432442178f42085a02ac76100a91d663ad80548ea31d6402a400b8ea2002a3a7c74f001545161d4868302d60a3c8a2481f8b3e0eac0b6836b0d4a0db4323869f0c821d1443d886d103e155a2f6c5d90bd917be2ec85eea4fb19c43044d63808a358a4afc49b12bd1f8e33787e285ab1c9416a44eb8e4e13aa93dc29305cd47be39291eea33701148cd51dd8bbe47728f8c04523e1471639391c4a32309ec8c85183806a460a8c9c27f232545e601a917884b7011c12d425d808e097212fc04704bd098e023826287eb01241fa4261808e098211cc037047115ae393856a8ad31c9c2b4456f8e4e15ba2b3c7270acd15b6393856ca2231c9c88847398e4a1ce2052c0330149028601980a0844b179411243cd8bc60f32089c0350225184e2f08612826701140994135808a04d209cc045027104de02281368187010c06140a38066028a053c033014d04c602281308bfb177c2fe46118bc21842307c5e10c1d08de01b8236847f00dc11f423b806e08ea11ec03704790f8601c83e086ef1ca41bb43798e520de21bec72906f917fe2ef85fe8e771c9439d47378e4a1cda39ac7250e694846393921091b700dc46d45fb8cd617ea80ec6712039486e393921aa3b7011c8ed474d8e9a002a93cc0d907f6330a045c0c30112022c32e52778aba061293ac3f50bc60f2c36352739b763b7c0c98f6ca1cf1b1c0819270a06f12e425d8028a06b439c81a85cf206d439e2ea85d321cd49c632a86530122471a937c67f0c0d49b635686b50e3149ae021804705c943962f0825921c949a636b92678c4e1c62932c66304560ad2931c2fd0a494986930859b0b262bca930cc8d0b3e2bea911c6f70bc2188491152598d02443e37487449907179432a823b0595261636c898486bb1ba43758c8286b70d741ad5103a21e42142f49102a4ab1bdc29086af0e39463e37b86d9223714f438e4a05804210cc5024bf38a7a147a391c4af09cd1c8639086a90e45280e7258f55033e41124f8c18b033e37924c1c15502a61c724bfc6d9098e1b1a4afc427091524fe36c84b10d8d0d6e1ad8074926724cc0d181a71b6d24ce7b5819f1cc5243e37c863106b61c6a46dc05d003208ea42ccdf51e1e06b4822484b808a011c1a147ed9d3a39cc0c98d9a8fc7126c34647b38db2150438c460989421a322a5c62f093e1a1a008c06700ca015c03080630f66004434486210fda236c16a80110f6600e42fd885910961824030806500c61a24310806722da015c3f6861505c60a2432d890f0a9624fc1d2895e8a971b3c2ec866704560be449985ed24aa0e9441a88791306218c3f188550dd221bc1b786a70e5e05942a584a70ae215b44bb484b80ce019402b806100c6004434486210fda4074425495f8cce1b3c4878ccd12670a3411582f91266495242cc011203a33a43d947ed853a0b8c8b6911b0df20d648e4833d077a079410842df8bb61a04378895e80231ecc66687b3007217ec30482d50f66004446d82df24c61ecc4f887ec90970d64421c39f076d1fb611587b3054e236c01b839f20e50b7e3688011007217ec019803700ca212c49889a712120be434482cb07521a0c86e8615231e3f0450187e90fce1fb42ed86e910a6218c3f8884310b2220c30386050d4e1d1412284f712fe274c37c835905be04bc1a0484ba4c6004442589f18752243a425c65f0bb21b440198037007233a4341868905961854144865b13e23f043f187e90e9221e4429883110d2212c2f5872f0c9210f42b88473137527c6008890e92bf0914303490f8e92268246dc033006e0e0416889f1128a0e4447547bb828e46823abc7570fc50b7e1ac8011006600dc03282cb21ba195432d918f007217ec16f86098e9227ba16fc00f001a060437c806300ae0b7c19f81330c121b6436346098d5e141438e42df8cbe1b1436882df10d221e43f1874917e50b7e01980390e5e1d242b888a908e615b42be85851371004602b80650022496412d925d006e00cc92d80390bf63cb416f8609072224744b183af048a41841588e148c1300d401b88db11c2243c1d7824520c20c3c79542df80ae0194008825b006600dc01c86090dda498448e895f12c61a0c14583af0bb2091484c90611c2a17a415686070f760b7a930c05700ca004412d8033006e49844988a03075e09148308e15055a4222930c22b00ae0194008825b24c20ebc931c7491255498601b90610e9227cc122892a8c1300d4019803711b62384484890f0d060ebc37686d10cbe09148308e151e56182439781ad1111497e83082d91d613cb63a4897a8fa3176441887c70bda0c4c30a83450e35182617b85d910e221bc429886310861f443048607064e0f8c30a85e9061a3cb292ec5e121c9496e14b82caa4b31be417e8d3b04ba495e31086d9109149562ec88310bda) (ReplayFast.packedGroup 6 0x11d41e3847b208e16bc2b880390092102c8248529009e346468d83e10dbe17c427286c70cba03c4111802900ee02347e4854903aa168c056877310514de6027805305b201e4124937581361eae3b287aa8a5b0ff481f840b2092101c8208403207a11ec82385af0092132c296936d8f1a484a296c40720820ff481f847d1d4a0fcc20590490c1a4094201903d078e0fdc24e902905d20f8416c861d173614b45d444cb8996054c1de44cb87ee4d948218403207a0ff481f83c7080e4104205904909964dd422d90451f0e11ec23e83f3208e3a940fe85af03b613cc5754231861a08c2265d3652086101c820849b26ca410c203904107fa40fc201903d07ee11f4752847b208e320c27684cb078e01a402d806f07c21b7c1de8153232a3e1c787936109c9132e9b29043080640f41fe903f078e102c82483f709964dd42578c8289974d948218403207a132c9b29043080640f4203904108b64db47c383fd207e3c3c075936726ef11f4752536d8d6e1b149b29043080640f41fe903f078e101c820840b2092013c1fb8153029e145407e8c830c1a11f419d8ea5027206dc9b693758c360f829b9c85908ba4dc604080a084630144029823102224dbe3d4877ca6db10e422e845b1bea216403c80ad01324dae3b2876ea6d319dc32e82bf0bf94d9e7878051009e10e422e8df510b201e4086932501314d960b083bca6c701e4057536180a2013c0ed88550f0a1dcc056807700f237d4050846108ce4104200903ca6bf1c5c1de535d87f240fc200847b20811e3614283bc82df03bc0b7811b0f061e329adc08326b3038c0505357886216a42b75355850208e29a9c5790afa29e2909c03924254d4620385d101ae330a9a7c4b70a412e662c98b98a69b165c2ce8c86a69701f40565349805a00c40178f24a68f40dc29053458d721b142905343820600a2641c40d19054d0610a822c98e731cc63c51398e520bf489c533f8df2217299ec29d23914cee07080a6a673054409b533784ae184a99ac7770f014cce0438182a663036c053532f87664cb63418744a657073475253298f920c52139c273241d4c9e35c91e6a64b1da43bd5323853a479a990c421089d4c7e40e878ea63b09641a1531b81f204ca98cc2fd0d8d4c5e11383cf0bfd4c5633d9313873a1cda988c6fb07e6183a987c5230a7e0842986c22b0da617b2985c64706e14c261c38fc0a5e71be49795307872e4af2982c6dd0e6d4c0e1ac86d50e391b96372916ea6030bfc12e52ff874e0a3c89952fd86b2463a97dc63b0e5d4be6149865ca5ef05b41b752f584560c4a979c6d906b21c72978c3730d8d4bbe8a68552a5db091490c52eba3c61972974c6fb0d8d4b86368866725c14b9e1228326a53305ac412516b8da24a6240fc38d22d6207a8d2c66523494b960a78130a5c71bec30847d38de2091416f87d3064d4b861c8872ea5bf176c378916ea5bb0a8c8e952dba45e4872912c28d071648928dcd1b924620dda3cfc1b9037a3eba104c79f04114b661a2918ea5af1d743b852d5878e139a969c65b05994b4617d836aa59f055409b52cd81c211ba965c27d04c14b26035806f04214b1e36f840d07c14b1627284e30dbe0f823eec4af09c90bce3ee82f2a587059c1b542c5858a1972960c15102614afe17c836ea57b0a5c1bb52bb851a0dba95cc2a1054647a295bc083013d4ad62bd8552a56721cc958c79503654abe1f98486a35b18748d652ada222193c8d4480b8fe2202a955c01f060d4aa62b9816922314a9e3aa8550a54b12c427052a381be0b9a950c7190a5213f41f1860ea53f161c258923f235a0f7c20e854502b613a294ec27f04b54a6e07c919aa5330e4c39752978ce61b6c39a43dd8cea0f7489e529587021cba949c7550d4d4a4604380c2a51f1b642a0871ca51b03e4945c15302614a2629e8718a50f0b9c174829b04bd4a160ac8112a5070a741bb5281a34a154a93fc3ab22b6207a93cc2f906d546b633a91aca4df4674089525b80aa1f1417851a5a34a1cba91fc4b10b0e0f7c27052358ae6108490f52338b0e453a8bbc57322ed44661039118a40f19d436f91ad87be44f239cc6dd0e7146ae33c858b0e69465e254857922ef10842a7516984ea46828a0c0f90261445602a87c505e5350e25b85669a77197c3974ccb851e0dc2641c3c707e91f4636987d0940b15ec8a049f1808249e24d4c7272465022e021808a9303177c641496d802a281249fc98112d921e6210916890db212c91a48678e4e4452432c03322ed218e06b923e90c3101c8cb485f8bb649ba42ec727127d216e0d189f0906f068441b4855807a26a2429c5db19950b4633882d090a319c492d484f85fa34ea426c7251a8520f601791aa90670e848d645eb8bb217aa085c02d021518162ed8604845f00bc1174231805e08c2116c02f04590f5601883d4813700ac04d40978056025a04cc02b01310276015809c823b00f408e411b807a046a090c03d0241047e01e811e823300f408c410f805a043a055c03b015502be01d80ae815b00ec05640b1807602c2124c03f0491092e01f824a848f00fc1234111805a0442119c02f04650436016810c87cf01041f343e580820f921f4c04107d1181e2ed8606905f21b4419476190f21d82406c87910791ebe42887ae8f4f21443d3476990a21da23e1c8510f85))) (q (q (ReplayFast.packedGroup 6 0x21640c984cf0a3503fe07f86c684970a0c011802507ea151430e823a815f0264074801d004600940268f0f0016407c04984c72086014402783f71a32346c824918d08121014820903d099a216408687750eda11f4752807926ce14b41f082a7055e11ec23a85f9206602bc05690470cba0b4c0ea82a506ea3f2204cc04d0016407c04984c720860264824918d08121014820903d099a2164125827b26ee40948248405207a46340268f0f09960144027807904920b646418611015e1bf43b881350ef23e1c1e8c0eb0219092e8c69049080a40f41e384092082012401b84cb07ee346468d8075093a0f842fc84750cba086c0148299046d0926263904300a213b4283850f208e3e1c07581db013b043499a88548133002c80f8037098e410c26583f70506026438886df09a6133c319903d208a236c11f823b233e1804200844900ea0a9c10990252082037c8ba40998016407c14184c72086132c1fb8d191a36026481f83f9207a130c2fb809d0e1618cc37d85448133002c80f8283006e131c82184cb07ee45ec04c870b0c1618cc33586088133002c80f8283098e410c68c8d1b013240f426185f7013b1b1c04dc21d04750266005901f0506132c01b917b009201347878d191a36100482080df1d4a026411d82370be60a9c04d81ab20660af4975409b80f2131c82184cb00a2013c04b87670ec61de43b6810d01d63e1c2878133036e02b204cc079009a002c80f8093098e410c027805307ee346468d80270426086410e90250d8e0b642608503208a21641fa84490c0202643d58248809b002c80f8037098e410c26583f709aa40f420283f90802412481f904105060124926404b8bea08ea005c4c72086013c156800b1e1e145481e83f9080240fc820804b09a24114224809b00f24dda025c515207a092c156861f00163c3c04e827f204a085402987670ec61e9411783d109960134025811322f203a43a6807b1f9114560058f0f098e1354821409d806a131c82184cb22f640fc1fc84d52079002e04984c72086041404e88590016133481e400b87f2100481f904100164dda083c78d22f5002e30f824b013a024c08288590a2a409410a82ad009e0134025805300f20b64414883d045e041c1e883d300161d9c04d4515898e410c26583f7008e09fc03a80131c0a0fe4200935d207e4104823860d07ea13b4287847d1f0e4d8475241118216000c04b409d8496187c15684cb0b46044404e903f07f240f4909804500863e1c75280eb00f214b2088c051009e00140048514813b187c12584cb00920ab42d19213207a0fdc03a800f0026131c8218051009e014c04e877b021a044400180eb01da0c3404b8f871f9240bc3b3850f0e2e0d8c3d2813307ea0cc411781f10c0240941e99175a6f23a9204ec04f00a61da43d3809d07a608ba2d1c05100a609fc1429025205e0854186811126de08b2125c61f055a024c263904300a2013c02983f720924634202903d078e13542668f0f10b2092c3b38097013a000c0028439021a0f843bd85e70f4e08ba125c093098e410c202903d099a135442c8f0f0072132c028805307ee1de43d6810d022203a4001800901d60c342d18f87205e18642879187026a409418c824a8c3f0ab430f9049231a10242029041207a037c7528079078e0fdc2d185e7093a0f8255cc6df0d0a17fa414c04f00a645d230fc61f207a100425090408c3f0ab430f800300f23a9406f90410ed7024c263904300a2013c26a84cd1e1e2164822810d088e1dec3b4809c8c3f01ac1568093098e410c2658051009e346468d84d509861334269852d1e1e216407580971f0e1d9c3bc8111061a40bc38b8363066b0cd419786c6866f0cdc36345a38126131c821804f00a61354266852d10b2002404b822f0f521daa296c093098e410c028804f09aa133478788590a2b025c992810c898f0144027805307ee102c20383fd08064124820903f207a0f1c2638f870a2a037c0718ea51bea40a403c852d07c2179c2fb847b203e411c15684f303b602b43b887830f4a046c004822e8a5b101c820849d0a29146e36380ff1f9114562638f87080640f41fe903f0092101c820840b209214a426583f7242609fc1418285204a407c8179029042a0c8428a843908ba37d41569377009e014c16c807926ea091a28ac27f204a3e1c142902f064240a41e383e10c3e11ec23e8c83208e3a940fe82e9095e076c16c85210dfe2ae2263c3fd207e101c8209377080640f420390410a2a411422d84c700ee01e49ac8df4898f146c3b88403207a0ff481f84072082145482284d9098e11ec82384cb009e346468d80ad015e06dc0ea8fc901f2466c09886c7066e409416c90288a37102c8248403207a0ff481f83c707ee101c8208515208a116c1f085f7203e179c01c80490996014c3bc87a50a36183430f902500ea0854071822f1bea0ab4814451b8a2a4114201903d07ee0ff481f83c7080e410422d84db1e1e102c82483e10be2136426380390092014468c8d1b190611d428d865d0d8e03ec1118029010602346fa8fc901da064c086451587fa40fc0248403207a101c820840b2092132c027847d1d4a145421c845d093a37d4909807904fe0a0c812901f20520b64156936326d6026a28ac40720820ff481f8403207a0fdc296847d1d4a320c28d851509da) (ReplayFast.packedGroup 6 0x49c609e80eb02310d0e35a86c30686212c09492709afb4f846ba84011af94fae1879340821b483c3bd810ca7d3036c03f80c2a7cf34140c68cb2a7cb00dc01982ce99bb01ec04b4cd9a7ca33741848cd8a7cb0c2c1868d2ea7c7118405053e1881210146b653dfa7be06840c78cd4a7bf33740c58d0482231ddc08853dba7b632cc0cf8cdca7b706849ed53dd802a016405053db834a32a29d9c41127654f663c2811aa7af34740c58d0aa7ab20d43f4836ea7a7046c49a8530a7a345e402d939ca79b053c9e653cf8eda02aa9e6c0f102254f2e2ef85e5273d4f262ef85e11526185c54853c7803a02829e2c13f02354f0e06a9114a783028400e8112a77f1ad4360852308f614829dec41d0c654eee05b848aa7730dbc3238554a76f177c2f2828304754ed62ea8d6ca76717842f1850707e9224e16c82ee911f223c4498074a76310541f053af850a1a229cec03527394eb635a86c3067932ee9d68d211976067c0c68ce126fe34329d6d3ad195e06440d18cab26fe32a29d6c1a7033606b4680937f19ad082e3ae820aa75305849d48074a757467c17153a985020b2a9d3c62f0d0d258635a86ad083625829d2c17902ea471a9d1c6532743010c024848ea73f0a0411d4d7f8da617a41894d799af235fc27a8cfaa73b03cc9cdc081238d4e663568734a72f209c915836aa72b16742c98c30985f30bc2cb8c38a41b104c90653938ca20b9a9c8c221060d44f633b913ca71f05542878134a41b09fc906479d8862122a105c79d04154e36390938b84fa097a19bd19b066e04c29c4c219046d46ae36e91aaa70f0bf437e833c96e71b443678b72a70b08ec8cf82830c214e0e18182a106ed4e060ab8112a53b184c94e860e9fb317fc141913c9e433f6470381931e414dfe0ad9178a16b390c83c82ad21694b3607292cca6fb19bc25280e108e14dee06e9290a6f3011402181fea6ef05ec216937582f64dcc8f3442d8d8a10b29b9c65b05420a8c433536fa2c601d43188720a6db193c346536b8856159a9b4c281047d119e273846709c94d9e37c833ca34b465c2bc91a4a6c30e648f746918c4e19ac348535d94961d2c3a48a5114a60e649acc6d523dd4c960a88132a6331b142ac8563222e479a981c153026d10b62b784370859493625b851ca4670fcc37d851ca2571be489551e5a33a4a128dad1e502f6196c8f3473b8b161cea8c6c08123a545d60bd8378a2db0e648f651438c422122898c6d9235544ae3949318a07f1b7c895503d82f64d5a7dcc25d0675293e30d86868f4320d43d04a4d8df24c0a522c283047d12ce35b84b30e3228fe20b83e08d271a4c525471f8c3a1c7a349c6930e962942349c693149a1b4c51f46938e92294c52286930d2e1b243398735235229242c991770eaa22042fd84cd24d21ae437a86f9149e290433f8745074a450c5214e05851a0da2522ca450e92294a522ca450d9246aa1efc3df0bf5346637e86c69193086412d483d876244c2414c5f709cd1eae318801100e91e9607282108f1b1c4438586c68bf317e40874779861a08b23b5c0fd01f61b1a269c07f01b6027c05080c3084e134a3b1c0eb021d116623584590cb9187e18182a106f917e63f0877c8be7054c13e833106c5179e342865c8493105c33782488b4719ac319452d808200f47dc42ef80aa1f14177451b823200241234515885648ca275c6a90d6e1392269c67d25f1132e0af8544898f0ffc3ae449d8dfe04bc8da852486831bf412c86108673193c32d82c884971154231865c846309c4017803d0282483a083c3410d720ce2057c14901d613d408e40998a8a1b6437a86c6801740a42639043020e40fc1fc903d099a041c81f83fb2082002c6fa83f9207a117407180991a32346c05784770d0a197404180a305820eea057d045015e041c81f83fb2082002c6fa83f9207a11740718099098e410c26583f709aa3c3c12583e10bce17dc80f849d09a6484c13f8285204a40bc10a823089a7411c02280431f0e07f475284fb03b6232224ecf0f208a4dcc0cb8fc88497041c81f83f9207a0fec820800b1bea11740718021014102be083903f07f641040058df507f240f40718099099602bc022936c815f411c083903f07f641040058df507f240f422e80e3013200cc263904309960fdc26a84c31e1e149c37f86fb0b6602bc1f0862b00ea45b4021824a815f041c81f83fb2082002c6fa83f9207a117407180990996006c01083c92426028c0578283054e168c80f424ba04a3e1c8238ea505d207f416c81db157909262f883e0820f131c821800b1bea026426583f7020e141c9af8544820f131c82181072082100481e84cd208a1354787800b1bea026401984cb07ee411c2d883bd050a1c5c8bd854501b6143c2758ea503fa3e1c12481db15de257c2bd8ae2820f002c6fa8099099600cc0718106815f038c68c8d1b26b60284053865d01020b1c7e48195206502661fb8d191a3641248c68409080a410481e80e308ba0f1c1f086df08ea4da4053404d83b63e1a005c04d0016407c01b84cb07ee0264011801701d202bc141807504963a9406f9041080240f42fb876b054e08e2125c01707ee00dc265828300ea03a40128093098e410c05480e7049640fc1fc903d099a17dc9b383e0849712d47878093098e410c26583f71a32346c125850d0492)) (q (ReplayFast.packedGroup 6 0x23242445507a80e0292a82d0a9055a41c2a81c4910899540604a8e4aa9ff39041569076a9fb194c36354fb8816516aa7cc16b0aa94d3e37b934ea9ef064c6ff54f58dea183aa79c1cd1db953c602380490c251ebe32d82ca848f091c3d78784a9df06d418b87c90f214f1e03493c6a4a300940139250a9db02d407354eb860200a2a74c64706dd539e0408188a77320748ab93b8a9cb0a4ca6454e39042209c8b7922b0c8a0dc291bc16d246d538601b803305a1537e0108025030111c62138470a30319bc8c042b7812a19a415b54dd9e6a3f8c0c98e20a9b73d2c720819f207153660d581ad2071535e7558f8d03b64172a6acedf1e32076c734503195fe2b5c1228ac088d33cec7f381931c51115e22b84690cb93fbe7f79031031a38daa69c4210aa95346a0380a0a3971d844184a038042472a42cca0310b2068c0d38daca99f3d0c7f781931c6d0fc602483f10051533617e91b724c6532e13e825ca36346c42aa531d81c6518286bc25905c5432e37e931c9f47435c7d184fb21955326166941d24f552be022804303f90dfe1bf865b0ad54dce18194af23cd47768ee825c885b4dcc21691e6a98f17fc7ec8236a98b109c337895f119211c2a61c4210c9220d4915882310f1530604080a4a97f054c09954bd81e204caa5dc6710d120b2430a82272973197c36785ec8ad315a42b584bf086e00a225ec4bd086a159aa5bc671052e0b22a5ac6610bb208ac145838f108a1ec489254b3852652c6338865ca31719c4218918aa95f007c0118182a50310842bc9280a2cf1a0c14783a9106a1fa4411916706e14e561c19394a95b02541c78e06a31b0294041918ca95719ec14b91d0a9530be41c292c29c0b0be41c18e04a94f1b4c3f487e719de1f242f6870506254e5617c828d06d21f9c3e486d304560c4c963c345076d20a614288288f5718bc3d540998bc20262699c5db1a6535062ed8d40a3b310848ec44c3895e4b1a259c4c309654d460a59350a233160488c5275809249d28d3c421234d44ee0e6913a9a33476c68c4c2fa72a30ba41ec5a110794a7e36f929ea4ff167c93f49818c962602a4fc2fb293d492e022924a8577051c15d446388c2118aa52c0cd26954fce0a193f2a8cf10d4a3354a383d208429f5c26727d5336e0198cdaa75f19c49d7544982ae1e923bcc2710ef14d4e2ba93528bbb0e5c1dd42178bba085a430c0d910c114460aa8510a88b0a0ca24404b8506012aa02c15f282d4ff61429444a7eb105ca0253cf88624fd29a0c2672681293e3358a4ea66f1bf499b5363818e4d8a8d6c6d7235948fe36f923e90bf1ba442f4855827a2152429c6e910a5213e37c884ea6bb032c17893cf0f79290e9ae8a42919301fc9fe473b84f6232233cc6790e750b5632682d4a32300dc8c854a181820baaa4fc28d074a0da28dcc297237152760b58552a9370a4c1715499a45e0dba8a6d14d0e8914ce31386d7109114be37e86128a23144409a40518a5e0144299549781c6029a55cc41b15725022a4ac07300e2096c0118134a9271b5c2fe54918b56147aa47c68b291b193c245548b8ce21a2aa44c0e308c24dc2a43c717077d52160dd939aa9071bdc2935481811e023432e547f8dbe5162a0dc0e3283551f6213866f0cb94b1e27584e509c64b1c291547b90ce51e60be8028a4970544925547785f60cac3e78368a8eb1abc35b871ca8e70a041da82d0a277500c077913aa8bf1be4a2f44638e4e118c040921b280d51c63108720a8df0bf4983546da38e1b641e386c7060600a2a35c2fd28bd51a617e9282a8cf008401284bd030215b2a32c38506d5518e07094618102027aa2fc359067951762b681e90acd350e2d38d4287a304f41e8545ba41e206429b54598cd617f281fc61706a503fe08080fe8ceb19d481f410f8ef6043aa2bc24b01410f0e1e183f907a951562088074a8a71c3c38a919ca8a30374a09544f83da08429f1c0e327c551361868352a897126c1f0434f86321c041a754498bee08ea89dd13b0231511e0af93f89a33008c12d825d06023462414d4450476012c414544582c21c5c1b1544387860f92a20c41307e950fe36f823aa27b08dc89e823aa87b0384050543b81c2027aa1cc2e7286f196c247543595f61d1c57c5433850a01d2a18c4b10ad950be08c942d86a250ae3f08786a853193c247542783ca4c6aa12c079018e02b2a11c627284319ac344541f8ed604caa0ec07f01b60282a0dc45d014150662588568a82f10642a2541581022192263c041098d504e007801700e9504610e8306a81f003400a8074a7ff07cc9ff41118eca04421e4c3c907c1503608986d92339502e37b86f507e950261428632a80f020c042865ca7ff142c9ff54058bee0f829c4c27b2711500e0e6934a821b00b408654018ce21a329ffc15526354ff606d809ea7f712bc29353f98066038403a53f788f219729fac5a90acd1206240865ca7e713d408d42bb81da0c3408542b3856618ec15d45f58bea467a9f8c1550a1604ca9f7c51301fa04ca6b1c0f91ac54fb6257853d0db2139a105c0d504154f9e0188403241d4e6e03e80aa906f20dc6cf818f1b554c4e33d86ad262536169f381a5031e32aa67fc4f519fd20be417883e9a9f36042dd8d849a5b021c8e34cdba7ba4e6a66cccd91a5a353c1878cdaa7c31b0435683cf09cd) (q (ReplayFast.packedGroup 6 0x10842b9844ca483198c986822b248124ce499905d1e3206b470052e385f655c447f46459042209c8b7922b0c8a0dba961c49b090d491e33995148eaf1d5c89252338c2a56728bbc2fb07464b0a481d04303823b4a47fc2fb248d20f637d959e90570a5412d4829878e0f82373d127239e1b9a412c4b126ad1ea60a193d28f3300fc01e832a8e1305aca3246e7a616155a365d57f0fcd18de98b91248bdb1c9497c4339a33e47548b8422f850a1a3a10ac7e30e961c243a38a97067232340b58215074a08bcab985ed16bd08be3a587090e8e2a5c19c8c8d18ce05ac10a83a50dce0bec3f583150eaa31fc3658b5f071208ba19cc7e30e961c243a38a9713fe560c10a83a506320ce4ab98b5f0ce218dc93e94010d12127c1418075104a2beca548bf08bdb19c417d837110660a24a648baa86731d2c384874718ce12c43938215074a1b9c17d83190fd21f9c3f58cef24921e543cc87a90ce218dc34482270c2a17b464d85df23aa0ce2412c43109621c9c9ab820d274a0efc32e9183043620a23d4cc67152e0e945af8389012a20ac57d816715f60e2421883a505f60c643d491370cfe327cab08c7f104a20f23d4c2fb0b1e159c2b881b3040207143d4482b952e319c5af809526ae530471d46cb98ce19c431b94e5044e1f9c92487e9245233bc18c8bab0e76558c64f92e323aa185464d85ed8d9619842f64825822e08043d4c329068a0ee23a7c6710c6f18dc1684709842a190e36e91ee8c6f0b249ad9400842b1d2c10a45fd818249ea18ad22b11061fac3aa84a90b3a1d1431f85568523401c3838fec842b1d1c10a8381074a1b9c17d829117e22d7c1a586cd0ce22a5c93e87e30d12319c30a85fd191a16340b5857b08420dac41287e70fd631fc3e4924910561d54257831506521c242a98105022a14a42c784eb0a4117f610a8747152e0e041d282fb096217f496894a902ca4d5c57d45fd8d9a0d2c3a386e70fd21f9c91592290f924924415888306260ca438482270bfa16a42d28afb022e31fa2fec52908621d1c373856f26e20b2c1498bab0d06558c3a28c9f09e648cc63f44aba8020e7a148c21506ca0a9c1cf42678b2645da117c57b02d61084a7186a10aa908563a58381073a085436486950d9a52f42c48642842b0e043a5839d2b4218dc350864306960e9437382fb0cda46ac36e87350ae217f45a98a35120623fc5a184ad095612a40b5842106d61f9c3f587c924921d5418a831306520c9c2a9821504ce1cfc2cf88550f0e1e043d4874f045e0a4433094c28bfb15c41a586a10e960e9437382fb051a527c3f487e70fd6529c91487c924921d541898329044e0454a7c84a92922108433494e3106a2a4433f85fd0c362a4aa48cc5518c217f42ff86150c361334631867f10a649fc1f1949115c5538e0b5828d084219a4a7154f99512321cac68c5a8c870bec52c8b1717c246ac0b5828d293e2f4c3f5857b084219a43aa864327a9538ea6186438e7e154a31bc2fb0dce0e943a595a30cda46ac36e87350ae218dc5a98a35168605aca7146378dce0e0417d83a50c6e1d2ca4f954b0fce1fac8b786e50eaa190cad291d5191253e454955a5990e53e454855a394b22f848d5816b2b462f4aa71c42129c61552a69c16b29a5568ea7194d38af6534aad0c66d2351567e1f98526a94f08ac33194a6ab3b19b4344559bab260efaaccc29305c9565e3278688ab2b4ac43f5559380d601a41b143eb8df60fac28e55918c461bec1f5860eab1f1bec290558daae60a3404a86690fd2200c3da9125044e1a342ff8491079e1142ac5c28f06d14ba62f092e8ab1305ac57755878df6186c307558581f604e2910c6710d110da61b492210e5d560e3a38a00ab030a54a22557f8f920c4a1f8c3f10c2555f60fa9332aaf70fb41e65579860a05f41bc557782ba0842abac045008607da994d32910dd4ba625b92e8aae70e24a4f5571848a1f9c9248326aadf21f43a2556d80460602ab3c5ab0182559aab5c06b016a4a1aab0c4b70b4a5584896520989364822ab4c747188d559e1f99438aacb507416555638dce091416f8705064d4bee893875325f60da2973c2e904fe4a1a8eac66b23a90ce664f8c1b076e0ce41a292e717550ce6a598293067245c417155618df60fcc9198d630a4d557e13f8260aabb198c3ad555b8dfa183aa1ec0812879556617c8316aaaf0d141de5555a47a0c5aaa9c38507122c5aaa8c4b722715206a408180aa9f198caa5554d818247fe8ff865b05cd552e17c83831c0a08aca5347a18bb619fc3d05549a2ae20c2aa3c4910d1d551633882caaa87185c42f55418ce20b32a9fc617261954f633f91e0aa77167457555398526435aa9bc6ff096e04bc2d38520a9d70bfca7554bb852652eaa9ad4970d1952f63368734829f053ca5e553387e61bec94e5531a0523e640e08ebcaa5f186c988552d81820ba2a95c5a118e154a637e8610aa13126ca848470aa4f1abc29355259f822eaaa91c6ad0e6d54861ba865ca98b126ca6244718cde126c238551f9daa3ec40e09044aa3b126c213846eaa37199463055198356374297cc67b26264be2a8bc6db0ce617faa8ac039006e17faa89c0dd0115544617182552399543e10c82ca9fcb062c7f2550d8c360d02372c5db0dc91f363e68874aa171ad417e91c902ee212c0b991c6aa13) (ReplayFast.packedGroup 6 0xe6c4fe89f9270600a45f7823720e608ac64c83d9292145d654a8165046a2d74632809528d20e041cc8ca117de16149594679952a0e6c11a8b5d0cf22a541cd823516ba4dd4a3290329ac727e44fe817d02fe471c8c0467998ca530404a8df4868f30646248c8b152a05ec57c817d073608d45ae89fb13ee4744276867919424b0c8ba866718ca53049188585012a04c46b18bef027605440a98e49238637d4717805110e208141a3881910064d449f384508cf30e6433c9469952a0e6c11a8b5d18ca530404a8e3b28cb0e3c5f751759892322c54a817b15f205941cd823516ba32841ca92c318ca53042c2809522ea15747268bef038a4ace95991c2a5874dd44fe89f91892322c0be817f270600a421585a507da4b0a9bacc49191627e44fe817d02fe471c1ba9180a4632a541cd823516ba3194a6080951b8d474660c8c49191605ec57c839b18fa47c42d081171f6615741cd8fb1152a08d45ae91d11f521ce41ca8ca0a3a331246458a9513f227f40be817f238e0e641ba8ca1230246e62c28c64a31b0ab47c84c49a382312454a858f0a8e08d4650857d22ba53148baca95073608d45ae8c65298254028aec7e30b19312654a8165189247046504c49873608d45ae857d07b621a49708bee87b7207443b85530aa218fc34e874487372fbc1ed8af9076230641d98ba9267a059414e839b194208d45ae872913fa27e48ba918d191610c40bf817d238e197454a816516ba0e448c0866b22ba0b8c63294c11932467c2b891c3012a08ac4398c491c21463636883910cce167c8c65175a67a0594368823516ba0e44333858f22ea31f42d28c8b231b4a0433b5175853a08d439489fd13f213b42d6843102fe05f42ae91c70cba457654a8b5d230219ac1718c65298232648cf8585012a08ac7074673ab721cba1edc67305fa0f6c60c467393fa27e43398c8b0b524dd2339ca95073632842be83db183208d45ae92e110e248a436883910ce631f42ce91a50cef1f8c6324673825e1bfc93184af0b56149c120883d07c6529c64e43db875e46f45d4439b93fa27e41cc938307362ea434183af0766306457c916d23d60bf48ba81770ca205cc0148bef0cf208d46458c6508422d7454a94b519321b6c1ed439b87324e0c11a8b5d13fa27e4a34928306f630645f786b1060a0ec457c8177152a00a41c7867918ca463404a839b0ce60f6e1ed94c687372fbc5ae8c99047a08ac7034235a2ba326411a8ca10736459211ad46f183208d457c915d193219dc4fe89f9072e47441d68ba9237253928e8c23515f22a548e88c8b02d215f460c915d19322fbc376859f23aa327433f874510f6473c3a985530c7245aa8e8d15d1932177c8c551c38b0a19948b54235a2ba3264a378397296e0edc1dd8235041a0d8a8aec397238651bc60c91d122ba51949188ba8a8cb17f48e852319916319454a857b17de0ebca328ca10b1a0e4c87051d195f2474464589fd13f248c40be817f238e462a918d1d119160a5c1be86c3231547462cf82972462328433d91d0a4630a5c8e98165238631943308bef0da64a041c98a94a3870a5c1bb89fd13f21b0c91891c2ab77020401455b98afa2a52adbc5710aa610842c58c64ab6b38145f755b3a7261a241748615048209643038c9cab630e7439c515b8d4a1a741d4915b199556be0fc808703f956b62df90ee9d533aa40ec8f8aab57109c96146058d021812ad4c6152411214e30b8852ab4f30fc10a8c12ab4b0ae406882b4ab470fb4243559f874e0db2ac6cb81074a2e32a50c3ab06d94cde41e83f3255e4cdc09691e2a86718cc3474e459c8a41ca3c9c8030f254ac63d387dea2bf0bec8af91aea4cf0fbc94e51a7886215ba8a6d49b0ce2093c344868d083618ca627c66f240131260e592b0988716748a68f1c98771b6438e4c3388220fd2614c08703012ce620d94328b2315ec5e5449d9886313c2c8849d235230ea24ec591189e2ce424e4bcb8cd202548d34b398ae229c636e87348b2319b4627449d893a313c2c891ab1851164662786d522a21644a118c488b232f2c61985910952313c33091a714e2025498a8b38a2a312443464c5188624542627cc510e92310a600c12306ae0cf25e5cc430e9231443a58c4f0daa47bc98a838116722f2c6b08c490da61bdc29e918f25fa1c641a28c010c2a0bdc9204d618dbe1bdc29e9266893b1d2c6274255825e1bfc2d580c1229607f46b0849d04aa093c8ff9347011a0b9a8ffc15f00ea104420c848c893b16ac24e852529420fb414f94ea9ac3030407291fe8f5b12bc6b04783803e008c0c4451b8f061eb428d455f8d8e03fc2af8188aaff04dc09886f70ed555c633695658daa1cd2ab1c4210cd202542268401264155860ab9178900302543348800aa97109c91fc49b08d9140628a85df253e140491f5547803a01a40895293a46a12a4949553f871e4902a9ec66f26461b0c9189200aa3b4b841c8822b2afe21baa8ac0d91c51542eaa3844ca9f312c49e752f98b0205ac21092f90aa616fc0d953218af64c82a71c2932aca0b92a6cc42110695326331953ea4031ca490054ab833e53629b9c2a126e521ae393886aa3031c9c8c052e98e4e4ba2a53c6e92a795246337951ca8db1954a85530d8cc64c32a32c39b29554f4e10e939ea62f45ec03a804309194c2e024946ca5f3))))) (q (q (q (ReplayFast.packedGroup 6 0xa341b4915f0ae2129c9e7439b8e562a5411a8c4507361bf4a9c82590c2254345ae861519322fbc1cf86cf05f24b1ca9f439b841632741cd854d0c3f03049c9454d8d121a3420d8633281209fc8aa810703d60ef21cdc109191610c42ef86e90cfe082c54a810919161c9ca598b5d073656cc41f91270ea6187c94f854c87370304105c10919161c9c1058b5d13ee30641cd8ba90ce21a34a9c927b229a11e4228c5df29650e6e11a8c4515f22a540b3838d08a248ac43a867707362a524fbcaf9152a08d4622838d13ee45da105caf9041608d46228a9502ce48e44fbd22b10ea1f8c2a6cc650737470c5f742b78dd616843a242298e4e53f42b7420b846a0eac62241b38de24b8a084c235188a153465089f9073a2d741468381152a05ac5f782f906de1fa43da86dd073620143ca875513f627dc33691ab0e6a31942b895b7056e025489295630b3e06d40d982290212082a4fcc54d0c863282339c5e10df60fcc41e86c70c2604bc3b593908c770e140b592be8a9b56e411a8c450a9a2fbc1c382f9152a05ac31d922b10ea19ca31dc235188a0dbc31d864713f115365ae95b9046a31141cd87550a9a27f4210867693fb199c1c5828d0aaa154c34b86a50e860da24fcc39b0eaa08d462285550aa61a842cf916715f217f45d44451851e567a225c4510c72112a419c5e10bbe18ca365d5030d1919ce8e186768c3f08d4622838b0cce0a3433991c50e5e059430f46738b4e12dc2b88567085646e454a45f590e21156677930c87371fac4398235188a1b2c6458455193217d46508bef05f20e1c368839b0c7619ca1cdc7eb046a31141cd836e8c3f1a641b745f5846a31148b28bef07020e7417c8a9516ba05ac95d44558c3e20e44fc864f0cb61a343448455194220cc5ae839d262a0b242fa847905c9115630f89f90c9e1a2430a868d0cb61b2c64588731072197c36794b9044e27f45ae94bb05960e0422a93530e5d27f63658c8b10e608d4622838b13fa19da4fcc6cb191621cc41c8235188a1f8c63289f916ba20cc650838b13f920ceace8615106527f633086cf0af21cba4fcc7e318ca19843658c8b0c3e21cc41c85ed194252ec3678579252921ae2ec828d2ab91b2e11a8c450d962d7414687eb10e610c43f18c650cd221ac335866d19323284367838b0e5e15c4258856d279e0594a508af890d7187c3658b5d0fd620e4344886b05360a7c5f78431046a311414689fd13f20be4702838306de059443385a907562be2435c61516ba21ac2ef8c9910674c345f746cb8c3e19c414992212802106c43587e30bc2177c319828304fe538a30fc235188a2ea430f8c1907421fac419816511021a0c37687450d96322c8968c7d0b42209457c46cb846a311430f8c190fd60e6c419461f8fd608d462283a90c3e322c365854d19951b2e11a86cb1889187e11a8c4507521fac30f95b516b9187e11a8c450c3e1b2e17c8bee8c3f08d462283a90d0622043f58ccb02ca187c64e92590b1e19e625891a68c3f19c444089fd13f21a243118625225a31f4375874524fa163c2d0807515f2048c10681f88a9b08d4622839b82d62a521a3c2f926120e1c36886ca846b19e45f783470a9a0dec5d491eb18323274122861f04c60e6c11a8b5d1ac6425a791c28506c508e614182388cf319e464c83470a9a187c1cd823516ba0de435c938517de08ac8398d63871e2a5233cc3470a9a47ac1bd823513fa27e430f837923a61ac435c83050ca20a8ca63929d078e00a22a6c347073608d45ae838107322a546508bef0da219e443787c90a9a0a748f382f505ce0b8c46493891ac6475464c822b1fb638240c983169ac715341a3829d23ce0bd499e8c19073619e443792490dda0b8c1208327068a0ef4195811505ce1b1435c867510d221dc4389229193a097c33f94a72592358c1f181ef0a4e31f22a6c67910d221dc2a6467997de0e646508a95068e08d45ae91c325c231942be9211191515365d48683068e0e6c4fe89f90cea153460c8d6318fa3c8c64e94cd24b22be42c7859f0cf13c8e5d486831ac631f41cc8ca1046a2d743338bef152a3c8c645857d22d621c467793112a5e18549868c989e470d1c5d486831ac644b463e4d63868e0e6c4fe89f90dd61d142c7859d0cf310b4645454d868e2ea434186750732328411a8b5d05162fbc3688667152a0e6c4fe89f906320bdc37687450b1e10b4645857d22d621c4437854d193a1674a998c7c8ceb0c0c15091e68a9b176c96f854d10691406717818d205d0f6635891ee868f14046248c8b0cf2460c5f783d9152a0e6c11a8b5d068e19d42c38c99045641ec0d18f22868f0d1c2808c49191619e48c18bef07b2080454a89f913fa05f40bf91c702f62be41cd823516ba3194a60809510b238242ae822b1c9a32642d086df2aa231f233cd24507b114061ec8201068e0bf46248c8b152a27e44fe817d02fe471c0bd8af9073608d45ae87290cf2460c1aa823f09621b7c89c850118fa3194a6085a1012a21642ae8e4c8cf308d49c48bef07b208041a382fd1892322c54a817b15f205f41cd8b5d0676041c37086ff0dfa4f348cd8c7d193a01bc03485a10cfe08dca3087450436216443d916d0ae21d4c9708ca087b30f646248c8b06ea358c8ba43d9846a2d746248c8b152a45d4a32867928c605ec964817d02fe) (ReplayFast.packedGroup 6 0x51c81f440b815e342c076804f1aa2051c088810b0efa1f8410493b71aea1c141a9409780f6034404b4111815e342c0278d510412051c082802d0d6a1b0436186bb0bbe1794356830d061634d46aa8037276e236c11e919f0586352c6ba82a71a8a32dc068803f19ba1d9c3ae84c728ca35ac23e90e6815f013c6a880af061a34d49db9294815f04440578d35196e19543258d4b05960ab45144111815e32dc205804f1aa208240a3802d0bbe17842f293b7047a467c6ba82a71a8a044401f875914ba186452d440b81a2352a057c1050d821ab4057420984ea352a057d48909d1013e05787652566352c2058d1d041203543c0804f0c961ab494a8285242a106c3df83610e6e0e6439a940f282606242ae94b88f7f19542f08285242a106c664835922c64dd493588b5112a3514122888c8f03038c06f8cb719a21e0403c80968817013c95980e51abe55dc0f493908413013c959819f034632dca448d70809f02bc3b28d0b009e32dc0c98d4b01a21e0466e404f9a164d443df93cb1a6a013c104826f1a95013e959804f081652ec6ba946507fe33cca538d6b0f0a1dcc23e940319a1102e07180331ade102ca2a83fd1aea054c6b5828522f54d4601f946926a235123dfcd4b26aa1efc07680af0eee0654085830f279634d29aac15d2566038c01980af0f46052409e8d6f19e610648c3924b1a8a0a0469a83b51aaa0aac9f542099a9634740a28d0b005a03543ae877104123344a4282db1abd08260168d1d028a035468593d7256611fc6b981bf04111efe1da8d548f03177c2f282a7055a4d5469a40af8caa1e043df935104fa0cc418c91db19e6357c93880af05ce07740e181cf1ae6347468580dd2945529e67985e10bc60fdca539455297635d41ff8d6b07ea11ec23e84ed1ae633440ed8854a9770a1438b9214a8ab0fdc35a86c30d7617843568d6f07fa4efca2a54a78bbe1784a538d6c8f7f1efc6af54a7880e35f46b7871728111efe6a294a71a8a1efc6a58269297635b406c82f0a97735146a582690f7e1d0c6b9847f19a2032c17854b99ae61d0c6af54a785ae352a93ac0d91a9502be09e80eb023a13b435a86c30d761784356807102c249d46b780af1ad5528601f826d0eb151a601f803d1a8a0cc4679546587ee102c1ff929da53a35aa689c4d11a25515693a8d6aa7231d0c6b952598c964e4492c8688a7234e4432586890d1a4eb613f9214a7231ad432a86c30c961ab49ba871b0d1a34a419e82e7077a260c06f9244a6eb0d649a84cc98bbe178403393750c65330666481b903763302675c6b50d5a1c6c38e815b07e1332667581cd19914e1601a85e50bc6021c0798028a6eb192c00847d1a2ae1f429b5c3f1252934a62f085e51a3f09fc12f4d138ba635ba301cd1f1a26180c694440b880a102c6b753518bc217949c553298bc2178c2d283f4a5cb13d4a2d52e382e605dc8e352c78caa0b8a961c7b905714afe98695491c09490e9218cd5833e063466a4ce7850a4852662cce7198a070468052bb84fe0972921d24319ad4ad6036806b10654ace325868ca53f1ad4356871ca53b17842f1850f07e94a563258688a48b491410852638c96548a377c6ef0c0d0c4e17c83870625496613f91daa48b19549d681eb05cd34b607c8d2ca4730374173523187e614ba8cdc5df2335485620d8832a407480c2ea85d3220d480e82b85cf20a547463288688a2eb1bfc097926305fa212c901827d17e645d4600946d233616ac25785210a4e2ea4906820f0d1e324c0fe51b999361084a5a51b5854605dc8e4519b895e1b7c89c4c938832324a5f9d1bd17e545d61ac920297e745d45f98c498e8e1d2c4ff4bf3a2ea480c1ac8bf305fa46d450a89e70e9231228bad20324c609f48ed8d62a2db22f41c7896a9ac712bc36e913897e7480c17e812f06f20ed460c4997a6521cba1f8c62f0c6201d202bc9a307e2015c5f9874b135e19b436a89970e692fce021895e932f226c2b8804300ae01242468491008a2644247874b086226bc4ce86d50b262fcc8f78d63132d328625b936a87e31d244d9405780ae26cc3a489a280af19b436e8735229a12442b89097132219b4650858f008e005c00a80570032017402f85890dba267444d959d0e6e358c4cb85090a7a0fc43194d6389522f2c6b1514d8cda1a3284bc0490086109c90a4ca1994217ec26692969ac70e744764ca1935e1d2c4d14c9d882210642434569897a45642b44c998c4253d2645c0450092149a17fc6ff05fe1b1a63ec5b7208131962ae85ac988b02840538671280d30662d581f897df03c49724ba9809251525aec5930b362bc23cbc389012a565489a41e18f2e0782384c2f90e112be643d912710fa1f2443f87b519de198c14682f907061b4c115930d235e0ad418995a5062e17bc20282770f752a5621092b493fb0a341c494d30cd21a84a6149fb812a390a4fcd593077927de0cf8e3a8dcf06ec76b46778e92042218ac59d09520c54373837110f6061a105ce490b723932084c20b194219b408491a919150e6e20783f4846b12c42b7420b846a31141058ba907520a3c54a838d0fc63194332858517de0da617c86d106d1082e105839b0cee19ac8ea86890ea703049734677873630641058c990cee17f45ae46778d9e197c2ec86ed046a31141d282fb04162a541c681091916)) (q (ReplayFast.packedGroup 6 0x15d42518d71019a0d3c3ae40cd894635c42ba8619019a0d3e2ef85e5262608e4078c7010002337c2f084d11ade1c1c6a88ab9256503362518d710002337c268858d1ade126c6b685cf0002337c2518d7109a235bc2c6849b1ada101c329864b08de10e42ba86190e020d3c2ef85e10eea3544a04805f08264e74685816b02d203c466880cd294a447c24c40f18002337c9ce803500fe0e6c07891c68eeb000466f84a31ae213446b787070c31128e2ba86190e020d3ca5c86b50ca61b04361864b0d5a15c43ba85770afa131c3b484e108da128c9d694bb19e6351419d8d510642306a3bac5710c961ab439a875d8e961d1c54b45758c320d3c2ef85e11aea1d746b887750ef64f242ba8a9d0c2e2a823bdc5df0bc215dc2be8c9f0c2e326a3b4d3530efa1da23bac4c70ebb000466f84d11aea18643818d6e8c331dd430c800119be13449e693bf256518663ba94b90b5a1f8c0008cdf0bbe17942c6931309a235bc3ae877b02122a4451a8619047234d41158a588ef752e432a85d30b9e34746b681ef03da11ec6af82e71a9633446798d6b05b613d4523475d9ade4c4c3bd85d30b9e34746b680e50eb91dee3259535196e35bc0008cdf0bc2178c08481110a960fd46b593cd09ea33ca3bac34f0c961ab46b887350ef64d4c3ba877d8aee15ec633477b8ca6192c91f4775952e15cc2e48a7f093635b23b4d353152e15cc53f46198d6a1ab438c864b0d5a134439a44a38002337c07893ff09a24fc46858d7103da064468e439b9ad614a435a86c10caa1b0c679852309ea479c618434f8002337c1a78d7109a235bc2518d1d0ba60e6c64684a31a3a000466f834f1ae213446b7858d08721d1c30c8863094a35b230cc9df006a1ad4356874702121c6438e815907e1128e0008cdf069e35c41cd84d10b1a1ad4329864b0d5a055c96684a313be32343a381090f561c62251cd6f0002337c01a85cf1ada1d243a589ed192a128c9b7439b8c324c4c1cd4619869e35c40008cdf0c321d9468e84d11ade1d7407285cf1ad91d766b7800119be4c4c3ae8cb702ae52e435a86550d861ab4a518211289e342c0f781991abe479c6688d55076a352c1738d510e3a0cf416d87072b191d9e23094968ecb00046898cde8c334c4c1a78d7116a6186465b80950b16316a3aec58b26751866989834f1ae2192c2c59534869f0d3c30c89df151215c4a5c800119be194c36086550c961ab4646858509c2316c0ad846d08e6038c9ce8d0b0322347410881ef1abe352c1738cd105b62e7a30cc5710ca6192c1a78619012611cc3ac857f951e15fc53b47598b02160c62f46198002337c2b886ad0d820d3c270815b2972194c32a864b196e18642c0858313da317c9ce846d1a16038c0c88d1d042207bc6af8d4b05ce334416d8ba28c3332dca5c85710d5a1b041a784e10002337c0ad86530caa192c547857f14ee11b407185cd1a3a08440f78d5f19a2352c17382db1491131e3259398873728cc2ef8a8b0bca295c11e822b1a690d3e325857127310aee36086ad09c108ce0219384845b1c0c6ba42098bc2178c1cd4111969a025462a410b8002134466f40af81ba0842027d3cd19e500262688d6e8003000402783bc8003000465b80e1020a1b0435680090422057c27340099abe000465b822d1a96013c6a881470d6a1b0c0db800906320cec19e9185015e07ac3ec8d0b19a21db406582db273500260008cb70066013c08286c10caa1b0c2f085e50bc6002402380af04c60b9c03f81eb268500266a5804f1aa2357c0008cb7045a351496382d7063a2daa000c04f001200040c98d0b033e34740578d45035a35c40d58d551a96354435a86550d86357c171833b05ae0c745bd87430e9235cc5c181e9073249da057c6b50caa1b0c2f085e5015e4b240f381e505ce0cf413140af8caa17842f2825f23b648e435a86c3248a054419e4009809e08246a84001815e35b40278d51028e000467980eb022232dc116810b24ea0022116c04f1aa2177c2f2830d061634d46aa82c3047904460008cf301d600f40578d6d009e35440a3802d0bbe1794069800902160c3469a93b7047a352c6be82a722290026075803d1ada013c6a88147005a17842f187750ef61dfc90783f71afa0fec6b583f509da047418c83211a523512000c0af1ada013c6a88147005a011408882330ef649d40008cd100761d643d1834f1a6a0c3415d810b1a1603a4004822d081632dc1568d4a881717942f180332b750d3e0578d6d24ea04440008cd1009e352c01d8d51028e00b42ef85e5233e08f46a282a7112500060578d6d24ea08cc3bd8111008a013c6a88147005a177c2f28d4b000234d401b8d2d1a1603b4085830b233e4edc11e8d551a8a35d415382c3294232dc3b28096800308cc3bd8d4b015e35b493a8111008a013c6a88147005a0c3415d810b1a1600040048d2d0eb200cc3d18cb7055a08b2119c0af1ada49d401680af1ada04440278d51028e483c01f8d45009e35442ef919f1a6a0c34448411187ee101c1fd929d1add02be2058d35015e342c076804f1aa2051c088810b0ef61da46a58233196e0ab404b4233820a1b043568233292e11842744233881634d40578d0b01da013c6a881470222042c3be87e10ef61e9c10485e1054e08cc9a08d4514ba131c6ba93ad069e34a2263c04f1aa2) (ReplayFast.packedGroup 6 0x80447a88fb1202238447786eb246a12a436991ef104245bc1cc82f911d5080600686d9157246ac00688490c2a2934294835900ca018c0308067002619b487291ef0d1a55941de8381073212442b882010422030417482e704820a244b187e9104620b42eb89bb13ba22a443c89a092c733bc914930d10be258a4e1c00d157246ac36d8039006a4fb4031806100ca019c4e989c3247627bc62484a90ae619b4457868d09222f2a406c00d19a200348728a110cfe0044328901d123200e401a93ed13b61bac4b586d910921854303c2e3261a0904418880d0c0d334601c85fb1415312600680390bf63122664c6f50c421c6265bc6212b39273665b89cf0b26273265bc5970b3a2772624d01d1211281e376915e93cf16748d249c59afe4482319c3f30c6500365038c49142a1b7455c800d021227144f388b70cc247bc98a83810732244c4d68095051a2812006c033001e003401b874b13762774454901d23de24041cc8959012a26840c4822b02d6374a503ca150db627bc3a58a06989346ac50acc4902121d2450a45ff806e00e436f866b0bfd2ae6258803500721b7455c4c658bb246ca5f9c2af20dd2ae62c484e894ef3c546fe81931f9d295e3329280949307540e68f8e948f3ab40e88e7693db1b1427449b58d521adc27449b19f924cac7c349a78aa2154c2548421136924d69cb855092173c5ca7b8fd0919736ac786818d1de915364d386db1361004e29680751196153400948f1a7261a32009c0c10026163ca96825907ea50e22a6c8cb018214b403a858f281e504c8a588f1225e54dc06091f9006a00dc01c93ed099e4e4c2ff854c91e32fcc0c448cf9376164c4dc48cb8a5a01d446588f10862163c88888cf0e92235a478c8cb0b1e14b403a8431006a00e42d0859b139e4fb488881090e8e27fa465c52d00ea232c4788593119d23c629680750b3e232a36dc6db248d232e465859b13b920a61ce82930cf64f922f4c0470086196c172452d808e010c17442e185c219bc170852d0cd624d42f48fbb007e3e5c52382e10cd646447c989ed1b9e111447882ad1f3917a601f8f97148e0b8433591911f2627b46e7852d081e1a144148f9d1f7e3ed415685e91215291e33882e093db00ec744941d0cde0b8249acfb511b710344144895855a3e4a170c03f1f2e14b401d8e8905c218347ad42e18a5a00fc7cb82e119fa00ec7448cfb0902087c23e825d04fe1a2a170c03b1d1200fc7cb852d19fa33ec1708480912705cc18293228813102492d4891a4f6096a446c4c509ae1b1a180c30102051ea63d4800090c70004a4487a9879e1ab43d442bb80020f3c15d47d982ae08423dfd3e100011ea636084e88f4f1bb417d8314848f091c08c47a381da04323c5c70702111e063b693628eff0a14909477d8caa17842f2827d04ba4a8c8c3477b9a1a062c670453189ea14c23bac4070926205c298476f9b0233fc6bd476581de1ea230cc285232915d61cb92828947173c084440b8e962a0a1cdc8b9042a22521a7c64b29761a22119c07926b9000600080c981924aca116cd79045a13c42798cf4845b35dc27d8cf684130544a134171808a03e4205416f83d204fe072810b82be0842066c0e1042103262ef85e3082a512a03bc209091d013e35a86c1008a0124291400981de046a000d4b9019a16a40008cdf001234740ab94b9019a194c10891fb01ca037499484888013000466f804f021635bc0a594b9019a04fc2ae8d0b0012151c1cd85a501924ca46b584f5150605bc2e8807700f635b49f18cb6819303244b0839b021635bca5c80cd001235b42e885a91445042e085813f9ae204fc68e85cd027e34740008cdf019a1b04329856d046633440798009297200d42f285e30d5a22ac8ac8a23038233cc9f884e0827f000466f80cd0d82194c2b6823329721ab4a2e84e1276651242444009819a000466f86530d82002409f8d710ada05c468e815701ca517410841718002337c0d393d1196d04fe064800119be1ad4356813f09a24a1438e413fa97203342ae8d0b001203240008cdf006a005c00e93e3196e06340cc8d1d1aaa03941da8cea80130334a5c800119be002468e8157027e03842d48210827f52e4066813f0aba342c0008cdf001234740648cb70332355426883b5253d04fe0008cdf019a52e432986c10d5a15b4270823327661222004c0cd0002337c32986c10c9600246b8856d08da069c0798cdb196d00266b680cd2972000466f855d1a164ed400480c90002337c294840724da013c0a5839b01de04fc2988935278904fe2f085e309da13d4a208d6a8193128c68e80c9069e0422078c2db26b9032606694b90002337c32580c90b4e04fc6b782bb02e21c1c6a893cb01e21a1a0b8c00119be033406494b90b4e04fc6b781710e0e35420b8c00119be033406494b90b4e04fc6b785e127962ae4116413f806a194c360815b0a8a017c26893a50ad9032609f8d6b019252e423f92b2827f0334a5c864b2652104c20786868193128c68e8cd1019203342a394b90002337c32986c10d5a0f8c2d28489029e33cc0e0813f02e2342c63284e102b6505a0b8c0ef00fa500c89d876f042a1e2c0b844a3819a52e42d4800119be055c2ef864b0bc208448fd92c901ca18cc345439b8002337c0dc81c11a1608cc668434f8b9a1d946b840cd8c32))) (q (q (ReplayFast.packedGroup 6 0xa6006802880eb003403a49638e521c9c0c249598d0624aa4aac6b90e390abe15782ab1b19253e15782ab1c15252eac683af0752300a4a2c6cf1a7524ee13092cb04fe1c82396c16d075649fc396892a926f050408c4931875a4bb22bcc15f0af10196146806480c30be403043158dd60c52495c6eb188522de369953e811b023445b43138da20c4a3acc5770eb124a60a8944e85ff179417f41b3874206ca1fcc3f9288502fe21980be86d310441b444b9897255ea472c4af11c90b8601e82e0924f079c9bd4925872e52da490c4272a111e8637487a0923b1b4c92044b38d5e12ca003c1db027a03ac27d800727b124661c6917692270034a88488da3322232484c4af0a7a2142480c64f091123ee0e381d91f1123d635486af0a4523be6ff905311d71114826439b8736226a472c049008a14f437b852291c3194417148d78092011425b9482919f071c0e18e88917b170c82a48b7801a0a84a3c48b3a2e2188491094232321120e241865c915f0374a27451982a64fbc19a8131026e14643b548a987f6101c72a4525801a53ac29248a78cde4372450c6250d111fe600691628ea3003459c4579a3f61512033c067154632542bd8c6e80cf019c2c285791519001e3b987f9015a001c1f240c78056031c3a8489fa8364f8c2714899810215740c14889895e1bdc69e4879820e4c0419e48518db2139241dc26b0642047e1a8942b023d20b616d82d9213d1f4675f8eb905ae3b523d1c6f70db24a2215ac383051a0be411586d30cc621c4437886919de1ed43e4915722420ad4ad282b906260c5c1b7840504ea064c0a387a28f63008401281888eaf2b541d28adc84e700bc139411b8286046a05fc29f017e024236dc29d05c519ee33d82d1059a086c11d45ff8cd6189ca49454d801a01144d543698a1e4e3c01283f484030c7c938406794fa15f462e40639d420b7481140618da20e1cac540399d860b648494037838e07647c140359c0a08ac3e84033833e062c6eb40118da64bd2006c06106d217fc5058a15002219c448c896b0456003449d828b13fe00e401a93ed13b6165c3758063139200cc01b88bd22da02542c091251c22383c3d8858d10ee16a499788d680c701843378011142901860318061105a20ec444806712261d2c480406786d220ec10086610bb21a0c9ac8381073223ac14794c3157223ea032c38904561d5c7024061905a0a2c36d83690dba2ae4031866900c222bc4f191ef012a27bc1c08399140a1532031d1ab15721b7441686831372227c33691ef0e6a252c4678381073215c44c783a905f205ac8ad893480c3198c2ec8ab90dba20b4145868300c60184032806710f2229c8f78421111e0e041cc883511321fa442848798cc6176455c86dd105a0a2c341887912aa108441a882313fa4d844a24879a3562ae41458683045652d41c7912508421ec443c915710a30ea47e0482d8db6003401a80391262176448e86d312561d2c49b93590732248417c882d15724fb48d58929124e4a4c49248459e6a38840cf902890770e74a70480d861e0c3471647b9861a38ba324c5610311110636a9314887f1b3c4f343698e92203400685ff06d210fc49543698e8e199439586710022259c1b48585116d10fe3a489590e9224043418749051627bc21ec3910cca17641158441224210f497088710f6a10fc41a443d887a1124961864888830e4433288311076206c42287b910de0ae422092e0887f10fc15c482d801a00d401c86e30dd624dc9f6892690530ebc115824520c120363958a150e561d24008866f13750da60068937006600dc168885105960e044d6828907520da2303c3a92611175e17b8c6486f704bc083420192321b6c4844013853a435a007d2e113ea4482006c063001e004c01c800d006a4fb409a8033006e20a480e837b19d21cac3a486070bf600444f7866f0d9e26ec04a8585101a0bdc11582012a390dee4148039001a00d49f6882d06f6175c8d58ab9129627344aa894f095216443b0c4912299175e4b5837b905a20a4031800f002600e4006803527da04d436c8033006e0dec2588ab909d2181c4ed89ff0b0e00442cb89c919a202541158da31b7a384408b855d11ae374c9c9818b03de37aa1bdc82d0072003401a93ed00260dec30380110dda0bdc33785d686f700e4006803527da27344148013006600dc8d589c30bb21b4c115837b12ea25cc4bd89770dd652b4949839905f225ba1bdc039001a00d49f689cd138608ac8d588290db21d8425384e90ae20dec40d886a86f71f9c410957310f2269c2548165132a0e641bd4879806600dc4dc899b073252b23b0c2f70dda00e4006803527da27344e186d30bb21d84418886ba4664c32416d01d0072003401a93ed0026246448088e511ea1b6c8d58ab90dda242447788fb11c2176436982f7252520a64548039001a00d49f688a10db21d242cb88bd23562ae44e191ef105232dc44f88a70732222445992350842226433f875510d52036666896a8baf175c4e446079e5a26222ebc9db19a227fc4f585d90da64a4a100ce09063e36f2009c00d0072004c4068749040217ec4f74201802620343a4800d0db200e401a93ed199a273c375901d21ca00444248ce913e6194430a867f0c0d004e032806300c2019c00989c30bb2003455c91ab0db200e401a93ed1052) (ReplayFast.packedGroup 6 0x4a227ec53d021112661d283af16d91026149882a87c70a0416842bf81c60afc1b8d40728ad0d7601580d1241d0bae0a183fd0a610a7e06c8498853715dca4e4247853a4cf42f48912815704b42c992a6800b09dc204400384d2146c3b880ab0006001412341298a5e0fbc06082eb053e0a6c4e180290252432a194c3a926590946210857b0a9d078e37686f70a7a463c25787a3068a185419481151a6504b63a4812c830f1bd430e86d70e3504b634b8791025a078c0c3859304a232641f1862124121f345cb86eb095215cc91a90fb104211ec40890f10b9e13f2128c62119321a24347847d2725061e0f18187025a1e4434b859311021a1c41c8bb1093a0a74171942317ea467c651892516ce4c34115861520f648242b98c6c83c704b43c8859311021a1c34187450dc21bb4375881b18424bf41ae4187825a1e442c988810d0e061c0f186830e8a1bb43758c212446303a0f1c371025a1bd431087911102164c12887450dda078a128c63d025a0dc492e82410c421bd40c387910faa1cf412887cd170612a417d83270d4e0d14364871a84a31cf4096925d04a219040c388b30bfe188464c87910d2e164c904868f11b6151c60f8c0908f615cc881454799321884347840f24ba090437a94f10faa1fac17d8327235e0d141c09471077e057c072807486e3061c3c8859311021a1c3f58c210dda1d1432083711541078e3758800830f04b492b812d0f22164c440868706b21f8c1db8c6d070215cc0c38aa0825b1e442c988810e961d242a381e30d0e329c3f588390259078e2c988810d0e1d2c3c88749194e151c64287eb0dda1d14320863f0d062ecc3f1956718de2c042b98aa306e205a41038c530aa60a7441382e70f36078a2a3c59311021a1c3a587910e92329c34b87eb0a8e13b437587450c821a0c5d987e318de15cc3c98c2315460dc462991bd0b5a43ea1b8c2fb02d60dc23c9c25922260ba424290fa8f2319b434b8a70830f05ac0c3469f82d644d234bc6970b2615c434f87ca830f22043f581868d3f110444086870fd64d641c08399196e12743c9818786d61a940c346978f96164c440874b0fd620e436e91ef07320e0498a866d0ae21a1c34486150d3e475434b849d0f261a941b5469fa3de0e6498a87b707021a7c3c886a502d60daa34fd1ef262a0e041cc87910f6e05ac0c346978cda1b742c5868d262a31ac54f84910b222d92096cc23190a12bc34b952f262204b43418ca50c2a16ac3a28b010d3e4bfc629946f16d24c345fb481b8c42200636c87a30e360d6460747ff8dea4a823e6d22317391ece37a94f10db21bd4310868f0f661c6c25087f88f97151c8ae47b79476297c7028a728f2712740b58a5d1c0a28e23c8cc4b179a4c3459d478f8dda308234bcc85176647e461146878cfe443a0c3c93506da1a7c0c340b7816e083c0fe46378e4a19b432e40bd9802454c05e89c28c4b12849dd425384a61894a9444338dba139a044c6fd29e248c41f9931104ae04b435e898908664abc24780890bcd04b6988923104fe095c1f986fd29e2277428e883d025a05544ba89ef091d112e04a88030f6a18dc225444fa46a05aca4c4311841e083403a42b992de0f320dac311070200bc016844f072e06d44b4891705721a1c4c382f7284628242f786d32aa91a1e3948031000200bc01683590df20bf44279389067a4f34793897f1e490ae6331866914120f7c4e341b593ea06d43339423120d06d6a11802b005e00b448388ad12ba4b84368887110de21cc3da87c90f2a0ae418b81b505160bd40b29323125d113e3f18311089e0e7c338869728461a1a34bc02b00621a5c41c880522a2112a343c8ad0d0e269234bc9fd0cc217bc4b446879412257436891c30f9a1e3a227c9c712922634368878f0f9633bca1189fd13810c462208399226255c436a8725070200c4000802b005e00b43998589089e26644c68897128623a44cf8421100219a43e493210ffe207490f89930dee12bc8c786c7068a0bd4188444f805600c4016844f0d0e254c4a488df02d619a40da87932641113e015802f0062229444e8887084219a414682b923ae113a343c2f9005600bc0168687142a23e2343c02b005e00c401686870f2220040da816b136d1a1e14682f9005600bc018802d10361f2489083170d2e26dc4f091250f6e201422584910c4e1a1a4fec02f0062197c4fe4ab9810206024fac65f13ea251250ac16b0d2e53ba508c7f9231d282ea43868e93ff0d641db478f805e00b41c395588bdf00bc01886d30bdd1a66352836e8d2f1a6434b802b005a05ac0da93b90f1d27d64fa802f006227f636785ee8637073c0a0831f126e50ac8c2409781a209a418d80968efb1da43ac8c8c801b00343be49f3801a4daa4f7c00d192527ae00692e287e300341f849e3801a2ea2216c00d085915a6006856893bb003499b4255801a09524edc00d2a79274e00691fe939f003498b49cd801a4baa4e4c00d26ed270e00694ea937700348ac49b9801a51b24d6c00d249526ae006947a9353003498549a7801a4e921a1c00d0685268600693a89337003498c4995801a4ae24c7c00d268d26260069036930300344c0435b801a0d6a4bdc00d222d25de00689a892eb00348f14973801a4732214c00d085125be00691e890cf0034433496b801a461a4b3c00d22f5)) (q (ReplayFast.packedGroup 6 0x32dc22081e1146a28e44458a2b0de256845199293146220148c741e1888232dc17085d90156293402b82f90da64d641c082670f365684407866d0daa1f2c402871d231e1b849ac838104ce015c17080ab0f361b4c52685d92ae215c422087b903c22042402c54b1009078617c9293164a2ab40b394a9040e166408b81e090232d2c555842125b61c22407c905122223f447388e50de24a4c47b47cb8cda152c3e588058c121fe23e5c0ab0e421f541de47b996a64a645a6479b85f24afc70286150fd21f9c3908cef0f920d144e244e18eaa1e5427047938b122f82055c66d01560d643c8d3fd0d1102ae33680ab0d110cfe3dc8e08815719b42a5914d094202ac38580570f220bd417d854307e20114023833f12811e4630a86310f22150c318805726b20e0422083f1111e238c4ad828d2b42463c4ab844f12a102ae30a82e100ae099c22092bf0a860fc405589048f2344c4170805704ce11043c992bf11e61e423c9d131129a1e462a180748157015c13395710ae21104ad0918f0a860fc447b888b11fa12a40b580aa8d971b2c2e985d521dd1b2e82185cf20811a9684e85d320491a7ea07941303111a660a3814d1ecd1a4e7bf81c11d39153e1468e05235e2eea170d42305c1138604a866925f10b8665b826700ae110434b82e109c219b4ad089e5191e2f8c702922b11061a1c2a5934d18e6182450844e18d3e1fac3aa854f2356325c634859309c1153e34f922b11064d641c095710bb619fc34385930932162c6304499851a19a4a6142e1851a2a6452d85db0cfe56848d58e05151629ec3f4866929b1015e3c9959d26b20e6465b849d04ce55c42b8866d0882185402b86a505c21a3424c91ab2b421a4c343887f10f633bc8e786990d96153c2108c27261a2f0a365cbc505ee2fea34cca2d165e094459946938b1e30bc444847d25cd1266318866d0d262932170c2e10d322932170c05726b20e6422082e1161e0bdc58f42e180ae18549ac8399196e12742ed82e105ee2db45e4868105be0a2cad091ab0cc620fc88e8bc508422f0a170d359073255c42b8866d176a298cad091ab17f62fe4210849880af18549ac8399196e1274133838108821b5402b8a4d05c21b2c38e83450f221e6c3e98bb5123a2ffa3cdcb6d123a2e2a3c8cb1f0fa62c12365c057149a32dc170861526b20e6424e826708821bdcad08c2f0d0e21fc677922910be1b2c3c8930d163e0b7c582479196da09145da46cb97fe0b7c5c542e180ae1104522866d0d1a0b4c526862f0c624d641cc8cb704ce55c42b881b508821b5497380431192037c3fc83f10e3a0ef409d86f7135a11f423f95a1185e41f487690bd218e393417090f704e203441fe925a80af4d641cc80570a860fc4364c66d0c111a669ac839900ae1c2c38b8631196e1b5434c887884cf19b436a8267149a212448786928d33260c1f883bd01ca4532349c41d06b21a3467680e5135a057c0838323808e0fc2133c66d0646099c34444ff87520e945814323a35656849ac8399070219b465b832307520e941d584ff0d120eac1d283a9051a189c3498b7f16fa2ddc52085db0cfe198ca6146938d1a4b9c23e847f1112030450e8acf15a21d5c56182f9089d13fe65b897916f21a645694323ab424d641cc8cb7064626745fd83b1075e2b6c34c8b8686474d641cc91ab2ae215c43368323176a298c5fc84212b3a126633480950c2a189c5ff930d107220143654323a6b20e6465b849d0dd2176c8d595710ae20e0433683b1075e567430a8627093212a41918c2717861b4c98682f723950c8e254859d0dd21084191854f178e31042eb88208933189c30a84ff170a12645c5918f05ee0d1448e44ff8d1a4b9c23e847f1112030456c43238b2619a41d7867f0dd2176c25492351046208491494d91022217c1448241064a0c8c27f92930b9e164417186928d33567431787d52ad61cf2133c62f2b424d641cc84410d32099c59983a516491a66ad09359073232dc2208699166623b458f84a907620ebc5988aa7160a1b248c74699ab4211041d28b2509521e42133d1ab196e1e6c1d283ab0d322c9c5958b0d16421ba417c82672b3a20843138c650d2d1a66ab8857126b20e0433686d5149a212434c85290a861bac2ce87cb008a045440d84ff155e286414d880e8f970d6408380470f951e6e8d59359073219b436a8b3511da2cbc13388210f362c7c52688490a861f2e30483f08f374d641cc8cb7093a1ba458782f718ca1a5c3c9c6272b391e4665b83a9074a0eac34c8b23154a239c58187a3231e18bc364d56b0ff11a6697e8aab11ee206a14dd127239e05ac14d85510c8e1a6234bc7cb0f2655c43cd8b370d922ac41d586970f251b263c88b630d921f2c486881b8daa2124400cced0fab083410783f08f371e4c3cd8b610d920d641cc83b68f9b27dc7a2469796b6162451b869716a91b2636487cb96c21e6e3a58b5a8d932ca4364879396c61e463a48b5a8e7b1fe41de46c98cda55949ac8399166e28dc5ad86c90b122d52364c3a50d2f164c34b436d851e0ea41b6469782d646ac5a284210af6154c3aa812d16b51386210829a81931b1c06484e0879b0fbc1e64641860a05cc1bc463d9e1e06946d6461da8ee13ec8f045e9894202e42a3c9010d1901861d080608a630be4632451b8b2e1674646412984b2) (q (ReplayFast.packedGroup 6 0x296454b838714dd2aee6fd81ad20a52ade7c69045039e3f42416c82d0fa12ac616b82db1d3d2ab66d881a71ec52aae0cf81a31cad29768168a5d1e110b3e3258655059d2aa632792d2954f2aac5538aa91b4206c478b4aab955606940d081a91b692aaea6d81a3034e36aa554c1af295637fa553cdf329563c32552cf1b1c06064c7ea42c5857a0b1254cc1931bf52a2e0ad926e94f7067c0d18d9894bb06b46f74a5b843608f2526d06721460c347994a49860a00a23d7c64f0f5d291e80290f303aa3b4215cc2b9005128fea1f913c94731fc41fc4a37861a434a086c147021928ce79b90a7061a41aa518c041007e00ec75b4a1984fa0cb411040d781ae2862517c1c303823b424e2c0411389286e50d81bd03723e6250dcfe303863dc2135c26504c209aa06bc0d501ad286606b80d901a237ea50ac02d005e00ac6d1494d9dbe3c3c0ec8e68929325344a449ed8d6227b2504c1cf1f8d27de01e89f69363072473a48fb9d0623ec7d643f5891a10bc1fa49499362252474581d91ed927f60dc81c3038a402a10ec21d047a179436347818f02031a4fbc03f007639e24f7c03d13dd27d64fa8fe303b23dc24fac1d3039a3e624b2c9650a4527be01d8e7693cb3dec0e19006929b25244a681c7038639d206bc9e5019e035c71249e59bde034c81549b79d4e23ec8204999936e266473249e1883a15124eec83f0e89271e1568696938b00ec74043cb879613a24e1c1c903823baa4e0c1c11b9d26de0e081c71dcd269606580d11b21267e07c81349333070c737499385ae0b6c735431b81de0c6a4c6c66f2a9521569c9868887a3215499a83d09313104428781550a89261e1c083b685570aac12f497f8c9a1a324bcc7290e4a1d243a582d518a509e639385ac84e309c4854826f20e109c6138827520d909ae135827904ee09a484a427984d6421c13690ac84d709ac13c8275212125a6138944c92cb07cc28e434d827a0c7c100942b0699257696e802892af0ecc1d88b76906f21040d2883692a71bec291491d85f20e0caab891c92a3108491b494f9d463f1c0e68f84919706540cc8da090832104465494d9eee3f240e08e94929325240e981bd039e39da4a4c9b1037606e473f400385b2000a479c94311e606e40df8e889287250c4798a4692873a2c7b681db1fa520ee0a0883a9283387479881931fbd24d67b98ee30326370a497c5931501245e1eb8028922704d40fb43a187420e9c1d18a408743286c1d08a1c9137226c1c588c08f4f05b43d3491182ba03943a8490d895e14ec2734907808627ba47ec21b046d1d96203876491f3195c24448f781f252fa479c1bb149123a683d90c5061a3d52472c16b0629237e37585a1226d22b60b5836f245e3c7227fcef71f92067c6ee42e1a08a3d540c5900884bf13fc17042218442097a452cb27022e2d32224d04b089237ea44ac8951f391d5e447875716a52276541859d1511225e5cd859d173d223e2c985971695221e2c491a90c9e50c2440c0230225217ea3a84e6907f1bb437486eb18191f3617c87cc907b400480284451bb920e60c9818d1e1d1e4e10783bc82c708340b14539880e14e207fc0ff0f2520ae2208a232b122b72220c44114de05a461c444182ce05b454442b188820ac22fbc5f71489209e6db8e39061a384240dc81b1cc636dc0cb8de69037206c80d81ad1e01206e0c9819b1ed520461e78a3f000249423cbc58102ce081c3cb480f808a011c083422384460a9400e83068f9b0bdc5fe47cb808e09fc03a47b9a5de45823d6c23f148a0d7c390479b8952164210ec21d047900d617c838300691e4e9558188894f253c25347578b3a2d323a9c1e707751c269f688db11111bc637885930b2e2f62378cbe10b3a2f6a158c2b12a562bba158c59f2a750aae85a86f105560ac471546f197e6384231ec63d1bea40cc0d58f0e8c7b1f340d0863c8dc30ebc52146d587561d5a330c011247a44822a7c6f70f59129e83a82ad1c7912661578eaf055a364a227c389093111062cd85970b262ba2193c32716d60ecc5614327875e0ec455b42e1960a0ebc58f429b85362e241d78bfc85370ea41d28b7a84cf2aec1d88b7483c34e2417140ab8dda0c9a02bc4410daa32dc9ac866d0702099c02b82e1226202ac52681e1089e1e6c5a388f31686129c343859705362cfa253ccb703c244c422093590702099c02b82e101561b543368a4d089e1e6c5a38b210de228bc17c887d10f6319489384a706d61c24a54816516824d5c554444f87022c445ea8bb717a6527c894894d0d0e165c5e8829b900a45220f0c05705360a340f080ab149a0b84133957126b20e0465b86d50dc21c8438e86f70a9e29745f68bbf17ba0bec22795a117c9153e1c0867f0a9e1a1c3308bbd0b2e2ee2330c67f051a19842ec8381293e1fa4a6c87930c2a0e04a4f87e924520b7c33f854f0d0e165c2cd8b6f0ea62b12370c1e10cda32dc3dc86e112b620123dcc96510091b869ac83b5053602ac52682e100ae099c1c0867f0a9e1a1c2e085b92085153e14686610bb221fc43d94d9224e56842a7429b83c219b422088e3100a11040f080ab149a2c3465b8b190de22c5c9ac8a2900ae099cab8857107021b5438e86f7162619fc2cb874510f60a6cad08b1483c34d641c0826700ae0b84055879b0da60be452685d90cda) (ReplayFast.packedGroup 6 0x28963a58a24991f3d5c863830d20f931ce75681d91f1d31b632a86c313d6479a5e8c5770b062f42635d00b1eae064c7264c698d1218243e54c4b91920294a4b808509153126691818d1979310e2c684cd29212b465688f8c8ae729f42b98a8c94f729ec7554a6594ca2a32620d19f2b0e45c2613ce191e5e067c8134c219eaa40240c98e4a977f55a43a38b3696cb2efc5b244a5894a482a607c215180e2c9c5de8065182922de5e38b3518822ff43e6834b116d2fee5fd8f191c02064c7e94c0d94ce08545374c0198022cca601c27704de09a48314b3396660b5c16d8d8e96672ccc6ca4c019326064c5ffcbff05ae0b6c7464bff9d2a0b647ee499393263cac16c8e6e97f72fec780818d1b6d2fee0cf818b1bcd2fe695f8a7296230c341568b1097eb306c1a58bf097e71d2c3a48aa28ed3040c33a876923cd2f965e5943297c754945f84bdd9f7a53cc80d4b2b83a607647be4307860e504459542b98f5e0b2c14c82b897ab4b9c3444b6585262d949104ab797aa2ada5eccbd90386070476a4bd99f62071c7434bd597aa070c0dc900897ab3df40de8fb081ab0fec2009100819f033c81680d11bfd033e06a80cf1c512f46ad38c949797107420c868e849f04bc1278106966f085460d4885802e0054021804503062c1459b88849793194c4d391c4978b2d2c8144bc38e2e1a3a5dfc0b524f52eee250807497731894327860884670b6c1194b858fa224b25bbd1290651215e3a488aa8f1f493c1d488572456220c343878f06511a5e32f869691af007cab644558b4e235a01ac66300690ad643882b508a927d6a6b8b771f7a070476e49b183aa3a924a1d0051c8e064c7a848f393ea2e12349c8f312861a4c0e289b0976f2ea468881c9198d2ea60dd81bf19a52dfe5bf8d271a06075c68d4b7d97522df25dac1a313312ea62cd859f15112e464a4847f08fa4fea590c6b1164123ce0b288f28f4f0e943d34969828e25a2324c08f0c9122be0a888ae818f00ec0634763827a1d8a31bc157019912e62f08636885f10bc25c46738b5619ca002c0d90009265e368899693531ca44d44b8b960e2e945b8800f17552e1e7d8900903a243ea5c2cebd1cf6073c7474b7f96fe06fc0e58d0896ff35a40de8d1094db338c5368d2296fb28842c98a22806f54c401b8e7b03863a825bcd18d1b8d099e1d983ab04cd2dde0e281c91d0d2d8e5b1818496eb44acabf430ba80e0c2a58ad59328c101060208b14945728ec516821514552dbe5b78b930af62e7a5b7c5810aee2e425b6cf5f2022064c72b4b6b83ee142c0fd4b678d52549a5b2c7cb05c52d8e39492f096c336ec0d68ede96b71ca41b989eb0d8d2d566c581ad1cd12d2e6fa82ad203d11ce33e87af08e5001e7d28ec51e86436c866800721b12cfe18f831d1f29001e1ff800696670b6470a430b8616027a590c6bf0d862a2a55dc1070f962122555c5ad086250c24b7c049005225bc1e384e891372aac44d48efa69a31ca2f6d3e9283a232421385ec8893316c2ce8c54888723bc221844894db068c0c58d0e925f367c5998dd8913b22742cb892e94cb299410a8a6c861f2aec1878b211e2e063c77f4b2196420674776430f95762cfc0d0830e95772aec7868b211e952aee59f903903163ff20d4cabb031e06a46874abb9ab6064468348eb91d637fa44dcdaf034e3d7a42dc89b10b62aec6e881ad1dd92aee0cd81971b412ab65568abb1e252ab6556819f03463972524c39f0cea29223ddc02d0f752d1e7388d9903263a6a598c1971661219600f821f10c92d168a392b723a52c8e5a28b23037e07147be4b459fa23e340e8905c9633037c9484b1382ce05a461f496d846a1632051d33112da028a54ccc47070a2fc2526cb13031a062c6d44447888e3bec58c8fcc888f111c58c818d1b61111e54c8f128887111c2218df686130c245264b4191b60f242444adb95b6410259fc1af1642065c7e34b39843e096a185c67d05821972019c03322450c261858f3106123c7a59bccc119892cce1868dd290b7216c44d8191034e367a598c1ad035e376a597c193032e06547204b2b852a0b2a204c4090e760b2a1a6c30d069920b64168f791d2e0764802482d965620b47414b2b83a607347d64ad994ba2b6481c457f8eb215fa594c05f00b6151251bd3650a89242e05082c7280d232e8408a371ec5061e0c391709137232c485482d839e3b423e8c82d0fa2226c85d4b259ec639740c990129647406c0dc8fbc9643068c0d481911de92c7e7c681d91d552c0e8208f89039e3f3256dce47033e3d42001c1410005297652e8b031c8206347fe41b1833a06c46e84a5d831e06a456d491794ba245c0d381a31b4d2c5601e8fb6961b2c3458f8f0280672c54019818d1b4d2c7e0cf8de89633062c0cf8de094f729ec73849179c52067c79d44298852245c15c495da70619044ae4769854600a22bfc7690afe2a2244dc2dd2119222e2ae858c8efb226c44547598eb21df42c2857d18b515a614a856890cf0a54433430f832a3f42185ca4d061e0c2c83240038642000a4e2c03d1389232e42d8eff031a36d2420c16106c520de41b8841119654647764b1580663bc2589cdd9033e3bca586c18b031a36e2582d243195e3354654818b19552c0e0d381911bb52b6e0d28de495b337fc0cc8fd095a337340cf8ee8958b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15c3c08db903ea006c6e88dd30a82489c8dd83bd0fc61c5c8c1857f29821a3c53d891710b2128416d892d0ff1374e3f1888a9ba3006c9af92209b770e041dd4db98b521e02692cc710afa31fa1f1c32922520f8a67dc70f077933966928ce5033e32fa41cd09727b913fe27f88391bea062c6d6407b8d821ad403d4abb9e1637c40c98fc4939f1c2cacb49c7ab2e4744a58499fa746269a4cac0571531026e318809a92fb33ec4a2916b17d5256e37a8f4e91df431c6dc8fb28f03006c9af801b0f0205841af88ef120e1a3a477c1fb133e07f23c0c01b07790f4e4c9819f16650d3e2ed86e922dd006e0af801b280a278434742298a2a4dc40508085046902b6362899480f71b0c4d38228803701ec38b815f041e0ed402b835906be2f2c16a868f2b2e47441a787f9120e0b9c00d8019140222ac4be895b125a126ca588d5f07260ebca118c451a7a271c8b940a380761e0203dc15f00f6273ca0280e501460f4c0f3817b280a46ec20c86d900ae03940af83b7072e4c748bc849b1886508c52184e9136a362c6c080ac87a74de41f880c7a3a24c9c7a740a382be273c072940508321b6405182091576079c02b807b036e0edc24d8cc12846290c2b7829b1b7616342bf90c51daa3ec472590fb217643a40a09425089223bc13a83d3018d36ee218848f00920fc4910839e8adf21543e5952c8147273ca0282d508321b6402b807b01ca057c9bc807507e227cc48791d11b163d3cacb856f0dea126c2c6857f29621a24051861f053643ec725889d089202543ab4db9864242826d1ced7218e42f47d990a10007032c00142dd85b60b748474da19c5606b486049cf80f6057c107868f13c2107431889ce9b371ae47a74d8b8d5e1adc38d4b85938e42ba4e2cff31e8a064c71d44c18e4e5032135c3a9175501ee03d83b6836b38b479f81931fd501ee0f481ef03da057c0db8d8b280a039420c80571b3613042d48da100f636047a7849b015b15fc5c283f080f711ec20c86d91576015c35c86f50e16126c13589c50afe47440da91e70536392c87e900921763ec476a90c521d603441ff807b015a050496b4da19b16501423b8da11e9e126c9ee87d49b431acc35a824b1b3f0b04a5844c19b16501423b8d9f0982015c0f493571885367e072815f27c611849ad8015014e0b544f994b09b3703940f782e90f9621524d1c9df125a45144d1490b9b36242c0534d9b88d60c2a1e5cc3319060f2a6c8d1e7073d363660094dc9b1707bc1078d3b02be4db434784890c62259a6c0d28f0f963d3a6bfc5fd1afb4adc1734d7b8e161a3a6bcc7270c9e10aca684d3b9796132a66eccdd1a76411a6bbcd451f9207747b6404b8436012a086c275019604326bac6d922560bf44cac99523cd024615180909337266c2b64d73805a00ac6d540c98d5a1b0c36080c89a7b0a0411b480d9b5620347034b039a7a2c0a595cb2b1daa3ec40e6900896572cac74d81cf1d0d1e7e3cf8fcf2086073c7c54d6f9ade35cc7d781cd1da535ce0e781d31d09344e6898d6d039e3a22228c45105264eaa6b8c74b0e922da24e3ce4520e6271c71d462b8c5618a403a4d6f9d32401c0ec8f7a9a27074c6b6407d80fa074c07843f587ea344ca47468b8c9e1a2a1fac48b291e18841fa4cdd9a7633726b6ced7201607347d94d6b89c610549624b87a0363ef40e78b86852b508c14a4d5f893650849d84d55882e1f2a6a8c0d101963652668ccd11d511b9e6a881bd0dcd354680581c71d3934ee69d89fd1efe072c7bb4d4b8e261c343634d4583a2075c7c34d3d9a7a06f40dc8fac9a7b40140e18f789a7706f40dc8fb293cb06ec0dc8e7c90cf1c9c2188867296124de18f89368f3f1e7c4f24ceb938639ca674cafb0afa2bba1cacce9072a33aa69ac2972a8134b61d88c1a938338044e08d9a9a533b5c7d981c1208d290e1e48a429a3b4f340fc4cf799ee042268dc081113d344e209848c9a1b193c65e83c927624e9a5ecc4a904a10e566748393072a2c5a58fc2630fa12b165ec8b1f2a3d2a665628a991a172b141c68393178d33fe59383a5166933f63a38baa99f7197ca8d4cf7981a2cdc2be8c39042a304267acdf303363f1a679cc25042a301a36ac6d515ba0ec45fe4ceb94b20e4451a4ce996be2a5c1c78bf099c31be4a354cdfa3060ee2125c0e3292e4adc1254cdd9fa6073c7c746bf8d661afc19e4cdb8e921d2c6424ccb893e12848ca499f82a60d644cf4bbb893e2eea1f1c3a919950a5633882d1059a0f8c14a823a9487236c2474a1d94ea29841c18a3c88c7118c04f43a18742290c1d983af1439335625888509983038c9b845cb8df221e22e3c5cb1982170c2e3904099a738d46e583211c2d33460e181c71d091a5e33386968b97330487785cb2085333624f84a10ff20efa663c3ab07623012587c35706aa01d252ac395161d0e2e1c5839114a9331601393b0998343d487885d1208922f637586ed181516fe45e85be8b9b17349014cbd8db24a922b4c727086216a42b494b099571d1c0844ca785d20a922dfcca7195616ec2df9106994f415c82e85b720a522f665388bc996f0a540144caba216174488645cd8b9217342e290509947126ca0048bd994622f482c4ca98e4e4812653c5af0b6a16c48284ca38b8e172c88440c78eda031a649d2350eaa04b259bcb37188d) (ReplayFast.packedGroup 6 0xe7c146836f0eba48ac084887525c215c466a83bb041a45e21efc021152e29643688a8314f2342c4f38a8914de0be4332875d02120084455801b25e6299c1d2836b245621d439785710ad101863388297228e0e5c1ef82cc804301848e087e300410fbe14e926b13b509461d7822b20c1008603080210cea07d400d83d90a3615fc2c68449237a0fbc084874719fa31fc5f88c8d16be319c341828b095219a421082510b2252d441184911936536452785db193d0fbe27c80bd09ee0fbc2778b9b173e2eac5c98b7313cd13be34184ef17e232348dc8c6689df1a0c4be8869103a21dc3a283af180e30448cb8c0a8893163c625844887df2d7c5a98b4d16860fbc4f34111a3060ef2010c7e3003601841ec839502e6059428d857f0b1a53042248021237655f40f383bd250a24ca010c4f90ade1a0c27781110b1602f408487470042155c63f456f973e2dc45d5856f1725044634183af1c96155c088458b980e2ef46088c1b0adf1b4452b45579c9624ac04a8c5a88931d0c22495010ead0f66a378925072e4c1c1dd83b70d7208349d793d324d20d8a1bcc39907b20de228dc06109f705ec41244f98dc622f405e810889ef189c2ff8d3d0e4113be5af8b1716862c1c3a391c3021221a405e8877164e0ebc3a2444b855a42121efd43d07750d0617e89b91aea1be4425425382f64de44e4406184a601841a08c2f186230e425486dd0cda52f498a858b166a30941e6d1510b21095e36e94bc84a7094c084825700c10c5617c8314868356840304257842a1b8c36e9315297a5684aa985710b16095c6088c0b177a05ac25483411e39095ea5e8571262a554c33686e3079a05ac12b868d04b212441ef8bdb0de22f4c3cd8b1687bf0be436683df18aa2d3463d84210cd20a342ed867f27a90f7e25486451e39095eaa983df0de2095a1efc2f907be1a0c1d48b6f25321d5c2248111089e54d465a43df960e2e6c14688ac879b4c54aa9866d13be316c5f083cd173e5674346841b01821824587856f041a0ef21e6d31516a60a34a5e85710cda0ea47e0954f0fd20d3e643876108950966346911304b211f4174434185f21b343224257a28a2dc2129c05700c32a6403040bd86b21c84407880080c3006c0309569188e042436c8cc925e60d1c36c8cc9093a19fc9798bfd18621bac5c4829b017a30bc3a2887f10f648a48e782df2b52256205ed2f317fa1b64664849d048a16a428a8c25178e19fc37587cd238621c443788692452492443b91e1065613ec343406187be018405e8109166e094c64f85db18fe1b8c5f882f90d9a095c5068c8d02d612a4353834f0eaa1f9ca74855684af28042d4864e84a754341a0911304b254e41298c9b0c2a0ba45f88b5f123a02d41068966817b018408483df04d602f2091c7030e0a430a05ecb371756280463f86e300362fc438f82f916de1b343f487e70b1e213428d92290cf210c44cf80bd193e1b9427b84ef10a6181486f8c9b0c2a0e7c162947e817b10c431284b129f219e412986fd04ae188c58780750246058c05e84db07990f8e0f483bc87bf0184655436d8b521452030c01b0db201841b6801b0db23324979834686db2eac1d48cc9193e1ba433f8a0118fe2fc43088b6f0df2163c28d87190e3a10c4317862506b5018600d86d919924bcc03083478182187c5ea40c98d6a0322189c62f03671f5439e406180364bcc36c8cc9053601842ff862707be089c390834503660c4c1a387c706da0f8a0d9cbbd16e206cc5f6406180364bcc27c8c0b17362f6c63c865f00c215c4a7c8d2489f30fbc00d92f3117a1b646648781174a2fac60a8c97051e2dbc2ed8245140e13e4a3b478187de006c97986d91992197c3c0878f10d21cbc3f1857e8f1f21dc8ab878f112e1a1c5d3478f91fe3f045de47818cbe0fbc979836d106221a43978571197a33541e785eb0c2a1c848c19285242250c40128d0c86db455c412816506da4b445bd471f95322f8a307c6fd0c46522c207860e8c9f0304aa6915522a62eea308cc9f18362eac5f1828f048a1e3c3f492290c3911b625884e687df1b443678bea84af1844aad825707de26ea22cc6f50dae1c7a22bca4d1575092e053809f0496116422b866f010a11b2260c89b209d09ae3a3826a887f303c45b40218e8e1d0467e8c7f18ce2d7c6468669012a0a2c2548421197246c200dc02100360f265e58a3683eb451c1ca402180ae008454b8a83003607d45448dbb079107d63c081f487931f8ca118a79087e2a420fac6d90a8207d490884b1243650c4260864f09d2360c1e444c18a8650c44e784c09203150c3d5402180ae1f8c3c086d90a86282c4ca81f50036008442d8729022632ec67d919c80432324a4b80a7014a18243478021134624023c0c7e30f0216a42c64a0b932a07d48a347aba4fa19c441c87ab2441265602b87e31329268e3108c32932b36e42bf801b03ea45744ca89a315b2525c50549a3932a0e7a3bdc77b1a4126563c08db90b1e006c2a1899524fa17f49108ced07e222f44d14bd9a7be34525bbc28d08792dbe1d48b771f8125666188c2517b230e21f1cb89173e2dbc94c8b9a83eb1e040b293ff1ba22a0c0fa8a6f02f646f45258a8900ae338453387e3075e15fc4ac41f58f02374454186eb03ea05942c7801b077a33b438b8a6710aa0bec1f18a4a9ba3)) (q (ReplayFast.packedGroup 6 0x65c78747e5880e0fec88247cf8a1a1f92017c02d005e3c123e3c12f03f90f36a57812f0dfe0f323d6c1fd03f604aca73479d88ca12022b4c5691b66063477e4569833e062c6f145378a6e36940c68eee8a6f067c0c58dd4879b56bc3ce43418ad20d041e644a7894e42c213bc0810f3909b613682772115124e2038493102e14da3d0c27729f51e763c1898f02560622044c5e101111e6e01e803b1cf91e3e8198ff303163d123c0cffb1c7e064c7a44761807e00ec75a475782122ef410a8bc68e7b361468a471f80ba016c1b146f1873e29243b446e59ff23d1c0c98e3c8daf20341568f208433086443246cd850608da292cd190a4918b629e84af0dee25940bb89a88c4b4f3426885208c3f39b40c58e928a6f101c29b461b91b627b22fec4b109c916a67ff8f4d0326390a27cc4dd09f116460c98f4a8a37116c27344f982ae49ba270cf331c3e064c7f0436f82ae50321b6c5830b023022191c22b1c210a260c98f6483670ef41db820d0a3500860d983230042006c144836d0e9631448d58be723822f5c5e6835b87120a3404a866914090a263a58b1a804306cc191836d00360084144838f09f21d2c63a91c1186a0be4146816b06de1fa43f5880309c246ac62b42898e962d3a010c1b306460db400d84f905121d2c2cb866d238200848d5835a8043165c375838f05f20a3401085910aee22b22c8c66d13d22e84ace868d0c2a1824a96849f04fe0c441de891d161e324430d834686b730ac1ad8c3c851313e41b6801b111e1d2c3758b570aee470459d82f9070a45144568b090512030417344f998a20db600d849106da336a248c7490e962fda1b6c7e306da006c6b8838f0afe13e41cf849103e913e61b6801b1ae246f43a4874b0b2e2ecc64a8c6f06b61a0c210866b296a32921b6c01b1ae20e3c2d4836d04a61a6c1cf87490e96165c4fd8c6e892303042c68d5b1ab242cc9c9952d2a0e4e24a7f43cd871a29521adc4a907990c8e0d9913f0fc617f400d806103eb1d243a58c8518a61bac2cb81f483671f8c0d941f3a15641bc1868f3c8367006c0f9805709f206cc2bf835b0b220e7c19184908b2346f4248c4910e922e72248c4910adf1d2462c44918d06164c210874916a20a2c334809523b212443488bdf296a320227cc0570ce206cc2fe92210a96508c86e86310ade18b441f835b0b261d245ef8c37173a0e148a2435b8e9231da0f9c05703e509661ad890f130a01d20f9c01b036616342bf825903e60e7c19184f90e922fa42b4859089f30c8c2bf858d0b2e1bac1a087490b2213e2191c0c1077621549c986092a5a083419145918e92165c375861f0b22390499d83ba8c3f30b48a28b968b2348d404a875516162cf41d4812c89f30d04312861f018239049c986091afd07ce27c91bd0afe16342cb87490d9a165c2c88b970dae0ebc0f98c088daf2e5c34189cb0952165c375812d1256392c87d881302ca063433a90450faa07bc36c81f30ffe2c7a2c8c4a90b2e48d44118755100604b43a086d7161624f433480950b224c8424885d5079e23ac3ea868e8daf0ebc36b8669012a0a2c65c94d88daf07cc59646cd89f215fc2c68ba30c3e392c1d781f31825187e62f809516b113e6a60933b09f1096600d81b30ce248842a594230c6215bc316861f0e9209645e7461fa8464884318856f0ce243742fe85970dd61b341c28393187e12a430f46cd8bfa19c42a590dd244218c4a11856f0c5a15fc2cb86eb0e921894254861f175e4a62316c3590d99187e4d98b8f093a31343ea86d319da187c60246259746008461f456f872e24949c1823a8367015c412817b036618943a48569868215a45e74341871e0e141c98b3c83e70bf48da8ce106b20d042b780a5279a07cc499462580ae16a4129839f0b5210c44128625093e32743ce81e72069189621885a9274218943fc83b687bb1b5c31683dc8d9b203c18883bc836716a421893a10ce248842a585a9086218940d946b79b423cf2353c0a52a8e029a351c6a30d4e069c0c88dd68d4f3f9c0c68e288d473f0c816819b1bdd1a867f786a1034e06446ec46a18d423f12003d0a9134a001a350c19b1be11a6e464895f18951a562ed868129b119162c289448c3f1a0c1d782f725be55ba308c6d9199113e605280a7119200748da80691225113e210844f071213e2302c6690b1705ac210857b22ce13e634a84f88adf07949b34569870a0e2458e45578d6e139a2aac2fb25a21f3c19541298dfa53c40944339873e19c4149949b24f6507419c82ca8a372d941cf44f98d421a6c35186450aa913de5e0821517ed11265c1821517650f7e165839e87b3228403a425997d22f0492783a511c907d65fb8bb300430e145b7401b803647040108a6f14b20be400d866d15061bac02b81090d9a303436e95a1260a46ac98a889d15120e0453c8a3509522dbc3348421051a292c3d082591525006e0108a97150622ac00d8a590da20f6422481f5228e28d41ef86751512279c53c89db14961d1c08480bd09ee229c5338a910f5a2a4c49d882889df1b644aa91e688930f640108a9714b21b445418d0b104a2a244f387e314f10f7e41283d98fc605940108a9714b21b4400d8a7907be05ec44e8a8914ae0f641ca43df80422a5c53c816514b21b4454188ab003629bc68582f913ce2a244d383df146a) (ReplayFast.packedGroup 6 0x12bc35792d50a3d079e25786af08cd06ce6ef8ef9033e3f2a0bcc56914ed05d6130826300de2202058cb0d1549001e058800703ca0ef20b1cda30b723ebc76990c3213a000c85c400f8092083c10689670622103c3474007800e06dc01083e300ae0ef410780b12ac2079c89f83b7073256848d5820d072a19b425d86dd0e6a13347ec959d0c2a09fc1bd82e9001e1bec02b84331b45003e27e829b087d001e0b1800708220084281804907c602c41de83b7081a50f4007872704a605d40bc8bc9073e06cc9e786710a061434267855f060e041c17f8959138d003e05883bd07c6058c0038021076e1044500840d287a079c9bf858d0eb2003c1cf9175237601843e8873b04ca112c27e83391371112e6b883398e86398c22586b684cb11cc4748d71162d01864dd8bab0e8e13f2007c3bd076e2804024831103ce0834338839724f61e0c63489df06f6244a003c02107c62d9c058816326fe0ef41db8bcb041a083c0f38a0127f61bfc3de943d04ca05ec03091bb0b1a1d6449583cf06721f4400789bb09fa22dc496862b000d0ce639d861b0f96009ca2c83e084cb00849fd86ff036e0e7c19c82650f822efc27e47c18e96252c6d185b3100216342b0848e8f7b0f8c1de80b1081b079c4af416387c602c4010876d02c60ef410781e7072b147c02486af095e139c1e3840d0fc6276c1ca8a428edb55841de43e387c602c225dc8eb0a761a7a1cac62b1abd0de629f852084cb19c43468409132a52246608ca10f05092e29e9254823f0e546b8838f092102ee22385cf0baa29da058c021077a083410780bb016207bc0f5824b0dba56741328021077a02ec89f80b10086083c106811f06f207bc0f5824b225a567431586151192015c1bd952d07f212ea37dc74b129512ee63589a308671d2c2c98c5d192230f45ab806517cd092e33686dd0e6a134428f847d0d1902c605d825700420ef405d83b7041e083439880b104965674132c7cb1aaa2432125d2590e4a4e0427c80230df65672058c021077a02ec08f820f095e44fc99d837900ae083427681b705d20dec12584bb083616ac9bc81ff0c560c4409593cd14860994219938f01620fe64a5874b053502c6a6e8c011aa20bc43e087bd0fe21db40588ecf07f23b3225dd14d0175092eace80ba823f46ac05dc3bd041a00844e783b7049607bc0f5811f117a1f8ca0e84bb073e45d433a81030c364c8c05d85278d621ae4362896f0a4d186ea998262897722f4338914712ba12ec4ca91b70c361ac48ea91dc89771a24526868c823f00841de820f0496010c50281eb03de0edc4e7912d041a13b40db87e30eb2507441d839f141a044c4498675020e044c07a91e723a21b3408f8109137212ec45bc74717e911ce83d90bb055a392a08fc271020e35c43a5847309762cfc08f8b811f360b5c7ca483b820e06dc8a3949b10761d2c5df483b820e252c239cfb1218a20ec84f424b876e273c01083bd041e44b41068a0b008e496450288bd08e622dc524824b03fe451c161812f01e2244a239c021077a083450588bd139e44b40db84730eb201e245ec3b7022628dc07a86510ce23642239ca0b008e0edc4e78021077a083c106866f117a467c239839f22ea19d41f7899488e719bc16584731aaa474251bc113146e1a243468893149b106c0d9407980f2203a524c5ab0041092e1cf92b70e52092a489c9130e9612444a588e8946f044c01180f5236e26564ca825a94170edc4e78021077a083c89682e90b56257c9bc81ff0eb2281409793cd0fa2282c506cc210e86206a505c69b228e0b0c48987490891281e328868c801f0ba43e88b8b1ae212443a58bb3001e2eb2502c53d06261c82500c6f70a7a51d4291872100921f524fdc74f068235c4a7f90b293bf0a0c34492210cd608f24edd48d0d19273e010912d22b92726ac1810893771d2c3a48bb293731d1c5af49a79e6a42941869068934b422441d8f988eaf1d5c1868eb11f22000c83047579dce39bc0018f2a8c0b015c08487572b4246ac679834b18222ff45bd8605164d10263388408934710fc084499f8b8216e453b440992ba10244cac8a104c5263e0c68e5e8c4b12bc312497d92fa06640d58ef292fb36a40ca8dd892cb1b64233495d843e543a4acc60d2575225e44b81ad13263cc249dcf41035a38ba495c4af09d114262848a8a923b38ec0d68f4492271d5c14d88e8846709d4119434d99c6354c67c8d67069a34da487c6af0fb9068e0d381a31b0d23ae29f816287a70f4c74f489184fa2242224c449171d0dc6071837091cb4f342a740f197a233da03ccc2108d22d1c13a807d01e201e46f248bd8c56481a45bd27b1af91dd62228774915b3b8c79483251e81225e5998e1c8df71bec37f8d1e90f31bfc43c488f84de09d4134905e90cb05340a38f489047051c411485382b23c8a426c5ab2b56143c60c41f7825e07da425c7292a4120fe0cf8ee690630b6c92d48298dee169c25b8521279a3352411c1411dc9047e0a0811e903b194c6bc48179eb206b472745378a6e3c1a25dd5051c6d040e25d83050205204e9bc895d23a60fb4a1b461ba36e1b1437f812f0c36149a357c6a90d5e14822c8ce410b223ff2407d4cf101e066c0cb8da8901f37640d68ef2900342ec76a90c51f62000c84f411f863e047a0d8cad914ba06c467a47ff9f92))) (q (q (ReplayFast.packedGroup 6 0x95c665914d0b1a06c20b9c0072aee06c426e91ef00f305cc2c6406780ce01e41db829b8d920e7a12bc0e50d1e4db406e806b00da16b430484890cd618ca033c06100f20a6c00383bd0216019c3928929259216b4336914d0d1211fc23b847b277e179c47e84af00ce19b43f19305070213b4003818502ee148c37f8bd504c2095c4798d6f18020c1c1ca8935039e076474843078c0a1c1c4a58b9516121e5c5c64257800e061412b83950df61b5212bc66d260a0e0400386050e96252c4d287571591019e0038185073e0d040c487810e0e1f8c033858d0b2101e693e800700c2095c3f187590b1a061414d807910b50afe35485568537001c3ec83bc80f324a4a00847f165601e213bc2d12b020b3212bc39d07c608be96483be844b05ac578408581c255da030c08500c202c63f1933a80c302140588007010a038449495770c6e47ec964818500c20b0c3f192210b1a1d64a0e8833165609c41a68c4480c3001c0428637030a1f8c91086710d1a16343ac874f276e018415f4085877602141cf81fda29a1f8ca4b40858776001c0c2839d058e0b0404287e3107207ec2c68759003e0074536877b139902161dd80070b5a12bc9e682c7244207ec346801d010a11ec089806f0a7e485429186b31b3d07ee93e87e30141079e0998137004603ec7dc41b588a24e220c4c97d036905de1f9895282e7524426d847080c3338c68781951ab5008667485770b062bca003c021149202cc0038061041e0d7c078c54f0f462224209854c8167001c03083b503121ce40308007041e00840ae8a4902e602ca007cbcb001e147a059c00700c205741b1828503120ed40108a49016619049c1928523a2474c1bb81e502ee149a059c021031244bc3f180b3000e01840ae836328e60d041408189076a03c483b90b31c8243844fd82ad19fd06260c4800700c20ed4321418980c2083c003815d149200840b981891492094c8ae4189800e01840ae8363050209f414280b328e601cc1da802114920d04acb92090b1a1a248e2866b11c21d4c52183f9170902ce03080e1000e05745248021016605ce09786ff06aa02d625793fb13c61482059c00700c205741b180e1275e1f8c05340b1a3561b7498a933a80c302c412b8060816302c40108007149201840b080b307760e6439880b506aa1f1c483812f2b5e07e4a578725095e4ab429d869f0f620624a768524816b018405883bb0e661e4400340b380ae0eec1ce88c908661f1c58a406180c2008429e80b080c3008400380b1016604bc9e685f3016a05cc0f8885b006620dc29b84ff05ae08bc8968061073e0fbc2c64173816a02c40038021016617cc9e6827705d205cc48b885900c20b6c16b83d282e702cc1dd80b50162008409785050256144402284cf045e2d6c1cf40b58162001c01080b3025e564c0958a49045202d40b9884d283905ce05980210256001c0979593149208a40fd80b5a9ce1774a3040b38042001c0588161016602d48ba83550776241c25540b5800e02c40b0802102e607f45e58cbb01662924ac993fd06c625ac34795970502350c05a81e723061d4c48b8859073e089423e80612b560b5c3ac8c26844b238490041fd81661f8ca0e41738166010c05880070042079c043875303fa05cc8ba829b073d05ce0588021000e133c29d81611492564c1b1896b050208bc1cf872904a605cc4f5837306ea163411287cf08510a6e0b08355120e5002117c007016205849fe8363050202d20fec021016202cc0f380070086522406d844b000e02c40fbd3fd0d1d079e52481f882e305c40a2814b1ed105c682d81491e35039e23e851e816b4744aa240b1816202d40f8800723060084524890f1492008405880b503e2147c3578043000e460c3a980e70e52094c4f58375073216343ce872281cf008452480b1016a07c428f80e708fa4532073c021149202c405a875303e2147c1cf847d280102d600380b12306008405a8909016a001c05891830042104400383bb004229240b880b1230602d42a7812b06be015c37b81f7073e2604073858d0e4e12dc42e87a30db24fb440885f1060d039e00383bb016a05c402b839f0162008452491830a9e04ac324804506c219f4073845b27d904967ab819f208d039e23780e70efe1e8a05aca49000e02c48c18171016a24cc3a18858816b001c0108a4903ee02cc0928363050a0eec05a86890cda19c42c68253073d02d60038021149207dc059812506c60a14347845f0d1102ce52481fc816305c413b80430042292400380b10dee23941b0835917f6267c257854f0f464fb444484ff02561dfc05980b513520a6a058c1711492001c01081e717f605e44cf810903f21c0c09781251e4602c20f3ca491a3905c60b8941d004211cc206817100fe11cc44f8171283a00842398a4903ce001c010812f024a08bc1b14171804211cc524800703ee05c413b946129821034ac94277949207ea0b8c5dd079a0084524817110521eb20b8c3cd1492008437b81fb0a9e0114095817104ee19243938d9f07750f360108a49097607de8ba81f72a6e0f3225dc021000e2924ac985dd04521eb2239ca49000e4f348c181f8889714ec587443f937633f4084443391922daa208c1730c5a4fb2206c4af12c90f8e8b2867a872b3d0471781931fd90ce6257840f082a1474354890c84ff) (ReplayFast.packedGroup 6 0x1cab0802506ea1ca40508257140616b4494810b28fa130a050c025237601fc1da8399072e15942b1800723f65584012837306ea460442580a109d6138c27292c5004e05bc0904081810216042c18ae682df19ac8c088db0142558400392c9047e15948fd80250e522d0400392c923f626b42f3833d11ea096c21f87d1112e0ecc40b8705021248b46b88cdb06da269c08b8b788143001c964866b047e55840b780a1024350d43a5834c8143048421f83b30346172405081088347391c0d68f5082430994088c3b3087d035622f845310950286341866b0e8e319c5af8bf1193610eca5a407f822201fa040cae30b0a2bea03fc081004a0dd41cc872928fa222c3ac807f155a21640038a0326da035c1de868f0d1a0a14335824909c64ffc1e4884117ca2b44276850706321804209848901aa0fa4abe87f70ffa03a44038789024212540e1844280ff0e64394837528fa222c03f885880c3018442c81c703b22d845624081804a0dd48c0855d004a12c40408aad01ae0ef434780a10bfa138c2e684110dbe105c46d83c12812104c300811f87f60f9c4058496814316941e440818aba21641cc807f88fe46ec48b843f05b6018653d81a316a900ce019811f14123e1200fc01f002a007414c89cc809705ac56f4025804a012c003808500fe460c0309211250a007405080e32802089203fc02500960184040807f2b2606d490880a6836b0eec01282c7073a012c03f871f01020184a00879108c505c6038807306c501fe03f8081036a0182041c61f1d4501fe030804b004a0204162940106ae0d5407193e3003e0054041807f281e1d4417383f70832103c20a860f299628c415383bb05860e749a4843f02e209ac13680630ba60f4a136cbff13260b5c16d818b1d3d09ae352826b2172174c814426b97fe264c16c818b1d4905c6084826b02e21c0c85c904304da3d4c0a293c282e342fc824817118064f0a162c30f0582102215ccf7503823a4a040c3bb004a0204030855d0aca012c0fd9461263a0e7c0368a070d1e4a5c162411f838606f47ba4033a0663ea40dc8ff2804b047c02580610e4e001c01992c923f655dc0ae83b506c6039406e936d140e1a3c95988f12a820c0415c943109f21bfc0124301a2ca0b1625c940885730d044e284e108960b6c21f4033823e018401981b5910e489a019c04b00c219c40199285002e0ae41aa81b51302281c65442b990a61a220dac355199500ce338811f00960184393885b160a00cc41b855b0ab252cc1ce843f09fe0b5c1fc8537008e17cc196833312ba0c0436394cb23aa0b14910920d09b20ae208fc04b00c2001c8c185650aba235c0da83b5000e55dc06e80e526fa1ce450388f12a8234f408f83cd04d610cc4fd426b821209acab443cd923a43820dac0610aba012c1dd87270aca10348c18859000e06d41fc835506ae2604338927d24425004a4080170ea10e56381870721910b264c7905684771a3c2d1868c83eb0e540fa40b189624b12025c007077a0f340308429009602c41db41fd9d923ea40e68ff2816307f40708727140e4db4959890b081202c20fec0e10422016c964872703fa11bc3b393e30ce2007c00e8083139a0b242ef823a88df1c9c90d849b188907f6070821100b6042c231839d03f9118e393839f0ce20b0420493e3003e00743df89cc8813486c654404b80c256840254395872a11444a14277839a36520fad0071c92064c7a9404b8852001c1de83cd03ea0624025834104ee1b9420480dd02161e04228c707094510261a084e10dca03640c482751ae6112c204803b10ca1e042038831138910261a0844b0812164427086e501b2062413a8d73000e47ec265850b099a208c3cd89c5106201f42008ff4889739b46c981931d2510265988dab03363bd213bc04b03ea10a400383bd079a01843d2815f04ee156c00383410f4a057c3c092c9068213840c487270e0e04246b884910dae08fc47e85df0cd6197213bd1fb28ce12c490892c48097500400383bd03ea19c45548429079a01843d2805b02be25dc2ac82d12a8219c491082770096139a0fac429000e0ef496483cd00c21c9c1cf89810896156c16287270ab606d400392c9130219c48fd82cb140e26b43d280e502be022c09d87270ab606d42d2843f03ea0c6420483f91b1907d60fa81092ad20ea41ca94dd0e0e35448038faf22763b4a225c44b057a32a2225c6710f5e0b2c503897700b61e92214c3bd0852001c1e680e10216518c68d9400886735c42e484a688530edc214840d00c110a6a0083bd02de001c03085630aba0f34a6f84711ad5104e260889b1e2206b46fc4411a58a105c271440dab420e7a1f7c463292d06d6338949b036a3d721e9cfe51e710f363b680610e4e001c1de81570fb21e9406e85a5086250c4012c1570226009434792b3091213e43059440869b1d24580430780d601bc9e04225a4221a9a079c0f31571019e1128ade80c30c1c0038067069a0614030883709fe2c1442d85ad0fc61634392839d0cda453436e84af0c121a2423f849f08ee146414285e7079a0d5c17f8c69281e329a1e6c285000e210436a817725ce1bea1a6c2572aed0c1e0338061000e06140b98307053749f414d4307a50a005c0ac8307073e19b48a687510d110c1e9109401083618620b9d285002e001c0b9806b094a)) (q (ReplayFast.packedGroup 6 0x221203dc031001a01e4012804e80ef00c403b8079801a09940248047008a1ad436085df0bc2322c594822d13b227444ea89d70c2e353c301404f809e00341328049008a177c2f088a3117222c445a86170edd00c694a8079006200fc2c4931300fe003435a86c30bbe17940ad823900f6498c3ec8c6d076a496431280b305e20cec44e8a2b1a9a0ab465f407ba626192c0e34079a52a00c401f809700fe1ab40ad87d900f601e2018c64b0d5a00c439b9295006219543258097059a17942ef8239001a095c0d140318c961a2401f80310d6a4c4c00686c30c2a4acc12b9215275a4b241cc8007258e0cec1fc80c880634a5401f8097001a4acc90a8283259231b40184097812e4aca0d1ccd9092204243a38bf0812f038c04b415b801a4ad2064c5df01921d2c5488a3514b2553c53740c9801a177c54d8a3b17f2297a04bc07f08c208a42c6407fa52a01dc98985df001a185435a86550d86192c012868d04ae48549d6806f007e068c3d2833b05c6479c2d5801b14561d2c5398a9b14be252c95f407780ee003412b83b680ef4a5403b803f001a1954361864b276e068c8f3868d242a0e7c32a864b0596118418340778f7e00fc00686b50d824acc1128d3a807f003412440318caa192c1ef400d801a01dc45580570e922302006c00d00620eda006c00d2566039401f84190ff100fe006815d256603943a8926c806300c4959800d02be03944f940318d6a1ab438e83b5001b0ef400687172529003694f87bf02b245e43df81592566258400693cb0d5a01dc064803f0062192c39b82cf0caa1b0c1be877d199900fe06493cb0caa192c16580570caa1b0c6c84031800200c46ab8d0500fe32cc6978d471a7e100c156803f012d052e3a48a86819349b40ac86bb0666032203fcd150296355a03bc28900ee057c95980070f4901de03b8289065a01dc144815b09a2192cab287e30f5654d203bd2b300ee01fc43182c480ef1ea402b834d06ee339458282890a7a4acc03b8007056101de144853d0ca61ab4180807b008601da180c5e10bc60a2429e8c330832194c24780431632037c18086b50c961ab41cf87f91eba4edc38d437780ae0d3458282890aba310a1a6c28925661d9c9898900865b134465d4289865a1ad4356871d0f7e460c35a86ad0e3a4f2c32a86c30c960d34144805723ce0f7a1a6c6bb01921efc0ac86b50d5a1c64959833388c2038c9ee8750865b0cb407292b2865b1ad4356871d000e55da180c6530bca178c0bf89aa85e334e43a18d30858b2f649ef8d01032a335a144cd850e7a32bc0cc8d0084e303e455c41a981c61184622419d8352348c681819d1a2d09b65e5854484d727243a4874b142d068e32581e923f64b240d1426580be01744194257a566339c94a42498c961a241de8ce70d19089607289290b5611ec9874221a7262f520fac47f0d19071e3b3868c83871d243a58c22837b063470c41b38fbe1f0c17840a788fe2522020ce5f0512405a012c0a70366010401291eb037a2d12053c7e3008206cc0128397014a0a8c8e480a6837b0384acd40a7a67627e405341b58d722c820d9c025008206cca318007036a22641829306836b009402081b328c60e5c00380cd02be55848fe92bc8367010401281b30bba2c541de41b3a8de02fe3f194c0808302fc3618041004a19548f3416f82de0c7c18e8dbf1ede06347c0416f82de0c8470a9025031a3f720bcc609018505de503837c82e7101c88a40bf800e02fc01280a1017e010441b817702f20104896817282f302fc1df4177817e010441b8025000e16b41dc9579250905be7c38dc7031a3dda08fc5011fd9044632e84770d1902fe0208025000e02fc088815702261e9418280d68223009402080bf000e47ec96483b50222047c4949339225a095a08fc0bf000e00941cc8121008247ec96483b5022219d41cb8237023e46ec14e80b905c611fc8f3810b044207d4362817702de1d2c3a483b1184505be003812102de250449a81cf114a37641568fd682df22dc084411f800e048496491fb0082009433a8729087e096c08f951308fe1214328823b23ce1ae4309411f980223ca088c675267a47240b789ad140d02fe0038025073204841de8041017e4f349428949060a11fc06bca0723cd02fe1de8041000e00941cc8397036a457489683c9024215642ad84ff02f2044405f91bb267a0a7490088e124d611fc242930323ce09f411086f101ae111c30083c10b9e047c0d981cf037a49ca0dac041004a1ca4003885b279a04844a483bd250a0c148f38651053a1824045407fa7b632bc68a81ab19ad010602086c30caa00941bb83990e5201fc4458001079e524203fc07f2ac21ea20d1c8330d1101fe65d80c88083009402087e32382222a020c00700fe0104050802482df041c9c3825c81434b241db815d06c61e9450391ec80ff010466f8aa6808300941ba83990e520104a3e888a808301fc1da8007259247ecab0802506ea0e641cb8729014211fc06e8485115e249c241823b0d1e042c10889210cd6444c522813b0082001c04081a30b9204240b7874717ea24ea0d1c0070102068c0b784910b8a16045198f6121a2396c588907e82df04243a38d2c808301041388a1502de124446585cf21aa420c1868f6482df04240b787e51986034ca8a416fa20e1c1c86940a180fe) (q (ReplayFast.packedGroup 6 0x95452540b58b1e4ab405a80b716f9089e39280572382017c52c86dd095e0bfc0df86b914de4c5451a81091156089c2c792ad16fa04bc339825527f621e408384ab12b209ec8df84b8844f470453780570dba4c5451a872500be29641c181bf0d7212bc08486e303f62dbc0028a4b0b5604bc12783790a424fec3c989e283f71c948e086dd037e0bd498a8a3514de0a348d58a79036e5684544842103f620ac89987eb0eaa154c2b894bc83f70ec41d58a6707d229ba0dfc4af09760ccc37f805e834b1a4c9e681be80433f4c7ff81a1034a3c046f393cd004102062cf8a94809f2ffc479402186fe1a4a002c0050042013c33888d324fa152c508404f8ce20b540278aef1446015c57d8aeb0fc6007ca118ae303f62bd403b86cf15ba0e344f3404f87922b74511805715f60e34040867121ba134c027867111a649f412c404f957a0ea41478af70cfe2bac56a88ff048a1fa491592291106013c15d4081958e02043938925097635849e9918e8103015c57d8a23072619c456e90dd15ee134c3748abd0c0e2dbc915858f10ea470c28a8ae28043001489f8120800b0014090802123822b72002c51114462abc1c78057044e21c44378cef10061ed43e48ac70db2015c57d866714460e3c46888cd04564c3430a88490fc62b54571808105ee025489280110566191c1458349000a1132010caaf14460e241808afb00422bd411388d1056a2b1a113cafb144625143f18080804300842c7840f14462abc1c4828d06ca17fc11f822715aa1b54a4f87e924561ed444191250d0e2b8c8d68af68043103c557830115f6288c1c4822f15aa527c915887500422514288d42315e900860408515004108fe299840e845f103c1808365073e14441ac8533045e08fa288cac706ca0c041cf840f155e2bec51183890bfe2bd411590790a221cfc5bb440f82420c068d580570cda1c948d48aaf15c619a451180950212085456a838906ca06144158aef0af60c042c5867f157a103c57b91f9004a0ac46f345118fc62b8a284c58f02a60ac21c7c38f158d141e00d8a228a0b03e4960447788ee0df2281d2850502008c51f4055880e053402a44178db2105a280d42d126d120e20d87ca846319c400f410f81d608c4186810e86f3049c37f837884b31b6437c854b04b10d062418fa2859f0d0416744f99306104a11ac0250469105e2ae84170dee16b2277c02525590f6e8b583db10d1134e393847288ab115446944c7a71254b2261d1bb0d1a11e41ef44c198aa15bc62a80570e96315a25dc6f70db212bc19944b987521d2caa78a908957292c3a4874b14a6015c52844a78e96314a252c58d0fa1128e2d3801a892f10ec34744958d561af42724299853232da031cab100c50b3e1678a1c837f06fc78c8e6903aa3bb20dfc1bf1ce606ec78041bf839206fc733409d828603ac04e448389ea13cc86742e5940e0b9219dc27d05c50c1e1838a63075229020e3c6b1067501e666e81c700f112064ba95a3005111cea0083cd08f249ea238c5db0d021d6a025c16900950bce13a82f306a10cb61968ba91a4d03263d1918f050a0322237c16902d62b8206ad0190e0e3fc2000c00101a9007e000801e835300040d4437180020dc2231c0012a250446000811088c300043e7436f80020dba22fc0010a11114e000926e889f0004485444b80022232223c0011ae9110e0008866887700046a54433800232a2214c00129610c2e000830a882f00045b1441580022dd2209c001283d104600094d0881f0004a8340ff800203fa206c0010a3110260008c4e866b000419a43f9800231121fbc001267d0fa60008d6287cf0004abf43df800248021e9c0012aa10f3600094b2879300048c543bf800251f21dcc00127ed0e6e000940c872b0004240438b8002514a1c3c0010ed50cde000833686ff0004269437d8002179a1bbc0010f190d3600091388117000404543438002217219cc0010cb90cce00086c682a7000425787290db2463c2a7815316e90cb65db8d02860f0e9437040f1a83a03c2180c16b089d0bc614e84ee826703e494d924d0265097612e8a1f0b3a2882167c38b145a0e1c51442cd87560ecc5c642c5905e5322091c395024643e2078c0f112910aee4ee86870d062afa144c00123c9099667594d484bb167c2d08a8084af29cc1d28a688493257412e407999ba01e46bb89fd1eed08b653983a914a1089637186eb1509071e0e58d768347068c0e381d70396077c74541c783461b9c7e981d31d59068e0d181c713623f220e3c1bf03923a520d1c6e7208d04960928e4c82b71ac44aa40f1826e4f1c09c40c981e2463a059c9851b01025e0b28d1280ff266c1bf407b88320ce203cc1bf1a8901de1cb8d34809f1bcc30e403f94b60782018c6eb0e59003636c885e800300c4000805b0f52005c0894001a52a013c01f815b001a00c400083cf0ca61b0408584c728ba26342bf405f981a0422006d295009e00fc0af800d0d86177c2f0815b083a278408594090f9631b48db92c7006200341fc8d64809f0aec018c00d0d6a1b0432a86c30062017c0218015008e016402d8077009e132c64594a300f24c4ca1d82110686479c012839a809f01dc018805b00b2003402780b3042101e6006826b006101de018805b00b2005402f800d00f201dc989807b09a215142c4809f0b56) (ReplayFast.packedGroup 6 0x9402b89490a16144c36c890908ce09120d0c6d9081a463a0c7c365031e068477b438780620144012800509fe25242858387081633b436a440b8e520a748f386b1081a056a1c3c031004a00141c380b307ef0ec41d98b7a870f00c401292fd0da901460a98051076a463a1aec27506b90cde0ad936680a3054c02b86f723f64b2436c84af0a7a014428b892902a226b406280e111f21c04018840d070e10541f3833703122a6418c87611ae61b9427088650f02101c8b440518a7a1c0400284ed1ade014440c87fb231e0d843d288f310c220b2122c5a50b19054e01280308193110468440aba79a2422018c031000a02ac2d585068157141c0558109000a2ee406440ab8e8e102a02fc5a70a2a358447287088063017c3ae8109036e054c0188a6f15060eac08486f705aa1b6497e84af09fa463c3d18cc906c2185454983e71a6500c62d0815314de00c453382fb0f4e02ac54484ab0f66091217ac68f0553128402442458756102c54984d30d0e28d443d9127244900c636c85a100be102c0a98a6f07560b541ac86f90a664bcc8a18849130a2a4454986150896197c367867f0d0e00c443f887b151233bc25883f70bd60bd41e78a9909d215c497d4153836e09142c785a102a62a0a122c0b314ce0ec40db8245095602ac17b8a58848b0b5420591bb0986508c52c837f0cde19c45488a79146a00fc115907d20d23824154843d0cfe2a4c2428c9881570ec43768245265e21f4924921901564b6454142458482091492e8a92883f16940a9440f8dea18847a7440b80be2a5a1f8c3f1150e1d2454143f180ae102c54243ed852655121f4c423084a1d321f1c5f525c10f6625a830506650f262c9859f00090d5e1ab82b0875305a454a43a789ca12cc27142e584d6128405c85e923260b921c9c3930e962e221c9cb8907261d245c7439380ae2e3204fc17f013d0e3e1c29278871b297c5468a9b150a29cc254853086f3065481d42e185c2485c3ff43659f920654787435b8d621aa419e4357800e227215bc2b707790856503833523a1037e32880df011502ce67086f90e5233b40a880b3041e4bcc29e86d9082504ce09982148167213c1ac86f901650d2622c919e86730d2419c8a268693001402b8a2486731d24002408d8dee0232144c67128020dc4aa0408d8db2463c1448908802b0054046401f802a007a14cc01505310cd600a8910862300541884313802a0c4a180c01507b10bfe00a864e815b005405642bb802a111a03fc01500fd0ade00a8b0e856b00543b442a5802a2012147c0150fa909ee00a944684d700541f84215802a10b20b7c01513a5027e00a89aa810300549fc4077802a268203ac01512f5016e00a897480b300544b94029802a00a2027c01500e9012600a87f8808b011487b85d121e501162dd95ac80870d0c2c640199efe3a740ec8d6c802b0a3c02d8059002a005e0038210802b0a3c00a8017009e006400381828033010c0228571229e0a3c00c80450b0a160c21589be808b011400c87470092042422a8046808b010c03b804e8087006414780430b06161484b89be8087013c2ae8043008a01242518ac5000901de021804513ea15849d0405d838a3a92027c043008a55d40248949000901263a48018808f006c00240198032470400c8047107201da023c26b12360a3c02c8015013e010c00c91bb00b6012402380451932213c15a805d11b2425c4e580951b1e36fc0e082111bd9006600c805713660a3c02781670101013e296801900ae0a3c0278081800e2362027c93d002e00540db8181009d0066296828f002e005400c89b3127a01740c088d902ce013e0238043008a013a02ec007051d0066296828f002e005400c87250cda001c0c0805d054a05bc13d8215056e231c491849d05160a3c84b8991067219a420f843108e226743aa816901010ade15b89390e9624b215bc28f0712001c15b88d5141e1a0c37488df24fe276489689e8856f0a3c00382b70e96001215bc28f000e016c02c8043008a08440128692842b0a3c00388dd118623b448a88e3070a1b8c5b7859b120905be02e852d02de085202ec01500ba56c41ce940127c60f8a0b7c05b051e005c00a80070302044c02c804700860a9c04f82b702de247c46283a71b1905be1478059002a0a9c04f805d00b60d8c00b80070302044c108828f008e01140b78456856f017402d8363051e005c00a80070302010c02288c7124625c44d78947075a0d2c05a42159236239c02b88ed042a245215ac93d142609144c542b385161a52150c5c319a10a3e42b88c100ae22e43a588aa84f70124023852e811b44b40bf817d08621694393866b06720f7c04682a107da120458c848e84b31a0c15b401f8ce21c9c00f8442844f47d45fb922d14e247d45fb8589021209648fb8185179a2b2452f8167004a096456491f7044e2f3212cc00714bd09560eb81d11f51093e4db8a2f11f508fe06e84a100d601b411d83f30a8d08be7d88dc7035a3b9a048c17f0121089e1d5859b201507ee1ad8ab2837f170c58140b781ba1f6205acfed1f3e0734761405fa3821b7498a8a3500be2a0c00d95a1151212a48d58a7916fa141c5378a59051a0eac1c1895080bf22ac392805702121b8c36e84af262a28d48e08a6f037e017c35c8a590706089c19a835506ae02d40fd8b6f000a))))) (q (q (q (ReplayFast.packedGroup 6 0x33c18c8325023209f49c583630dea0e6a08cc1bd204d033e0cc804104661a8406786a3250a008c9e6820501de00f4101818f09ae137c36f82c9273e050c10d811904de1e149f3904d031a394a0c7c199008206c400382330d424a1407a80f70406041411c821f031e479c328829d0c12022a0c7c007031e08d4134c47926d908e600383810472015c1ac8ac3159a2b5c0b5836715a6265c9088665159d08e639491e708764742119c1992aad087e00386ab0e521c9c0c7421ba042063470742059b9a06347c64203a79a2ada0d5c6f72235066600380b70081063e0338747031e52f4237418fa97a2bca075c46f15e5010642d80dd01d606641da8469101e30840208203031d010613a885b01de050418f81cf126e1e1c00387e106a21c1c08580408333164459781991b69063e77481931b9904763ed87770ec503ae075885b002f037400b40eb9dfe37940c7885b027605440ae8f7d101e00f407581ab023a1e14102835d08d1081642d815f0082101c1fe901308fa2db20d5c85b02be01040a88f7d09e613d480d848516d9063e08280930356164442d81931842063c7be831f076a203a0c7c1050126063c42d80dd040707ac0dcc1510421063e0498105168e041404981ab0b22063c049885b076a11a440782331841063e0c781b7020a024c0d5859110b6064c06e83b5101e3084108831f02a23df20c7c319032604140498b47036e216c96491fb18422cac0ef9339135a406c178850b164a173c020411f843e2562078c21b057a08e206dc0e308ba12541fc404789da011a064c1e50a0903167ab8ee703b639ba051d0e31f52076c76440818102028c0e281c91b8e0dfc73f40a39a520dfc7264081a08e3e1c6fa81db06fe3a92028d0c703b63b0a015c0050192036c078805100561bdc1b7402b800a032406d80f100a2020408f8387031e1f6406e80e5105a35bc2038f7702863a5431b8ddd1fc60314380802b20060dbc37a917f1fba2ffc13480a2831f134429e8aaa80570fec6ee802b007a050c17584f5102a516c3d084930fee09bc8068439107a0f947ed83c127e9014608f80f101b6063c070800501920dfc1b280510b5a47ec964827b010a2074a3a856d089e0eda0c7c081023e3ddc77b813d005a00f407880db0e0200c46ee81ab1fe60ed47f68fe304ea03440c780dd0216401c39081b92006080c7ee83212342101c23e90048407464c242824a837304f4016803d0405063e0408ddd01e200c477b81ab1fe63f8c06883b51fda09d408f8f77027a00b401e80db0e0200141b28051031e06e40af8d6f0e42464c801820387fa4b920dcc0310102047c7bb80f11dee37740d58ff3076a3fb40c7800506ca01447f18275027a00b48fd92c901b61e944a189f12006464c4ad917c831f0ba46c68fdd06422dea08fc0db01e20014064830a81e3020406d8005019200c408f93cd09fe0b840c7837f0f1e068c02880f1052204da08fc031000a3f2410182050e02032403c89491eee0dfc6ee84ff0056069c80481b9023e100c139847f09a22c0c203879e880709d450d4273807a468408b945b09a21e7a0dccf77007a1c0426e815909a2132426d84150f3e10ec8008503201a100c4238fdb04e62062040c0db0e02001406480310102102c27f8bef070e06e47c38df5007a00ac0cd9045084a002c2158423205e13740ac84d10992136c229879f250a10ec28186f502861d7c011904927164622211c005081600c404084ff17de06e46fa819b208a036c3808f87028237d4015803109fe13443cf8423084e10ae0689028884f002c01e875e884b37d40158f87007a00144a4803109fe032435884150276056423f811f036a2c0c3cf84070a722064069920f084709d481441b9837206346e344158d72114a205c08101b6001406481fd0617054436c83e683fb1c04002803103fa03743ec82112aee042c205813b18d611fc4a1830b007a108c6d68e2f1c9200b42038e2104ea036420a87ba884700f4015819301a63d4c7a084071e6a45a413a8415822e516a185cee70326371a0fec005006208a4015819b0332064c59581fd076a02d447980d104ea0c2c73f8ee700761f6426880e51ade20b40a68276861700141da80b511e609d401e81cd028239bc3ec84d101ca35bc4168277880e330a114c2771b8d0206002803102ce03241bf822906164b248fd80e1010205441b28051082a2d140fe8c3117fa065408b8ee6882b0c2c07080db000a03241bf92c923f602040a88365045201442d6881d010a09eca3a844f0ad90c2e00280c906fe08a401881a312920b840c78051026e1e3c078829180d2109c235830a84532fbc31b894881b700c40128109000a00c41c3829101b6068c96491fb02a226b40408a4718d653741148ef71bba00b40d58ff3076a3fb43838275028e27c48038989200508a60ea8e6f03263652064c7290e4e032206dc005070e00c406d84ff259247ec0a894512581036e1bf80db04521ca44158d08852301e41b280dd2aee042c148840b1ad20dfc635440b83a23b9c678819306fe371a1c3cbef00f21f6406e83659ada0cde19b81d503a239fa19bce9503b63dda178c031004a0014028853d05e21b541fb829d23ce1b1420586f7090a148a178c359077a014406e95771252042c122c337000a1b5417883f680a300140188051070e) (ReplayFast.packedGroup 6 0x94a38917c80a71dcca014047841a073c0ab815f008e36cc0cb8db0808f055c01e81cf067205940af81950f02065c71e40419b3a06546e2403d807a073c0a8815d027601040238dc11c3a03bc71087070415011e01e815d1c3a00f40a88dc100a6010401e81cf01de04ec38380471c4a01f408d87890fde14d203ec4f509e6388c23d8e2a808300f40af8e26807b05440ae815702be00f4020807d039e05440ae815702be04ec05481870402027400281ef0b7238e204ec15702ba36a40e7809d02ba13d42798e3108f638e2100c20d0401082e18f85008403061c01e81cf02ba055c0af80050b7207bc413831b041507be0e7813b02be055c0ae815100fa02a419c800500de00940ad87210c42517c02b82d508ee11fc1108b3916661d2456041878276055c0ae8151007a36746e18dbd01da0c3438385f912d101f603e81cf032d01f601e815102ba055c0af80419c6a372c6d98e0d061a0c6c724403d8082073c0a8815d02be00f471a8dc3008f173c0238764807b01040e7815102ae057c13a81971b9636cc01e8701030e08042de8e6103de392403e8d968403006c276809c830f0ce41008004807b057c01e81870212080601285bd1cc1061e1068338807b057c0ab8db301b205440ae813b00e200f420088a91ca20f1c36c830a807b00b46e5803d04ea1eec88a831919a60a9c0c341978b9e001400380308083073c0a8815d02ae057c09d8041015338cc13a8db11b92396c3838e47063e50b4100404182ca073c020820d067200140a8815d02ae057c037819705aa508c390919f01e21a1423b83b90151065e00281210e4a1cc43999315271223f41dc8025015302a46e585b91b9d02a605485b91c6a365c0018e16815338e43f680031c35027600383d0808308340e7815702be027402081971cba073c2e780048083073c0a8815f000a01046e585c51b9901060e7815702be02740548197008213d423d8e568083065c0208d9901de073c08d87850ee6500c0658e28832f073c2e280048153073c0b281570152206c19c40a9839e055c0af809d039e16e40024041839e05440ab8041063a0ce2020c1cf02ae057c020809d9cbe36cc0cb83388083057c23f815101ce073c0af815702ca0274279847908fe15ac0548ae90a92010419c409d88fe206c7308db7013a13d423e8e5883fb1c1c6d441cf82a2073c05481d30451073e0a881cf03fa373c0eb8dc683fb05740a881cf1b8636240af8dcb036e059423f8dc91b8e11442e78244839f05740e881cf1c9a38bc0e7815f1c92073c0a88229039e06dc0a8816508fe391c22885cf03f90c766e681971b390a5e19b81dd03be075c73a415983be077474340b18a2a02c207bce9b03b63df207ad0fb03b63b5200bc0070f4a085407a868f002e03dc0ac86910e26015cab0800712c60efc44583a682b3009400b40f78e2e009200bc01713b503d60038085076a001c18e832501ea0a5c10a91d3059e1e9434786e527fa1e042e7815881eb03d400392c881eb001c94280f701ea0c741b182d50f4a125a192c31d000e015c9648362863b001c3d283b5063a005c1ac88f10c8610fc012821f02864f342f98c0109c10c761da91eb052e190c1674297a4420cd4a004265a60a0b3a0fdd1bb04b5069669a8297034a474c0709415287a4e0c1db939f07ba01220d2c29723a634d40708297282a0edca37815d05020d8a0c7d4d5138639940e2826483172b940c781fb15e100860db832d004206940c58378808b01148218c7d208d0c2ea05871c85e3138c003810b05e20c2c2d68909047d0c2e4da89ed06860092178c4e302be001c3d2810b05d703744ed42d3830a0e5ca31405180a23e7a164c9031f5d0a7e6ca8dc7038237d2144c729052e0e5c1444291a43a48bc97b40ab8156153a0f3c0310e921d2c0f38a6084f71d2c01842498e9200c20f3c057044d056636a802a817b02f4059835900ae079c42140bd8166015c0ac89ff017a0e7a0acc2490ce243741ac815907790926059835900ae210a0acc67106b209ec255800702b1079e16a8472817b0d64169867121ba09ec6768159017a2f2c18841598b96054437c81e7042206ac070824902b109ee1ac86f90c623d3a139d0a1217a0b6476b4141828243cc2dc90ee8283173c2de90f6822b1f8c612410f8282043a04fc115068101060208b4680b3016404f4267836e099a013c02724cd038e07183ee81bf196406f42558e520f6207fc6b101fd08e62d58812821b00ec08642358a82150c027423394ce1d24535421f8242086e003820597e600c2101c749094d070e0e18cab1835071e1d583b30725061e0c39190837b14f4a384199875a0e8c1c9418f95be015c570418d915a063479583211dcd063618f831d1dc1056635481c680cf39346ca81db1b8d012e033804b02ce30f20a1c1431f563ffc0e790e2828709547f981dd1ee904660ee81df1cf903ae687872501d50106020800706fe343c2f680eb8e521c9c06787491055033e58980ea8083001c02080b7019e3f4402093cd023211fc8098143202e174455b80048287033c08c847f202637947e8804109aa403c2008445090a40441e187f51012175414f8fe6823301040678fd1279a406c59185c10009033e02080cf1c96063482280dd000e1f62067c04103324f3410282330d424a140ac80231892)) (q (ReplayFast.packedGroup 6 0x5ae7d98fb102c6033c0db815d030a55847d88ee7045e06bca3183971f51058e0db8fb31f62057401885b10b5e3eb409f8fae82bb3ec47d98cf1036e02047c381a70b6a00c2067ccf1036e0a5c7bb837f0336371a025c00f019e1d1c025414b801e40c20a4c1491a06066c65841498322069c65640eb92c603aa0a2cb27001e1d245964135801e166c2d08c7e825f003c0a5412d8cd20aca095c1450292410a026c04d1d4903be0aa80ee825316949a7411d83660d4a037c67500de479a008c011257d03b6076821c82371a0c145822b0cc6176417b86ed075e1d1443f887d110633bca6c88352492175c2f7930d22420f143cc84ad080a0f543f983e90486085a086c2f907560daa008c22b0cc61b4c146838305f21fa43f38cef0f6a1f2489092652b4a004418b840504ea1eea07fc24f0b8e0a8456240efa59e1be420940eda6d229146c540e9897616b204fc16d062902760e2883e80ef106c072804e80e701f41394019812e0062032c09f1f463e9c2788fa080b707440ea8e8680af058438b89e080a7005c1db400fa382003c3a580570dba016c33695a1262a46ac61c8b35184a014c04a8007004a061441583c92a6a379a02dc6dd00a6001c00295a1030a20ac1d5805b17c219b4a5e9315071e0e148d5857116a61fa462d828d00ca0d3a02dc007000a0eac02b80250792402a029c27b001d00e6218837c801f46ac8e095a10dba4c5402b800f147629cc1468a7d02122a342b984210b26190c1c08039044e0be4148833900b61edc3f4922b00a6220c54d868723aa2a7a02dc22d05fe095a029ccef10d500e602b800f02122a342c98a7d084215cc36e9315147629cc1468381044e0be414883390b5608941f88b6f246a12ac410875501820e3409684c704ae46fca8b812922aa18a464183110bd20ada007c05709de470402b81090dba4c54395800f004a001c0c2804b16ba062c1038fd32676402c6f3809507562cea007c05702121b7498a8c5d18562d241c4828d0aee05ac113800705f218ec57287eb052216543aa863f0aa21a7493f400980120a3c3d140098012001c018864317e500262d5800700620ed400d820d0496014c392839d0732002402d866d0dba52f400788a100e613449568347060e01dc01c868f2b2e47441dc848e80730a0c01c8c8e80ef1184286822301fe0e540ff4073806206dc28f809d068e4534183847d02c5003e00d800f0621016e04e837a80a70ed400d824b0435007e174807310a9006e0f681e503d6007c029801b025e04ac03b800705d200c425580e9060e19d42d9805b0fa2257c4b640e9a3820c1a00dc01b00ee001c2cb83f080ef07ac02982e9003e07b403e80070955014e03b805303d6083410780e9272649ec07682212b3a188c18040eda3760e7a074c007279a002403b8053076a007c0f581e503da06dc39d8307095603a41cc82530cea087c1ab81bd04c501de10681b7013a01da074c0e905b607ca074cec71ce60c347594077817a087a039c48311e1014e0298331076d014e0398053003e07940f6820f00ee096c13e83b680ef1cec10c867505a20aaa039c05303d607b4106820f00e6557c3068483091901ce029873b03d6083c03982d1043222441db407380a6007c0f581e503da0834107807300ee25aa039c73b104a001c00493cd06ae12ac184931104720b6c131825f04321262029c20d041e014c4b583b680a70edc0f5807300a5007e003801e80a7014c9434077a596525429d84af07d5014e10a959105ce525201cc59314c9007e0f681eb003e00e4255820f041a07940748273076e01dc076835900ae017c09a84bf00a503b601892ad17e501de00f8039095607ac107820d03da079401880e904e616cc3e885bd0b720edc0db889d0b2e08e409780ef01da333c7648ed31da2143c0b78419286e50a41af8281035201dc1578a2a81df0edc6a49173217242dc2878419286e50a40d4807704c903b65ff82d9019642749a584cd0a1e1dc484c8a39213503a61db827d12d60cc41309591292900e61db81eb041a083c174939312d60cc40b8828f0d11007e0f5820d000e007c04e82e9007212aa04ec66d229a127c6344039803e001c0f583b500124f3433681ed041e02744d3925f13260c3401c409d806203a407682d91dae16e404e8ed281db00c485e85b9013a42e2074c031214216e484e809d813a05ba00fc20f041a07b40f281eb076a007c00393cd036e087c05e828f008e0b546c587211b3614f420c809906ae04d41b48ed7217a431c7ab90ed21fe03a41ff810c803f094c00f839e80a70ba400d93570fc6014c2bf84a481cf307c0738c14815330540548c1f01cf015c3a58c1c81531d2460a409d85061a2203ec2dd1d760b5c760407188fe039a037c2a30051014e2cb8b98808f09ac34740418b2a0ea498f92a8807b12bc3ee834d17dd005e0ae80168013001c0f3400382a2000c01e820d039e055c02083388007083401e81cf02ca05740ab800303120ce2001c03d000608340e78339032a387c13a815f02ca055c3c080ed000a057409d85b90e0e390ca1783190642384c004880d004a0d248b84009823a0d4a001c15702a23674077815d1b52057c6d981cf008e0834002813b00de01c46d3833903fa09d42dc8db708fe361c06580031b4a50bc18c80530f0a00249f984ed1b5e) (q (ReplayFast.packedGroup 6 0x240af853d047e0842024c04b1a21009e06084c1180e045c2aa401b8092021469d872900361b640778ce102be084406e92c90f4a015c2588027060604a2013c049006234ec00d833902be084406e80850e521b640778ce1259207ec03282e901c20e84013812f03f60ba425581e70062096443e924904661d2417b893103d5019617484ab0b3601ca02bc0850b5a09749b981fb05d2044a00dc049010a34ec00d8ce100ae1f8c0328d8b012204fc1258085027e006c018889d018e07a487d90d91f7a0c7c11940c7810a083c063413f82f601d2048c085207a003a032c28f1a750126003815f0422012402b829b076d012609f85ad0af2057c10880dd01c204fc36c827901de338403280270f4a10c424480490796157496482610d1e1854048814b02c20ec41d9816b8e9206ba0b0c4311a8236343a4822482970fdc0154091800a008e3a48022804f1b6437a802704aa16b4218834306060244014413f8af2057c10887a501ba0fd2094c3770d1d044e03984aa80af057c02b80e50832013c1af811300ae106400484ca822704fc02bc68f050a058438b823f00ad03b607282ea817305d40a24035848e0f7a011c0350046062c05c8717076e0e5c0b787110e1602cc10f8729077a042c8d18627237618840b580ed0442052caaf82508173008c5e5868f055204fc1de4065817246ea01ac0650316008c38787150e2e069c05e821f006a48840b74035874a00d4a11816a80cb069c05e821f074a008c1db83810a7a088c0328221000a165c089816f293e48ac4418687081e066a089c3bd0216468c93d406584461bb447f922b1106078c19440238046463c01181130c220d6410f83a5075e069c1108729053a0b8c50c84ba8047044c308806506b2087c1d283af034e088414e8023250628641714023822601941ac821f075e08841d281a7053a062c17b83450c220e041cb816f0db2508c171816b271619840119373079e4a142364065817a044c1db818b02b651d43908223000a165c308821f074a0ebc0d38221053a15d48f3816f23e230ec1de956128c613ac0068417190617dc0328827063e2252089c1290e420ce400b8113000a127c36541298c5e044e08992f3043d044e0c58611033604a48c782230dd21c840f6868710fa0bdc08981c509523194313816a822704a48c782230c22066c390947503da1a1c30a887f24520c6433f86ef0296090443d912719de08bc0898691280205ac986816e822711fc8dd9599022508be18c91a723e223ba0f6c22303c7165c0024129863218440cd834506c2062c17b82f50c2a1c4c3e9822105ca04a443e924903c504a61b08611033619fc374874505aa0f9c0948238822705bc70281a681ef253c4f282b881eb03d47d8409f8b3247ca042c08507e1016e5ee805b01ed02160e7809f00620a343a482d5010a044c459949a839f00c405e828c813f07b4018827b0e92165c146822f039e07f404d80bd0dea08cca1181eb074a058c3438af903cd026e16a81ed017a0924042809b07e2027ca0083cd022611d4620949a813f09240f681e72846058c05e81f3074a07f40ca93948137079ca118163017a07cc1d282d501320ce404f81ff06861b6401a81fd2442026c0894099817a0262042c0bd03e61bb401881ed0956079c042823d07e2165c5b78329050621fc338922921ba07ac92982de847b02f40f983a50dda0bec02f81ff0b260ca443e92232492078c0f540858956079c01881ed0672166c5b7838105060eec1db8085052907b6018874903d9031e003828d0626031a0e0d01f1f22070475842358a2a1302105c677041506d6170931d10b105d604a818682e31f8c0f241138ce20a4ca00837107d903060b887491849026606083470c422152024c04900da055c2a28099009203940ab897f0735026602480e51af50126024811312fe0262089c2a10409026604c8157076e0e2c08940498132501420c8049076d02663ec84c5036a055c0ba826d0036501420c945f05aa02641a341758fb2006c26283b5036a13540ab826d280a1064a2f823505aa02641bb85fb23a2565c089817500460a1c214823c84db011c13642a1800e042a02ec1db00b90a4609293cd1a51058620e8161009d06ce3a381b2801f003c8ae4205801e0812021c00f00850a360078bf28407003c1014233801e08ca145c00f12d90a0e00782ce8503003c663427d801e10fa090c00f0241070e00781c284e7003c1b64265801e1122131c00f0921097e0078cda84b7003c27b4257801e35c2127c00f2ad1092e007857e848b003c54c4243801e1d6211cc00f24c108be00788ba845b003c64d4229801e304a112c00f1761088e0078aec8443003c560421f801e2b5a10dc00f154508660078ca4842f003c5b4420d801e31ba105c00f190908060078bce83ff003c54741fd801e28f20f9c00f14d507be0078a8683db003c53a41eb801e2a820f2c00f14fd073e00788be838b003c57941bd801e306a0d9c00f17e106be0078b828353003c62341a7801e2b820cdc00f15fd065e0078c66832b003c1cf4191801e2f020c5c00f1595061e0078c0882e3003c616416f801e2ad20b6c00f16bd05ae0078afc82c7003c54e407f801e163203ac0750cea01fc8f38435086e0c14014415d87ee0012067cfb11f6605740b180cf02d61454a1e9561045d) (ReplayFast.packedGroup 6 0x4f488a403380660012023c0051d4a00ce93d81c6804301740e581df1ced007e00f8021006604dc002808d003e008409b8b7f00090086019858f0042065416082c70136009402382d506e1011e2c7802128020652019c0470066007c09b81a3000900ce04d801f009220dc0ca80330b1e19e442d8ca300fd011e2c78046809304dc00f93cd000a0124019858f00f1012609b801f279a25240024047803e00cc09b80051292026c00f8025008e04dc36c840d0779011e019801f013604dc00286ab0d661af43938149065a03ac012827900fe14f449f852311f24f3428d4033803e026c09b80050066014c5fd4033804201540ca4021803e02e404d8137000a011c0108fc72076059c0528033106e4f3426880f708fe40d2019c137000a026c00f80b9004240ec0128d1700b6025c07b4021803e02e404d8137000a081c01988370092016c0108083037600946838097876e0d640d0930280b70dfc4648d5d00ab11fca004049803e02e404d8137000a03dc1bf80a502ce341a019c137000a007c05c93cd0065011e00f80b9013604dc00281b1061e06749e6837f01ed007e05c8047003e026c00b8137000a012401d81d503b63fac7f08f7504ea032c9e681511dea1e9401681471ff216f44f88cc31fee101c7fd80c71311012605c8047003e01240608137000a3a4c0e88e7d02a21e944ed4047803e0124060809b002e04dc002819500120a5c9e681510f4a011c02d8097019a015474881d71d85033675e81d71d1d025e76981d71d31016e74b81d71da1015609b8005013616dc02a81670149015606c814d054e3a54383927b03320bca023c03b03aa077c7f68fe3200e050477b8a4704ea032c0a6802d04ed007e02480c10136005c05c8137000a007c7f88fff1d3a065401d82a70012402c7f4901903b20b6c13a80cb1efe0bb49e681510f8a3c043d2802d00aa405200fc0490182026c05c8137000a007c76581cd1f564f340a880cd0b51007e02480c10136005c09b8005032a0a9c0048097279a05443d2805b03a61fb47638edb01c21c1c00f80470599016e76b90c7217a43dc7ab8a4700761a6413a80cb005a05ca024c0c1013604dc06d805b01ca1c9c02440e580b6030405c809b026e0dfc04580b70b51016e02d80c101ca193432b868d09360a2a072c0db026e0374085809b002e02e41bf808b016e1e040c485b90f15036e09b80dd0216030404d80170172001416a872104d605440a1808b81ba04dc0ca867108e6022a04ac6ab0129016e09b805b01ba06e402d80dd0182026c09b810b016e5064487849506fe0d5c40d405b801203c4060809b026e001406d93cd0fb2016c072824326da4df206dd1fb2592001417889db135a036c14b881a81e30304a0c40c78136005c8c7801a8183026c00b83b7018204dc04d80252592005c002819500120a9c0638721017a19c4a38862704ce09843f1860903ea0444a00841104221f6449480f108f653746c68d51027635bc4fb8a15111e0e4c177816707fa400a060c1370136009400b8027032a031c1498671022102e604d8dbb002e261a052c011035102361bf81a280a74f3403c402780a6026a008c0b9048a029404d8137000a04e40088c3908820eac086922b00ca21d444191c30d0e316c4538c88802304dc04d8245017204e4002801100ca02f436a8bfd0f9a009c3eb87e30182470c43488770d0e127492e922304824864618402790ea470c08a4011826e026c12280b9027200140b386d1075601943a3810d245621d444191c30d0e009c376808d0cd619bc3388c61137a00445a1408d817a437460b40278d0e019439380050e8a18d43978571011a1f8c63180bd0252009a09cc005178e019405e8bbd123248ac43a94230fc62fac3228bd2817302e42c7806511ca1f8ca118708817304dc00280b90b4230c205cc245014a026c09b80050b42163c0028c7117b602e49158875238608d205cc167021902963a4809b026e001405c859f0e8e15f40b48109178e02f45fe86d5014a0f6a09bc00701370814042c0850dee026a01cc293280200e49104133891e2c64243412f85c614f468f938c8253090492e412191fa078208bc3b1028904060df879e81cf25a49588778803b04dc09c8069003902c625e80b080bb077402e40d381a61dd2061c253026502e60b4857d0b3e207a052c59f0c6a18e43dc40958d661c72048c1ef022e07ca020c0f902021afc083835b1a3100fe12d820080470edc00b83ba8007000c3a1800507560ecc1d880230e820b5405e83f7037a2ff4a118473098602a434b8145177a19bc603843d0062191c2c291c3012a0f8c43886151006542a011c1c304fa04243a3824f23761b6ca3784c3267a021c9c481b302da19bc3358205014a02440cb80230459000e00283b307561d0c3a4874b12f2000c13e820308e6130c8dd86db042e0814113866f0cd64cc49c48091041a0864011c0950645000e00283ab12f21d241d883b30e8602f40b583b1017a508c2398281028a039c26191bb032200fc33793310456061c0f98207008209cc05c82291c1e37ac708855d01ba1f6400b8211000624ba002c0050046048200ec01d0185015e0f8805682271ac41de815b0356006a077c1b7129249dc56240c78d5606ac13c4091804a0812032c7470ced015e07c93328097135c22f40098036)))) (q (q (ReplayFast.packedGroup 6 0x4f3442c8001279a000ca37931d001e2164012802d279a049c37f83d300f613642178059049a00fa000c00100fd004605980f9036e003c012801100ae060c047848a802302cc0db800f004a0044009929100f201b4035806901864c6c1f9823a802702cc0db800f004a004ca378003004600b647b83bc80474f3400784ed07a602fc1488adb006e37d478784d9099e34ac022812b01a6410a009d46f0006003c9e680bf10b1004605986db0be60ef2001c02d05fa004c0018031001e0014023804f004a015400f93e925222c64036806b00d245e40118005003e09a43f1807f047600cc00886fd10d90156007804f004a00c4002802d0026000c1de833100aa09f403181cb00f901560168013008e0ef41aa8331006223dc027800325222c648ef806d0475013e059802c808f00c4007802d003201060598024807b1574074402d800600f40188005005a00e408b86670082003c0ae858322d621cc3ca83810e52011c0b2837522320efc4ab4035806a007a023c003006205740078013003200941de8047060a479c32882a4808f0064002800f250a4a2c4a493e908fe2f0c05d403d80260eea01ad28d0779004e00980030062001401a83b700720024007802501661c84313804102ba00b408b86150b060f8c1d880a88027004c0a8803101da0842009c031007a004c1db403d8062001400183b5042a06948e991ed124e010401681170722011a01ac017001d00ce11d868f0c1a121a011c0331265000e0118381237a000a019c1cb03ba00ca011c023001d00c6003800e80270e04001400f8492013c0fe8055000a026c007803d07660ec401884ab03e6086c14e82e3002600d40f3824103d619ac0b182c52a8500f6102809b03ce092405e81f305ee00f402a8005012207bc2d086eb00b61bd40f5868710fa4924195893104821b6c255405b801e508c04d84b10db21ca4027821d0492508c0b1803d01361ca402a81e7017a1b6427c804f03fa08ac00280911f2100f601e800e806301540028249076202f40f9400f849209ec10d8055000a07fc2cf804f03fa016c25583b3001e488c0f5868710fe04b40b8400f849207fc0188055000a016c25583b3009e003c0f785ad192653140f2405b801e092413d821b00aa001402d85ad003202f40f9809123e20ec4067405b81360a74124827b0436015491180bd26e604ba02ac00b0492013c0fe8031039e07cc13d821b03ce13ec04c942303fe12ac0b185930235013e144800a807f1284027403d80be107c042402d87660ec40d7402180ba03fc562806100b5007e010803e803b09d408e401ba3ce194414e84628033002c00f8005034619e401682b1003e006400d93cd06fe2fec018800f007a0074ac29322807b472499e82bb00aa037c4c485be805b19e4007802d0072007c00c93cd0156081434d885a805b0eec00fc019259247ec0a889ad0016007c8f5813101f605da00fc00b00324b248fd89ad0cf200241da802d003e1ac406b401f815a47ec96489ad279a00f4273807f08ca1a3200dc72900150066005801b000a007c00c80dd016e042c081827f268a01ba00dc0ad0cf20ac4002801f0032006c05b808323fa2e1c27182b507ae092a041c679001d00ee2c794750562469c2188721012a51d407694710fb21b642738c830016121c099829d06f900b61de9339264a082400d831901fa00ec04180bd0059020e1de807382a202ba01dd1a7056100b61048151029e00140418073010e051c01680890076074c85e90f7019609d438391a1021214ac10540899db611443d28ed880e701cc1048fe91fe209d40a78f01028e3a7401d802d01964ce418c8151003640643d29015080e03548d04073a6720cc41748073002e12aa043cf571e02074c73940839d8e431c0e98ff080f34a4407c8b191852055498d850f22820224035853d2336121c9de868a80ab196c06f84868043008402a40618a5204142b8806119aa054a030c571036e16b4082890902a5017666882c880b726644a6405580ba39fc0e48f8680330a5c00c403f807e34a2026d1830ed901060db8326807f233c6394039872e002a013c25700ca05b200fc07903f20012008c4b726da08ec2b3958f099e4ba2005c00b026e47ec00f8185009a0024ab0809b002e537c46b858700221c8400683e1288a17fa008c01f026e009c0ca801112c611ca008c04d026e007c0c280110016157449389da8023002c09b91fb2592007c0c2804d0aba009c0ca95610136005c4b18005135a08c4219808b007248840c082bd286e010408f826700a20314008803f04ca0c3492f89a680231d24008404d8016002400f9561026e0614026809a80a703d40ac8edd03b23ef2026d1fb19aa00940584027804e002a024c55d19aa242400d4047814604647d581d91d95002e00583ba806f0724737819f1b2900ce5b08ad080170654338800b026e007ca6f88d7030a258c01980f905320b2c1de88f7251a4e7c37f84b7065e1b7c1994033832a19c40058137003e06144b1809b000a0ef48c18473005e01842ae818f0066067c14f8021138100ce019802118e500ce0268124805f021c0bc400b826e007c4b1837f04e203cc049809b000a002c5da80ef01020084467400b826e007c4b1837f000a09c401b8195058603cc153802f129a011c065803313de002c0e08f8704de) (ReplayFast.packedGroup 4 0xdd400982890002000c94691832b2602040929291004e027419d8121178900560098011000206dc00780250069004e00480110512518c00080c9036e000c00c8375076a558400792c923f60094009892704d20b8c26180330d0a01c4091820b0212027c0e14013801e00940db806700a203140e18013035a0d2c02981090282027c12f827f0d5e1c8c22d93b1002a01fa00cc1b70141004600081b700061ca4007801900560094103801100ea16b437b801b208a0b849e6804b1722040200dc00f036e006401286f706de2422008c00f036e00640128701000600040158675228e1ca40088017259247ec11b800902261c84a3891e70036035c03b8d1f053a1d9c4d6813b02ae363405a88f302d635440c6801d067e0c340c98fda802306dc00180010056451c00883bd03ee1b2a008c1b70032003c3b384ff279a029a000c1b700020064020800e8003000467082fd28de000c00780250022558400b833d020e1bfc9c48013191e019409a4013844e098c0d94011877a06dc394800119c2003c012801f06fe000c040946f06aa460c0928845013a009c5a5812126d219ac0174001836e02cc000800f02a201cc3d2802513b500060db8001270603e48f682a30052000ca3780111406038c00793cd0c7900060db8011016651bc001931d001e)) (q (ReplayFast.packedGroup 3 0x431c7ab8e4d20fa42f415680e68033003c00b80090e420edc01c86cd02fa05fc0149463009a000c8c7800d009200ec1e38018803706dc9b980111406004c00a800f002e47ec00080c900061ca400483b7009a1c840ad803905a61b3425d86d90a1216b41858019a17a3ecc8638f5721ee393483e90ed01a20ff40874015801e004c0088001036e000c39483bd251a460c1dd85dd06ea0dcc00a826900320dfca1182e3081221640218cfb0dea1c3415f938b198a1a3a00cc00f27d22c6442c87e30d1e1c34021401586e6003c0db8729003e00f40da8bc30041004e00983bb00260ef40078025036e0054394837f0022) (q (ReplayFast.packedGroup 1 0x2c0028001036e000c394801100260054064800f002e006c00483b7009a1c8401c94630032084c00e85f700190076a3a885102b61c0401e854f0076) (ReplayFast.packedGroup 0 0xf000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31986 : (runProg 6 (evenMask 217) (s31986,get4 s31986 0) p31986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h63 h64 h78 h88 h90 h95 h96 h103 h106 h112 h120
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31986 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3674,(R Z7362 u95 95),(R u1 Z9 1)⟩,⟨Z758,(R Z4668 u112 112),Z758,Z758⟩,⟨(R u4 Z1831 4),Z5426,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2613,Z6790,Z2613,Z2613⟩⟩,⟨⟨(R u65 Z206 65),Z3885,Z7553,(R u65 Z206 65)⟩,⟨(R u68 Z1010 68),(R Z4868 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2016 103),Z5805,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u53 Z2819 53),Z6910,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u112 112),Z7799,(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5054,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2216,Z6234,Z2216,Z2216⟩,⟨Z3052,Z7065,Z3052,Z3052⟩⟩,⟨⟨(R Z646 u78 78),Z4348,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1500,Z5219,Z1500,Z1500⟩,⟨Z2363,Z6682,Z2363,Z2363⟩,⟨Z3424,Z7189,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7407,(R u65 Z30 65)⟩,⟨(R u65 Z851 65),(R Z4743 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1879 53),Z5501,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2697 120),(R (R Z6820 u88 88) u95 95),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4014 u78 78),(R Z7602 u95 95),(R Z276 u78 78)⟩,⟨(R u117 Z1067 117),(R Z4896 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u120 (R u103 Z2066 103) 120),(R Z5850 u112 112),(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u57 Z2926 57),(R Z6934 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z519,Z4198,Z519,Z519⟩,⟨Z1349,Z5090,Z1349,Z1349⟩,⟨Z2238,Z6334,Z2238,Z2238⟩,⟨(R Z3103 u128 128),Z7085,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z664,(R Z4394 u112 112),Z664,Z664⟩,⟨Z1564,Z5289,Z1564,Z1564⟩,⟨(R u63 Z2420 63),Z6733,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3486,Z7241,Z3486,Z3486⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3787,(R Z7455 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,(R Z4769 u78 78),Z917,Z917⟩,⟨Z1933,(R Z5566 u112 112),Z1933,Z1933⟩,⟨(R u53 Z2729 53),Z6844,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u103 Z327 103),(R Z4044 u78 78),(R Z7682 u88 88),(R u103 Z327 103)⟩,⟨Z1110,Z4935,Z1110,Z1110⟩,⟨(R u106 Z2163 106),Z6034,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2942 121),(R Z6979 u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4256 u90 90),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1392 u95 95),Z5130,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u106 Z2282 106),Z6412,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 (R u63 Z3220 63) 64),(R Z7119 u95 95),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨Z710,Z4489,Z710,Z710⟩,⟨Z1659,(R Z5325 u90 90),Z1659,Z1659⟩,⟨(R u64 Z2464 64),(R Z6752 u88 88),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3547,Z7294,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3860,(R Z7492 u95 95),(R u68 Z164 68)⟩,⟨Z968,(R (R Z4797 u78 78) u90 90),Z968,Z968⟩,⟨Z1965,(R Z5687 u112 112),Z1965,Z1965⟩,⟨(R u53 Z2759 53),Z6875,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4126 u90 90),(R Z7737 u95 95),(R u68 Z371 68)⟩,⟨Z1167,Z4977,Z1167,Z1167⟩,⟨(R u106 Z2183 106),Z6154,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2999,Z7040,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),(R Z4292 u90 90),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1439 96),Z5180,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2330,(R Z6580 u95 95),Z2330,Z2330⟩,⟨Z3357,Z7158,Z3357,Z3357⟩⟩,⟨⟨Z728,Z4625,Z728,Z728⟩,⟨Z1761,(R (R Z5390 u90 90) u112 112),Z1761,Z1761⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6773,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3586,(R Z7333 u88 88),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R Z7366 u95 95),(R u1 Z15 1)⟩,⟨(R Z779 u32 32),Z4685,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u4 Z1837 4),Z5452,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2639,(R Z6797 u95 95),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z213 65),(R Z3978 u78 78),(R (R Z7569 u88 88) u95 95),(R u65 Z213 65)⟩,⟨Z1023,(R (R Z4876 u78 78) u112 112),Z1023,Z1023⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z5818 u112 112),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),Z6914,(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨Z452,Z4166,Z7834,Z452⟩,⟨Z1299,Z5070,Z1299,Z1299⟩,⟨Z2221,(R Z6260 u95 95),Z2221,Z2221⟩,⟨Z3076,(R Z7070 u88 88),Z3076,Z3076⟩⟩,⟨⟨(R Z650 u78 78),Z4362,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1508,(R Z5228 u112 112),Z1508,Z1508⟩,⟨(R u106 Z2380 106),Z6714,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3430,Z7196,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3754,(R (R Z7425 u88 88) u95 95),(R u65 Z34 65)⟩,⟨Z875,(R (R Z4752 u78 78) u90 90),Z875,Z875⟩,⟨(R u117 Z1903 117),Z5527,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2704 120),(R Z6825 u88 88),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z281,(R (R Z4022 u78 78) u112 112),(R Z7639 u88 88),Z281⟩,⟨Z1079,Z4909,Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z5958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2930 121),Z6941,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z531,Z4222,Z531,Z531⟩,⟨Z1364,Z5096,Z1364,Z1364⟩,⟨Z2242,Z6342,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7096,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z668,Z4400,Z668,Z668⟩,⟨(R u63 Z1568 63),(R Z5295 u112 112),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u103 Z2442 103),Z6737,(R u103 Z2442 103),(R u103 Z2442 103)⟩,⟨Z3495,(R Z7248 u95 95),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3805,(R Z7459 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨Z940,(R Z4776 u78 78),Z940,Z940⟩,⟨Z1942,Z5572,Z1942,Z1942⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z6851 u95 95),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z339 4),Z4088,(R Z7703 u95 95),(R u4 Z339 4)⟩,⟨(R Z1124 u88 88),(R Z4949 u90 90),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u106 Z2169 106),Z6042,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2946,(R Z6992 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R u4 Z561 4),(R Z4265 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1397,Z5135,Z1397,Z1397⟩,⟨Z2299,(R (R Z6460 u88 88) u95 95),Z2299,Z2299⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7132,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨Z714,Z4506,Z714,Z714⟩,⟨(R u65 Z1692 65),(R Z5334 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2468 64),Z6758,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3566,(R Z7298 u95 95),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3873,(R (R Z7503 u88 88) u95 95),(R u68 Z168 68)⟩,⟨(R u4 Z976 4),(R Z4810 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R u53 Z2763 53),Z6886,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z387,Z4133,(R Z7772 u95 95),Z387⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z5021,(R (R (R Z1180 u88 88) u95 95) u119 119),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R u106 Z2187 106),Z6172,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7049,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z603,(R Z4305 u90 90),Z603,Z603⟩,⟨(R Z1469 u61 61),Z5190,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2344,(R Z6592 u95 95),Z2344,Z2344⟩,⟨Z3376,Z7165,Z3376,Z3376⟩⟩,⟨⟨Z735,Z4640,Z735,Z735⟩,⟨(R Z1790 u39 39),(R Z5395 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2576,Z6777,Z2576,Z2576⟩,⟨Z3594,(R Z7340 u88 88),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7379,(R u65 Z22 65)⟩,⟨(R (R Z806 u78 78) u112 112),Z4702,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u68 Z1853 68),(R Z5481 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2661 u119 119),Z6803,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨Z225,(R (R Z3987 u78 78) u90 90),(R Z7576 u88 88),Z225⟩,⟨(R u53 Z1043 53),(R (R Z4883 u78 78) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2030,Z5825,Z2030,Z2030⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),Z6921,(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z466 u42 42),Z4172,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1309,(R Z5076 u90 90),Z1309,Z1309⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨Z3092,Z7075,Z3092,Z3092⟩⟩,⟨⟨Z656,Z4376,Z656,Z656⟩,⟨Z1518,Z5250,Z1518,Z1518⟩,⟨Z2402,Z6720,Z2402,Z2402⟩,⟨Z3454,(R Z7206 u95 95),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,Z7440,(R u4 (R u1 Z39 1) 4)⟩,⟨Z888,(R Z4759 u78 78),Z888,Z888⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5552 u112 112),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u120 Z2710 120),Z6832,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R Z306 u39 39),(R Z4028 u78 78),(R Z7646 u88 88),(R Z306 u39 39)⟩,⟨Z1093,Z4915,Z1093,Z1093⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5972,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2934 121),(R Z6950 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z540,Z4230,Z540,Z540⟩,⟨Z1375,Z5106,Z1375,Z1375⟩,⟨(R Z2264 u42 42),(R Z6366 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3203,(R Z7107 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z672,Z4414,Z672,Z672⟩,⟨(R u63 Z1572 63),Z5305,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2456,Z6742,Z2456,Z2456⟩,⟨Z3527,(R Z7261 u95 95),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3823,Z7474,(R u4 Z156 4)⟩,⟨Z950,(R Z4781 u78 78),Z950,Z950⟩,⟨Z1950,Z5579,Z1950,Z1950⟩,⟨(R u117 Z2741 117),Z6858,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4095 u112 112),Z7718,(R u4 Z346 4)⟩,⟨(R Z1128 u88 88),Z4957,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u106 Z2175 106),Z6070,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u57 Z2953 57),(R Z7003 u95 95),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4280 u90 90),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),Z5163,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2318 u61 61),Z6502,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3321,(R Z7139 u95 95),Z3321,Z3321⟩⟩,⟨⟨Z718,(R Z4596 u112 112),Z718,Z718⟩,⟨Z1715,(R Z5354 u90 90),Z1715,Z1715⟩,⟨Z2472,Z6764,Z2472,Z2472⟩,⟨Z3575,Z7303,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3877,Z7518,(R u68 Z172 68)⟩,⟨(R u4 Z984 4),(R Z4821 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1974,(R Z5789 u112 112),Z1974,Z1974⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6897,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4143,(R Z7783 u95 95),(R u65 Z415 65)⟩,⟨(R (R Z1207 u32 32) u56 56),Z5033,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2194,(R Z6200 u95 95),Z2194,Z2194⟩,⟨(R u57 Z3014 57),(R Z7056 u88 88),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z625,Z4316,Z625,Z625⟩,⟨(R Z1473 u61 61),(R (R Z5201 u90 90) u112 112),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2348,Z6614,Z2348,Z2348⟩,⟨Z3385,(R Z7176 u88 88),Z3385,Z3385⟩⟩,⟨⟨Z742,(R Z4652 u112 112),Z742,Z742⟩,⟨Z1805,(R (R Z5401 u90 90) u112 112),Z1805,Z1805⟩,⟨Z2598,Z6782,Z2598,Z2598⟩,⟨Z3620,Z7350,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,Z7389,(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4733 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1862 68),(R Z5491 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2669,Z6814,Z2669,Z2669⟩⟩,⟨⟨Z250,(R Z3994 u78 78),(R Z7597 u95 95),Z250⟩,⟨(R u117 Z1059 117),(R Z4889 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z2056 u56 56),(R Z5840 u112 112),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2918 57),Z6927,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z514,Z4182,Z514,Z514⟩,⟨Z1341,(R Z5083 u90 90),Z1341,Z1341⟩,⟨Z2234,(R Z6314 u95 95),Z2234,Z2234⟩,⟨(R Z3099 u128 128),Z7079,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z660,Z4389,Z660,Z660⟩,⟨(R u96 Z1530 96),Z5277,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2408,Z6727,Z2408,Z2408⟩,⟨Z3465,(R (R Z7229 u88 88) u95 95),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3782,Z7449,(R u68 (R u65 Z65 65) 68)⟩,⟨Z913,(R Z4763 u78 78),Z913,Z913⟩,⟨Z1924,(R Z5559 u112 112),Z1924,Z1924⟩,⟨(R u53 Z2724 53),Z6836,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u103 Z317 103),(R Z4040 u78 78),(R (R Z7655 u88 88) u95 95),(R u103 Z317 103)⟩,⟨Z1101,Z4922,Z1101,Z1101⟩,⟨(R u121 Z2123 121),Z6013,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z6967,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z545,Z4244,Z545,Z545⟩,⟨(R Z1388 u95 95),Z5110,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2268 u42 42),Z6390,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3207 u128 128),(R Z7113 u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z706,Z4482,Z706,Z706⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5318 u90 90),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u64 Z2460 64),Z6746,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3534,Z7275,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3837,Z7480,(R u68 Z160 68)⟩,⟨Z961,(R (R (R Z4792 u78 78) u90 90) u112 112),Z961,Z961⟩,⟨Z1959,Z5678,Z1959,Z1959⟩,⟨(R u117 Z2750 117),Z6866,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4116,Z7727,(R u4 Z353 4)⟩,⟨Z1135,Z4970,Z1135,Z1135⟩,⟨(R u106 Z2179 106),Z6114,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z7024,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4286 u90 90) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1427 96),Z5170,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2322,Z6554,Z2322,Z2322⟩,⟨Z3351,(R Z7143 u95 95),Z3351,Z3351⟩⟩,⟨⟨Z722,Z4612,Z722,Z722⟩,⟨Z1744,(R Z5382 u90 90),Z1744,Z1744⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6768,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3581,Z7310,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3881,Z7528,(R u1 Z176 1)⟩,⟨(R u4 Z990 4),(R (R Z4842 u78 78) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2007 103),(R Z5796 u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2787 117),Z6904,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4157,(R Z7789 u95 95),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),(R Z5039 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z6220,Z2202,Z2202⟩,⟨(R u121 Z3029 121),Z7061,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨Z640,Z4340,Z640,Z640⟩,⟨(R Z1496 u95 95),Z5214,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2356,Z6642,Z2356,Z2356⟩,⟨Z3415,Z7182,Z3415,Z3415⟩⟩,⟨⟨(R Z754 u95 95),(R Z4662 u112 112),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u4 Z1822 4),Z5419,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2605,Z6786,Z2605,Z2605⟩,⟨Z3645,Z7356,Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,(R Z7363 u95 95),(R u1 Z12 1)⟩,⟨Z759,Z4674,Z759,Z759⟩,⟨(R u4 Z1833 4),Z5428,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2623,Z6791,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z207 65),Z3886,Z7557,(R u65 Z207 65)⟩,⟨(R u68 Z1012 68),(R (R Z4869 u78 78) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2018 103),Z5809,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u63 (R u53 Z2821 53) 63),Z6911,(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨Z436,(R Z4163 u112 112),Z7812,Z436⟩,⟨(R u121 Z1279 121),Z5058,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2217,Z6236,Z2217,Z2217⟩,⟨(R u64 Z3069 64),Z7066,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R Z647 u78 78),Z4350,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1505,Z5220,Z1505,Z1505⟩,⟨Z2364,Z6692,Z2364,Z2364⟩,⟨Z3425,(R Z7190 u88 88),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R Z7411 u88 88),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R (R Z4744 u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u53 Z1888 53),Z5506,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 Z2698 120),(R Z6822 u88 88),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨Z277,(R Z4016 u78 78),(R Z7633 u88 88),Z277⟩,⟨(R u117 Z1069 117),(R Z4901 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u120 Z2068 120),Z5855,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2927 57),Z6936,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z525,Z4200,Z525,Z525⟩,⟨Z1352,Z5093,Z1352,Z1352⟩,⟨Z2239,Z6336,Z2239,Z2239⟩,⟨(R Z3104 u128 128),(R Z7086 u95 95),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z665,(R Z4396 u112 112),Z665,Z665⟩,⟨Z1565,Z5290,Z1565,Z1565⟩,⟨(R Z2423 u39 39),Z6734,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3489,Z7243,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3789,(R Z7456 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z928,(R Z4770 u78 78),Z928,Z928⟩,⟨Z1935,(R Z5567 u112 112),Z1935,Z1935⟩,⟨(R u53 Z2731 53),Z6845,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z328,Z4052,(R Z7700 u95 95),Z328⟩,⟨Z1119,(R Z4937 u90 90),Z1119,Z1119⟩,⟨(R u106 Z2164 106),Z6036,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2943 121),(R Z6983 u95 95),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4257 u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1393 u95 95),(R Z5131 u112 112),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2284 106),(R Z6416 u95 95),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7124,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨Z711,Z4490,Z711,Z711⟩,⟨(R u1 Z1663 1),(R Z5328 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2465,Z6753,Z2465,Z2465⟩,⟨Z3548,(R Z7295 u88 88),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3861,Z7499,(R u68 Z165 68)⟩,⟨Z969,(R Z4799 u78 78),Z969,Z969⟩,⟨Z1966,(R Z5688 u112 112),Z1966,Z1966⟩,⟨(R u53 Z2760 53),Z6878,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4128 u90 90),(R Z7738 u95 95),(R u68 Z373 68)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),(R Z4995 u112 112),(R (R (R Z1177 u88 88) u95 95) u119 119),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨(R u106 Z2184 106),Z6156,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u63 (R u57 Z3000 57) 63),Z7042,(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨Z595,(R Z4294 u90 90),Z595,Z595⟩,⟨(R Z1444 u90 90),Z5181,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2334,(R Z6584 u95 95),Z2334,Z2334⟩,⟨Z3372,Z7159,Z3372,Z3372⟩⟩,⟨⟨Z729,Z4626,Z729,Z729⟩,⟨Z1765,(R Z5391 u90 90),Z1765,Z1765⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6774,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3589,(R (R Z7334 u88 88) u95 95),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7367 u95 95),(R u1 Z18 1)⟩,⟨(R Z783 u32 32),Z4686,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1838 4),(R Z5474 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2647,Z6800,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z214 65),(R Z3980 u78 78),(R Z7573 u88 88),(R u65 Z214 65)⟩,⟨(R u53 Z1027 53),(R Z4877 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R u103 Z2027 103) u119 119),(R Z5820 u112 112),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u120 (R (R Z2908 u88 88) u119 119) 120),Z6917,(R u120 (R (R Z2908 u88 88) u119 119) 120),(R u120 (R (R Z2908 u88 88) u119 119) 120)⟩⟩,⟨⟨Z461,Z4167,Z7837,Z461⟩,⟨Z1300,Z5071,Z1300,Z1300⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨Z3086,Z7071,Z3086,Z3086⟩⟩,⟨⟨Z653,Z4364,Z653,Z653⟩,⟨Z1509,Z5229,Z1509,Z1509⟩,⟨(R u106 Z2391 106),Z6716,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3443,Z7197,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3756,(R Z7428 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨Z882,(R Z4753 u78 78),Z882,Z882⟩,⟨(R u117 Z1905 117),Z5529,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2705 120),(R Z6826 u88 88),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨Z302,(R (R Z4024 u78 78) u112 112),(R Z7640 u88 88),Z302⟩,⟨Z1087,Z4912,Z1087,Z1087⟩,⟨(R u57 Z2100 57),Z5966,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),Z6942,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z532,(R Z4226 u112 112),Z532,Z532⟩,⟨Z1367,Z5097,Z1367,Z1367⟩,⟨Z2247,Z6350,Z2247,Z2247⟩,⟨Z3158,(R Z7098 u95 95),Z3158,Z3158⟩⟩,⟨⟨Z669,Z4404,Z669,Z669⟩,⟨(R u63 Z1569 63),(R Z5296 u112 112),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u103 Z2445 103),Z6738,(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3500,Z7254,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3806,Z7462,(R u4 Z147 4)⟩,⟨Z941,(R (R Z4777 u78 78) u112 112),Z941,Z941⟩,⟨Z1946,Z5574,Z1946,Z1946⟩,⟨(R u117 Z2738 117),(R Z6852 u95 95),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4090,Z7713,(R u4 Z340 4)⟩,⟨(R Z1125 u88 88),(R Z4950 u90 90),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u106 Z2171 106),Z6044,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2948 57),Z6998,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4266 u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1398,Z5157,Z1398,Z1398⟩,⟨Z2302,(R Z6462 u88 88),Z2302,Z2302⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7133,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z715,Z4508,Z715,Z715⟩,⟨(R u65 Z1700 65),(R Z5335 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2469,Z6759,Z2469,Z2469⟩,⟨Z3568,Z7300,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3874,(R Z7506 u88 88),(R u68 Z169 68)⟩,⟨(R u4 Z978 4),(R Z4811 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,Z5699,Z1970,Z1970⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6888,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4134,(R Z7778 u95 95),(R u1 Z389 1)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z5022 u112 112),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u106 Z2188 106),Z6174,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7050,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨Z609,(R Z4306 u90 90),Z609,Z609⟩,⟨(R Z1470 u61 61),(R Z5193 u90 90),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2345,Z6602,Z2345,Z2345⟩,⟨Z3378,Z7167,Z3378,Z3378⟩⟩,⟨⟨Z736,Z4642,Z736,Z736⟩,⟨Z1799,(R (R Z5397 u90 90) u112 112),Z1799,Z1799⟩,⟨Z2581,Z6779,Z2581,Z2581⟩,⟨Z3595,Z7343,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7384,(R u65 Z23 65)⟩,⟨Z811,Z4704,Z811,Z811⟩,⟨(R u68 Z1854 68),Z5486,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2665 u119 119),Z6808,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z228,(R (R Z3988 u78 78) u90 90),(R Z7579 u95 95),Z228⟩,⟨(R u117 Z1053 117),(R (R Z4884 u78 78) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z2052 u39 39),Z5826,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2914 57),Z6922,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4178,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1310,(R Z5079 u90 90),Z1310,Z1310⟩,⟨Z2228,Z6298,Z2228,Z2228⟩,⟨Z3093,Z7076,Z3093,Z3093⟩⟩,⟨⟨Z657,Z4385,Z657,Z657⟩,⟨Z1519,(R Z5251 u112 112),Z1519,Z1519⟩,⟨(R u63 Z2404 63),Z6721,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3455,Z7212,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3776,(R Z7444 u95 95),(R u68 (R u65 Z62 65) 68)⟩,⟨Z890,(R Z4760 u78 78),Z890,Z890⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5554,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2716,Z6833,Z2716,Z2716⟩⟩,⟨⟨Z309,(R Z4030 u78 78),(R Z7648 u88 88),Z309⟩,⟨Z1097,Z4918,Z1097,Z1097⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5990,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2935 121),Z6956,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z541,Z4232,Z541,Z541⟩,⟨Z1376,Z5107,Z1376,Z1376⟩,⟨(R Z2265 u42 42),(R Z6368 u95 95),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨Z3204,(R Z7108 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z676,Z4416,Z676,Z676⟩,⟨(R u63 Z1573 63),Z5310,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨(R u64 Z2457 64),Z6743,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3530,(R Z7262 u95 95),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3830,Z7475,(R u4 Z157 4)⟩,⟨Z952,(R Z4782 u78 78),Z952,Z952⟩,⟨Z1952,Z5584,Z1952,Z1952⟩,⟨(R u117 Z2747 117),Z6859,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4096 u112 112),Z7719,(R u4 Z347 4)⟩,⟨Z1129,Z4958,Z1129,Z1129⟩,⟨(R u106 Z2176 106),Z6092,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2955 57),(R Z7004 u95 95),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4281 u90 90),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),(R Z5165 u112 112),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2319 u61 61),Z6520,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3331,(R Z7140 u95 95),Z3331,Z3331⟩⟩,⟨⟨Z719,Z4598,Z719,Z719⟩,⟨Z1724,(R (R Z5356 u90 90) u112 112),Z1724,Z1724⟩,⟨(R u64 Z2473 64),Z6765,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3577,Z7304,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3878,(R Z7522 u95 95),(R u68 Z173 68)⟩,⟨(R u4 Z986 4),(R Z4823 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1975,Z5790,Z1975,Z1975⟩,⟨(R u117 Z2784 117),Z6898,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4144,(R Z7784 u95 95),(R u65 Z418 65)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5034,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2196,Z6202,Z2196,Z2196⟩,⟨(R u57 Z3015 57),Z7057,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z637,Z4322,Z637,Z637⟩,⟨Z1479,(R Z5202 u90 90),Z1479,Z1479⟩,⟨Z2350,Z6618,Z2350,Z2350⟩,⟨Z3386,Z7177,Z3386,Z3386⟩⟩,⟨⟨Z744,(R Z4654 u112 112),Z744,Z744⟩,⟨(R u103 Z1808 103),(R Z5406 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2599,Z6783,Z2599,Z2599⟩,⟨Z3632,(R Z7353 u95 95),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3732,Z7392,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),(R Z4734 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1863 68),(R Z5492 u112 112),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2693 120),Z6815,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z251,(R Z3996 u78 78),(R Z7598 u95 95),Z251⟩,⟨(R u117 Z1062 117),(R Z4891 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u120 (R u103 Z2059 103) 120),(R Z5841 u112 112),(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u57 Z2920 57),Z6928,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z515,Z4184,Z515,Z515⟩,⟨Z1344,(R Z5085 u90 90),Z1344,Z1344⟩,⟨Z2235,(R Z6316 u95 95),Z2235,Z2235⟩,⟨(R Z3100 u128 128),Z7080,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z661,Z4390,Z661,Z661⟩,⟨Z1535,(R Z5278 u112 112),Z1535,Z1535⟩,⟨(R u63 Z2411 63),Z6728,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3467,(R Z7234 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3783,Z7450,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z914 u90 90),(R Z4765 u78 78),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1926,Z5561,Z1926,Z1926⟩,⟨(R u53 Z2725 53),(R Z6839 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z321,(R Z4041 u78 78),(R (R Z7656 u88 88) u95 95),Z321⟩,⟨Z1102,Z4923,Z1102,Z1102⟩,⟨(R u121 Z2125 121),Z6014,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z6968,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z546,Z4246,Z546,Z546⟩,⟨(R Z1389 u95 95),Z5112,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u106 Z2270 106),(R Z6404 u88 88),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3208 u128 128),(R Z7114 u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z707,(R Z4486 u112 112),Z707,Z707⟩,⟨(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R Z5319 u90 90),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u95 95) 96) u128 128)⟩,⟨Z2461,Z6749,Z2461,Z2461⟩,⟨Z3539,Z7280,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3839,Z7481,(R u68 Z161 68)⟩,⟨Z964,(R (R Z4793 u78 78) u90 90),Z964,Z964⟩,⟨Z1961,(R Z5680 u112 112),Z1961,Z1961⟩,⟨(R u117 Z2751 117),Z6869,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4122,Z7728,(R u68 Z361 68)⟩,⟨Z1137,Z4971,Z1137,Z1137⟩,⟨(R u106 Z2180 106),Z6126,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 Z2977 121),Z7028,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4288 u90 90) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1429,(R Z5172 u112 112),Z1429,Z1429⟩,⟨Z2323,Z6556,Z2323,Z2323⟩,⟨Z3352,Z7145,Z3352,Z3352⟩⟩,⟨⟨Z723,Z4614,Z723,Z723⟩,⟨(R u106 Z1746 106),(R (R Z5383 u90 90) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6769,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3582,(R Z7311 u95 95),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3882,(R Z7535 u95 95),(R u1 Z180 1)⟩,⟨(R u68 Z999 68),(R Z4843 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2008 103),(R Z5797 u112 112),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2788 117),(R Z6905 u88 88),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4158,(R Z7791 u95 95),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5040 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6222,Z2207,Z2207⟩,⟨(R u121 Z3039 121),Z7062,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z641,(R Z4342 u112 112),Z641,Z641⟩,⟨(R Z1497 u95 95),(R Z5215 u112 112),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2357,Z6646,Z2357,Z2357⟩,⟨Z3417,Z7183,Z3417,Z3417⟩⟩,⟨⟨(R Z755 u95 95),(R Z4663 u112 112),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u4 Z1825 4),Z5423,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2607,Z6787,Z2607,Z2607⟩,⟨Z3647,Z7357,Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3677,(R Z7364 u95 95),(R u1 Z13 1)⟩,⟨Z760,Z4676,Z760,Z760⟩,⟨(R u4 Z1834 4),Z5429,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2634,Z6793,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z208 65),(R Z3976 u78 78),Z7561,(R u65 Z208 65)⟩,⟨(R u68 Z1016 68),(R Z4873 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2021 103),Z5814,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2897 120),Z6912,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z440,(R Z4164 u112 112),Z7823,Z440⟩,⟨(R u121 Z1280 121),Z5059,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2219,Z6254,Z2219,Z2219⟩,⟨(R u64 Z3070 64),Z7068,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z648 u78 78),Z4352,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1506,Z5226,Z1506,Z1506⟩,⟨Z2368,Z6702,Z2368,Z2368⟩,⟨Z3427,Z7192,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R Z7414 u95 95),(R u65 Z32 65)⟩,⟨Z859,(R Z4748 u78 78),Z859,Z859⟩,⟨(R u53 Z1891 53),(R Z5525 u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2699 120),(R Z6823 u88 88),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4017 u78 78),(R (R Z7634 u88 88) u95 95),(R Z279 u78 78)⟩,⟨Z1070,Z4906,Z1070,Z1070⟩,⟨(R u120 Z2072 120),Z5860,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2928 57),(R Z6937 u95 95),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z526,Z4206,Z526,Z526⟩,⟨Z1358,Z5094,Z1358,Z1358⟩,⟨Z2240,Z6338,Z2240,Z2240⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7087,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z666,Z4397,Z666,Z666⟩,⟨(R u63 Z1566 63),(R Z5292 u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u103 Z2438 103),Z6735,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3491,Z7244,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R Z7457 u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z935,(R Z4772 u78 78),Z935,Z935⟩,⟨Z1937,(R Z5569 u112 112),Z1937,Z1937⟩,⟨(R u53 Z2732 53),(R Z6848 u95 95),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z4064,(R Z7701 u95 95),Z334⟩,⟨Z1120,(R Z4943 u90 90),Z1120,Z1120⟩,⟨(R u106 Z2166 106),Z6038,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2944 121),Z6988,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4258 u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,Z5132,Z1394,Z1394⟩,⟨(R Z2293 u112 112),Z6418,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7128 u95 95),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z712,Z4502,Z712,Z712⟩,⟨(R u1 Z1677 1),(R Z5332 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u64 Z2466 64),Z6754,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3550,Z7296,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3866,(R Z7501 u88 88),(R u68 Z166 68)⟩,⟨Z970,(R Z4805 u78 78),Z970,Z970⟩,⟨Z1967,(R Z5690 u112 112),Z1967,Z1967⟩,⟨(R u53 Z2761 53),Z6884,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4130,(R Z7739 u95 95),(R u68 Z378 68)⟩,⟨(R (R Z1178 u88 88) u119 119),Z4999,(R (R Z1178 u88 88) u119 119),(R (R Z1178 u88 88) u119 119)⟩,⟨(R u106 Z2185 106),Z6158,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3001 57),Z7043,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z599,(R Z4296 u90 90),Z599,Z599⟩,⟨Z1447,Z5184,Z1447,Z1447⟩,⟨Z2336,(R Z6586 u95 95),Z2336,Z2336⟩,⟨Z3373,Z7163,Z3373,Z3373⟩⟩,⟨⟨Z732,Z4628,Z732,Z732⟩,⟨(R Z1787 u39 39),(R Z5392 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6775,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3591,(R Z7338 u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3692,(R Z7368 u95 95),(R u65 Z20 65)⟩,⟨(R u96 Z790 96),Z4688,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u68 Z1848 68),Z5476,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2649,Z6801,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),(R Z3984 u78 78),(R Z7574 u88 88),(R u65 Z218 65)⟩,⟨(R u53 Z1032 53),(R Z4880 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u103 Z2028 103) u119 119),(R Z5821 u112 112),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),Z6919,(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z462 u42 42),Z4168,Z7843,(R Z462 u42 42)⟩,⟨Z1302,(R Z5073 u90 90),Z1302,Z1302⟩,⟨Z2223,Z6278,Z2223,Z2223⟩,⟨Z3087,Z7072,Z3087,Z3087⟩⟩,⟨⟨Z654,Z4373,Z654,Z654⟩,⟨Z1510,Z5232,Z1510,Z1510⟩,⟨(R (R Z2398 u78 78) u112 112),Z6717,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨Z3445,Z7198,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3761,(R Z7430 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨Z885,(R Z4754 u78 78),Z885,Z885⟩,⟨(R u117 Z1907 117),Z5530,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2706,Z6829,Z2706,Z2706⟩⟩,⟨⟨(R Z303 u39 39),(R Z4025 u78 78),(R Z7641 u88 88),(R Z303 u39 39)⟩,⟨Z1088,Z4913,Z1088,Z1088⟩,⟨(R u57 Z2102 57),Z5968,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),Z6943,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z535,(R Z4228 u112 112),Z535,Z535⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2250,Z6358,Z2250,Z2250⟩,⟨(R u64 Z3174 64),Z7099,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z670,Z4410,Z670,Z670⟩,⟨Z1570,Z5300,Z1570,Z1570⟩,⟨(R (R Z2450 u112 112) u127 127),(R Z6739 u95 95),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,⟨Z3501,(R Z7259 u95 95),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3808,Z7464,(R u4 Z151 4)⟩,⟨Z945,(R Z4778 u78 78),Z945,Z945⟩,⟨Z1948,Z5575,Z1948,Z1948⟩,⟨(R u117 Z2739 117),(R Z6853 u95 95),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4093 u112 112),Z7714,(R u4 Z341 4)⟩,⟨(R Z1126 u88 88),Z4952,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2173 106),Z6052,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z2950 57),(R Z7001 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4268 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1415 u32 32),(R Z5158 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2306,(R Z6482 u88 88),Z2306,Z2306⟩,⟨Z3317,Z7134,Z3317,Z3317⟩⟩,⟨⟨Z716,Z4590,Z716,Z716⟩,⟨Z1706,(R Z5337 u90 90),Z1706,Z1706⟩,⟨(R u64 Z2470 64),Z6760,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3570,Z7301,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3875,(R Z7508 u88 88),(R u68 Z170 68)⟩,⟨(R u4 Z980 4),(R Z4818 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z5700,Z1971,Z1971⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6891,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u1 Z392 1),Z4136,(R Z7779 u95 95),(R u1 Z392 1)⟩,⟨(R Z1203 u32 32),Z5027,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2189,Z6176,Z2189,Z2189⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7053,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨Z615,(R Z4308 u90 90),Z615,Z615⟩,⟨(R Z1471 u61 61),(R Z5194 u90 90),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2346,Z6606,Z2346,Z2346⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩,⟨⟨Z738,Z4644,Z738,Z738⟩,⟨(R u103 Z1802 103),(R (R Z5398 u90 90) u112 112),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2582,Z6780,Z2582,Z2582⟩,⟨Z3596,(R Z7344 u95 95),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3725,Z7385,(R u65 Z24 65)⟩,⟨(R u1 Z814 1),Z4722,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1857 68),(R Z5488 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2666,(R Z6809 u95 95),Z2666,Z2666⟩⟩,⟨⟨Z248,(R Z3992 u78 78),Z7586,Z248⟩,⟨(R u117 Z1056 117),(R (R Z4886 u78 78) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2053 u39 39) u56 56),Z5835,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2916 57),(R Z6923 u95 95),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z493,Z4180,Z493,Z493⟩,⟨Z1311,(R Z5080 u90 90),Z1311,Z1311⟩,⟨Z2230,Z6310,Z2230,Z2230⟩,⟨Z3094,Z7077,Z3094,Z3094⟩⟩,⟨⟨Z658,Z4386,Z658,Z658⟩,⟨Z1520,Z5255,Z1520,Z1520⟩,⟨Z2405,(R Z6722 u95 95),Z2405,Z2405⟩,⟨Z3456,Z7223,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3778,Z7447,(R u68 (R u65 Z63 65) 68)⟩,⟨Z903,(R (R Z4761 u78 78) u112 112),Z903,Z903⟩,⟨(R u117 Z1914 117),Z5556,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2721 53),Z6834,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z315,(R Z4032 u78 78),(R Z7649 u88 88),Z315⟩,⟨Z1098,Z4919,Z1098,Z1098⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5993 u95 95),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2936 121),Z6961,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z543,Z4236,Z543,Z543⟩,⟨Z1377,(R Z5108 u112 112),Z1377,Z1377⟩,⟨(R Z2266 u42 42),Z6370,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3205 u128 128),(R (R Z7109 u88 88) u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z677,Z4478,Z677,Z677⟩,⟨(R u96 Z1644 96),(R Z5313 u90 90),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2458,Z6744,Z2458,Z2458⟩,⟨Z3531,Z7269,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3833,Z7476,(R u4 Z158 4)⟩,⟨Z954,(R (R Z4785 u78 78) u90 90),Z954,Z954⟩,⟨Z1954,(R Z5673 u112 112),Z1954,Z1954⟩,⟨(R u117 Z2748 117),Z6864,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4112,Z7723,(R u4 Z351 4)⟩,⟨Z1132,(R Z4959 u112 112),Z1132,Z1132⟩,⟨(R u106 Z2177 106),Z6106,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2973 121),(R Z7005 u95 95),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4282 u90 90),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1425 96),Z5166,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R Z2320 u61 61),Z6538,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3337,(R Z7141 u95 95),Z3337,Z3337⟩⟩,⟨⟨Z720,Z4600,Z720,Z720⟩,⟨(R Z1734 u42 42),(R Z5358 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2474 64),Z6766,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3578,Z7305,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3879,Z7525,(R u68 Z174 68)⟩,⟨(R u4 Z987 4),(R Z4824 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z2004 103),Z5793,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 Z2785 117),Z6901,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4154,(R Z7787 u95 95),(R u65 Z421 65)⟩,⟨Z1235,(R Z5036 u112 112),Z1235,Z1235⟩,⟨Z2198,Z6206,Z2198,Z2198⟩,⟨(R u121 Z3027 121),Z7058,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z638,Z4334,Z638,Z638⟩,⟨Z1481,Z5208,Z1481,Z1481⟩,⟨Z2351,Z6622,Z2351,Z2351⟩,⟨Z3412,Z7178,Z3412,Z3412⟩⟩,⟨⟨Z746,(R Z4656 u112 112),Z746,Z746⟩,⟨Z1815,(R Z5410 u90 90),Z1815,Z1815⟩,⟨Z2601,(R Z6784 u95 95),Z2601,Z2601⟩,⟨Z3633,Z7354,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7398,(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z4736 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1864 68),Z5496,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2694,(R Z6818 u88 88),Z2694,Z2694⟩⟩,⟨⟨Z254,(R Z4001 u78 78),(R Z7600 u95 95),Z254⟩,⟨(R u117 Z1064 117),(R Z4892 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2060 103),(R Z5844 u112 112),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2921 57),Z6929,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,(R Z4190 u90 90),Z517,Z517⟩,⟨Z1346,(R Z5086 u90 90),Z1346,Z1346⟩,⟨Z2236,Z6318,Z2236,Z2236⟩,⟨(R Z3101 u128 128),Z7082,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z662,Z4392,Z662,Z662⟩,⟨(R u96 Z1541 96),Z5283,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u63 Z2413 63),Z6731,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3471,(R Z7235 u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3784,(R Z7453 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z915 u90 90),(R Z4766 u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1929,Z5563,Z1929,Z1929⟩,⟨(R u53 Z2726 53),Z6842,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u103 Z322 103),(R Z4042 u78 78),(R (R Z7657 u88 88) u95 95),(R u103 Z322 103)⟩,⟨Z1107,(R Z4930 u112 112),Z1107,Z1107⟩,⟨(R u121 Z2126 121),Z6016,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),(R (R Z6973 u88 88) u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4248,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1390 u95 95),Z5113,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u106 Z2271 106),Z6408,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7115 u88 88),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z708,(R Z4487 u112 112),Z708,Z708⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R Z5320 u90 90) u112 112),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u64 Z2462 64),Z6750,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3545,Z7287,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3840,Z7483,(R u68 Z162 68)⟩,⟨Z966,(R (R Z4794 u78 78) u90 90),Z966,Z966⟩,⟨Z1963,Z5684,Z1963,Z1963⟩,⟨(R (R u117 Z2752 117) u119 119),Z6870,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R u68 Z365 68),Z4124,(R Z7733 u95 95),(R u68 Z365 68)⟩,⟨Z1146,(R Z4972 u112 112),Z1146,Z1146⟩,⟨(R u106 Z2181 106),Z6130,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z7031,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4289 u90 90),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1430,(R Z5175 u112 112),Z1430,Z1430⟩,⟨Z2325,Z6560,Z2325,Z2325⟩,⟨Z3353,Z7150,Z3353,Z3353⟩⟩,⟨⟨Z724,(R Z4622 u112 112),Z724,Z724⟩,⟨Z1750,(R Z5385 u90 90),Z1750,Z1750⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6770 u95 95),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3583,(R Z7323 u95 95),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3883,(R Z7536 u95 95),(R u1 Z186 1)⟩,⟨(R u68 Z1004 68),(R Z4846 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2010 103),(R Z5799 u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2789 117),Z6907,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4160,(R Z7792 u95 95),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),Z5045,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2210,Z6224,Z2210,Z2210⟩,⟨(R u121 Z3040 121),Z7063,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z644,(R Z4344 u112 112),Z644,Z644⟩,⟨Z1498,Z5216,Z1498,Z1498⟩,⟨Z2358,Z6666,Z2358,Z2358⟩,⟨Z3418,Z7184,Z3418,Z3418⟩⟩,⟨⟨(R Z756 u95 95),(R Z4664 u112 112),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R u4 Z1827 4),(R Z5424 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2608,Z6788,Z2608,Z2608⟩,⟨Z3651,Z7358,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R Z7365 u95 95),(R u1 Z14 1)⟩,⟨Z762,Z4682,Z762,Z762⟩,⟨(R u4 Z1836 4),(R Z5447 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2635,Z6796,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z212 65),(R Z3977 u78 78),(R Z7567 u88 88),(R u65 Z212 65)⟩,⟨(R Z1018 u88 88),(R Z4874 u78 78),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R (R u103 Z2024 103) u119 119),(R Z5817 u112 112),(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z6913,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨Z446,Z4165,Z7833,Z446⟩,⟨(R Z1282 u90 90),(R Z5066 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2220,Z6256,Z2220,Z2220⟩,⟨(R u64 Z3071 64),Z7069,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z649 u78 78),Z4361,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1507,Z5227,Z1507,Z1507⟩,⟨(R u106 Z2379 106),Z6713,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3428,(R Z7193 u95 95),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7419,(R u65 Z33 65)⟩,⟨Z864,(R Z4749 u78 78),Z864,Z864⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5526,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u120 Z2703 120),(R Z6824 u88 88),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4018 u78 78),(R Z7637 u88 88),(R Z280 u78 78)⟩,⟨Z1076,Z4907,Z1076,Z1076⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨(R (R u57 Z2929 57) u61 61),Z6940,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z529,Z4218,Z529,Z529⟩,⟨Z1363,(R Z5095 u112 112),Z1363,Z1363⟩,⟨Z2241,Z6340,Z2241,Z2241⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7091,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z667,Z4398,Z667,Z667⟩,⟨Z1567,(R Z5293 u112 112),Z1567,Z1567⟩,⟨Z2440,(R Z6736 u88 88),Z2440,Z2440⟩,⟨Z3493,Z7245,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R Z7458 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z938,(R Z4775 u78 78),Z938,Z938⟩,⟨Z1939,(R Z5570 u112 112),Z1939,Z1939⟩,⟨(R u53 Z2735 53),(R Z6850 u95 95),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4068,(R Z7702 u95 95),(R u4 Z335 4)⟩,⟨Z1122,(R (R Z4945 u90 90) u112 112),Z1122,Z1122⟩,⟨(R u106 Z2167 106),Z6040,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2945 121),Z6989,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4260 u90 90),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,Z5133,Z1396,Z1396⟩,⟨Z2295,(R Z6454 u88 88),Z2295,Z2295⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7131,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨Z713,Z4505,Z713,Z713⟩,⟨(R u65 Z1689 65),(R (R Z5333 u90 90) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2467,(R Z6755 u95 95),Z2467,Z2467⟩,⟨Z3563,Z7297,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3868,(R Z7502 u88 88),(R u68 Z167 68)⟩,⟨(R u4 Z973 4),(R (R Z4806 u78 78) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1968,(R Z5691 u112 112),Z1968,Z1968⟩,⟨(R u53 Z2762 53),Z6885,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z384 u88 88),Z4132,Z7754,(R Z384 u88 88)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z5000,(R (R (R Z1179 u88 88) u95 95) u119 119),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R u106 Z2186 106),Z6170,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3003 57),(R Z7044 u95 95),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z602,(R Z4302 u90 90),Z602,Z602⟩,⟨Z1459,Z5185,Z1459,Z1459⟩,⟨Z2342,(R Z6588 u95 95),Z2342,Z2342⟩,⟨Z3375,Z7164,Z3375,Z3375⟩⟩,⟨⟨Z733,Z4638,Z733,Z733⟩,⟨(R Z1788 u39 39),(R Z5394 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2560,Z6776,Z2560,Z2560⟩,⟨Z3593,(R Z7339 u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7373,(R u65 Z21 65)⟩,⟨(R u96 Z792 96),Z4700,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u68 Z1851 68),Z5479,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2660 u119 119),Z6802,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z3986 u78 78) u90 90),(R Z7575 u88 88),(R u65 Z219 65)⟩,⟨(R u53 Z1038 53),(R Z4881 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u103 Z2029 103) u119 119),Z5823,(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R Z6920 u88 88),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u119 119) 120) u128 128)⟩⟩,⟨⟨(R Z464 u42 42),Z4170,Z7849,(R Z464 u42 42)⟩,⟨Z1305,(R Z5074 u90 90),Z1305,Z1305⟩,⟨Z2224,Z6280,Z2224,Z2224⟩,⟨Z3088,(R Z7073 u95 95),Z3088,Z3088⟩⟩,⟨⟨Z655,Z4374,Z655,Z655⟩,⟨Z1517,Z5233,Z1517,Z1517⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,⟨Z3451,Z7199,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3763,(R Z7435 u95 95),(R u4 (R u1 Z38 1) 4)⟩,⟨Z887,(R Z4756 u78 78),Z887,Z887⟩,⟨(R u117 (R u103 Z1909 103) 117),Z5551,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u120 Z2709 120),(R Z6830 u95 95),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4026 u78 78),(R (R Z7643 u88 88) u95 95),(R Z304 u39 39)⟩,⟨Z1090,(R Z4914 u112 112),Z1090,Z1090⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5970,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2933 121),Z6949,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z538,Z4229,Z538,Z538⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨(R Z2263 u42 42),Z6362,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3183 u61 61),Z7103,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z671,Z4412,Z671,Z671⟩,⟨(R u63 Z1571 63),Z5301,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2455,Z6741,Z2455,Z2455⟩,⟨Z3503,(R Z7260 u95 95),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3809,Z7470,(R u4 Z154 4)⟩,⟨Z948,(R Z4779 u78 78),Z948,Z948⟩,⟨Z1949,Z5578,Z1949,Z1949⟩,⟨(R u117 Z2740 117),(R Z6854 u95 95),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4094 u112 112),Z7715,(R u4 Z345 4)⟩,⟨Z1127,Z4954,Z1127,Z1127⟩,⟨(R u106 Z2174 106),(R Z6068 u95 95),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z2951 57),(R Z7002 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4278 u90 90),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1418,Z5162,Z1418,Z1418⟩,⟨(R Z2316 u61 61),Z6494,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3319,(R Z7137 u95 95),Z3319,Z3319⟩⟩,⟨⟨Z717,(R Z4594 u112 112),Z717,Z717⟩,⟨Z1712,(R Z5338 u90 90),Z1712,Z1712⟩,⟨(R u64 Z2471 64),Z6761,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3574,Z7302,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3876,(R Z7509 u88 88),(R u68 Z171 68)⟩,⟨(R u4 Z982 4),(R (R Z4819 u78 78) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1973,Z5705,Z1973,Z1973⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6892 u95 95),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u1 Z398 1),Z4142,(R Z7782 u95 95),(R u1 Z398 1)⟩,⟨(R Z1205 u56 56),(R Z5029 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2190,Z6184,Z2190,Z2190⟩,⟨(R u57 Z3013 57),Z7055,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z621,Z4314,Z621,Z621⟩,⟨(R Z1472 u61 61),(R Z5199 u90 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2347,Z6610,Z2347,Z2347⟩,⟨Z3384,Z7175,Z3384,Z3384⟩⟩,⟨⟨Z740,(R Z4650 u112 112),Z740,Z740⟩,⟨(R u103 Z1803 103),(R (R Z5400 u90 90) u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2585,(R Z6781 u88 88),Z2585,Z2585⟩,⟨Z3613,Z7349,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,Z7388,(R u65 Z25 65)⟩,⟨Z833,Z4724,Z833,Z833⟩,⟨(R u68 Z1860 68),(R Z5489 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2668,Z6813,Z2668,Z2668⟩⟩,⟨⟨Z249,(R Z3993 u78 78),(R Z7588 u95 95),Z249⟩,⟨(R u117 Z1058 117),(R (R Z4887 u78 78) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z5838 u112 112),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u57 Z2917 57),Z6926,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z512,Z4181,Z512,Z512⟩,⟨Z1313,(R (R Z5081 u90 90) u112 112),Z1313,Z1313⟩,⟨Z2233,Z6312,Z2233,Z2233⟩,⟨Z3098,Z7078,Z3098,Z3098⟩⟩,⟨⟨Z659,Z4388,Z659,Z659⟩,⟨(R u96 Z1528 96),Z5256,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u63 Z2407 63),Z6726,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3462,Z7224,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3780,Z7448,(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z911 u90 90),(R Z4762 u78 78),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u117 Z1917 117),Z5557,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2722 53),Z6835,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4038 u78 78),(R (R Z7654 u88 88) u95 95),(R u103 Z316 103)⟩,⟨Z1100,(R Z4921 u90 90),Z1100,Z1100⟩,⟨(R u121 Z2121 121),Z5998,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z6964,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z544,Z4242,Z544,Z544⟩,⟨Z1381,Z5109,Z1381,Z1381⟩,⟨Z2267,Z6388,Z2267,Z2267⟩,⟨(R Z3206 u128 128),(R Z7112 u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z705,Z4481,Z705,Z705⟩,⟨(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R Z5315 u90 90),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u95 95) 96) u128 128)⟩,⟨Z2459,Z6745,Z2459,Z2459⟩,⟨Z3533,Z7274,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3835,Z7479,(R u68 Z159 68)⟩,⟨Z958,(R (R Z4791 u78 78) u90 90),Z958,Z958⟩,⟨Z1957,Z5677,Z1957,Z1957⟩,⟨(R u117 Z2749 117),Z6865,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4114,Z7724,(R u4 Z352 4)⟩,⟨Z1134,Z4964,Z1134,Z1134⟩,⟨(R u106 Z2178 106),Z6110,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u121 Z2974 121),(R Z7006 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4284 u90 90),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1426 96),Z5169,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2321 u61 61),Z6550,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3341,(R Z7142 u95 95),Z3341,Z3341⟩⟩,⟨⟨Z721,Z4604,Z721,Z721⟩,⟨(R u106 Z1743 106),(R Z5360 u90 90),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2476,(R Z6767 u88 88),Z2476,Z2476⟩,⟨Z3579,Z7309,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z175,Z3880,Z7527,Z175⟩,⟨(R u4 Z989 4),(R Z4841 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2005 103),Z5794,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2786 117),Z6902,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4156,(R Z7788 u95 95),(R u65 Z422 65)⟩,⟨(R u57 Z1239 57),(R Z5037 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z6214,Z2200,Z2200⟩,⟨(R u121 Z3028 121),(R Z7059 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z639,Z4338,Z639,Z639⟩,⟨(R Z1495 u95 95),Z5210,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2352,Z6634,Z2352,Z2352⟩,⟨Z3413,(R Z7179 u95 95),Z3413,Z3413⟩⟩,⟨⟨(R Z752 u95 95),(R Z4661 u112 112),(R Z752 u95 95),(R Z752 u95 95)⟩,⟨Z1818,(R Z5415 u90 90),Z1818,Z1818⟩,⟨Z2602,Z6785,Z2602,Z2602⟩,⟨Z3642,Z7355,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7402 u95 95),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),(R Z4742 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z5497,Z1871,Z1871⟩,⟨Z2696,(R Z6819 u88 88),Z2696,Z2696⟩⟩,⟨⟨(R Z275 u78 78),(R Z4002 u78 78),(R Z7601 u95 95),(R Z275 u78 78)⟩,⟨(R u117 Z1065 117),(R Z4895 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u120 (R u103 Z2062 103) 120),(R Z5845 u112 112),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u57 Z2922 57),Z6933,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z518,Z4196,Z518,Z518⟩,⟨Z1347,Z5088,Z1347,Z1347⟩,⟨Z2237,Z6322,Z2237,Z2237⟩,⟨Z3102,(R Z7083 u88 88),Z3102,Z3102⟩⟩,⟨⟨Z663,(R Z4393 u112 112),Z663,Z663⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5285 u112 112),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u63 Z2417 63),Z6732,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3472,(R Z7239 u95 95),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3786,(R Z7454 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z916 u90 90),(R (R Z4768 u78 78) u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1931,Z5564,Z1931,Z1931⟩,⟨(R u53 Z2728 53),Z6843,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u103 Z323 103),(R Z4043 u78 78),(R (R Z7658 u88 88) u95 95),(R u103 Z323 103)⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z6018,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),(R Z6978 u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4254 u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1391,Z5129,Z1391,Z1391⟩,⟨(R u106 Z2272 106),Z6410,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u64 (R u63 Z3219 63) 64),Z7118,(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨Z709,(R Z4488 u112 112),Z709,Z709⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),(R Z5322 u90 90),(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨Z2463,Z6751,Z2463,Z2463⟩,⟨Z3546,Z7290,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3854,Z7490,(R u68 Z163 68)⟩,⟨Z967,(R (R Z4796 u78 78) u90 90),Z967,Z967⟩,⟨Z1964,Z5685,Z1964,Z1964⟩,⟨(R u53 Z2758 53),Z6874,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4125 u90 90),(R Z7736 u95 95),(R u68 Z367 68)⟩,⟨Z1151,Z4976,Z1151,Z1151⟩,⟨(R u106 Z2182 106),Z6138,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7038,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4290 u90 90),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1438 96),(R Z5176 u112 112),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2328,(R Z6570 u95 95),Z2328,Z2328⟩,⟨Z3355,Z7154,Z3355,Z3355⟩⟩,⟨⟨Z725,(R Z4624 u112 112),Z725,Z725⟩,⟨(R u106 Z1755 106),(R Z5388 u90 90),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6772,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3585,(R Z7332 u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3884,Z7552,(R u65 Z202 65)⟩,⟨(R u68 Z1006 68),(R Z4847 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2012 103),(R Z5800 u112 112),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R Z6908 u95 95),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4161 u112 112),(R Z7794 u95 95),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),Z5049,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2212,Z6226,Z2212,Z2212⟩,⟨(R u121 Z3041 121),Z7064,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z645,Z4346,Z645,Z645⟩,⟨(R Z1499 u95 95),Z5217,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2362,Z6678,Z2362,Z2362⟩,⟨Z3422,Z7185,Z3422,Z3422⟩⟩,⟨⟨(R Z757 u95 95),(R Z4666 u112 112),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u4 Z1828 4),Z5425,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2611,Z6789,Z2611,Z2611⟩,⟨Z3671,Z7359,Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31986 ok31986)
