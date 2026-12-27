import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37755 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304157634800) (lf 6936696432321592819738) (lf 90117)) (node (lf 105014031999119) (lf 16644087928) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064422427) (lf 138552156323916) (lf 33539064422427) (lf 33539064422427)) (node (lf 134705812644037) (lf 936845486160740400) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1138699) (lf 3408175) (lf 8560172043696106668064) (lf 1138699)) (node (lf 3825541157) (lf 139646903238752) (lf 3825541157) (lf 3825541157)) (node (lf 55531042054213) (lf 112156629172300) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056363) (lf 5903597691702104670220) (lf 2056363) (lf 2056363))) (node (node (lf 1543675923) (lf 3424613) (lf 1153049059767681072) (lf 1543675923)) (node (lf 34637904994343) (lf 810742497369554988) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1144046255204073568) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9445818464107210014928) (lf 6493929531958414721038) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12550627475) (lf 94564442800135) (lf 12550627475) (lf 12550627475)) (node (lf 12550824083) (lf 139650057355316) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 1022431474689376278) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023639) (lf 7674566191972782178324) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1138823) (lf 3195149) (lf 1153025968546758682) (lf 1138823)) (node (lf 10805829777) (lf 117656670355534) (lf 10805829777) (lf 10805829777)) (node (lf 9224218816401005428890) (lf 15435874388) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9076870068535266394278) (lf 1044959920468590648) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 42334217707533) (lf 3391803) (lf 6936804524210208047140) (lf 42334217707533)) (node (lf 1400875) (lf 8486313008707584557086) (lf 1400875) (lf 1400875)) (node (lf 98531217821735768226848774) (lf 1035945568885194830) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175177933) (lf 7969669056758351577100) (lf 16175177933) (lf 16175177933))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 7969885255928744820796) (lf 83418980840614172431630340)) (node (lf 105015105904783) (lf 8412634126500250615852) (lf 105015105904783) (lf 105015105904783)) (node (lf 101553310987325458780586000) (lf 1022420478901846028) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056437) (lf 6493974567954688507918) (lf 2056437) (lf 2056437))) (node (node (lf 1319067) (lf 98961684070407) (lf 1319067) (lf 1319067)) (node (lf 134702591025317) (lf 1135006070466150452) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569883) (lf 1044959918455324698) (lf 14698569883) (lf 14698569883)) (node (lf 141303956185305) (lf 7969840197942238478356) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 1351813) (lf 3326229) (lf 6789149504627947126816) (lf 1351813)) (node (lf 88255274378863047984037892) (lf 981902375571374166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980091061) (lf 131956025983066) (lf 16980091061) (lf 16980091061)) (node (lf 108807751456828358694338600) (lf 140750105632828) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 81605370723245044590043142) (lf 3211591) (lf 7305703377987562766374) (lf 81605370723245044590043142)) (node (lf 1417261) (lf 918821190637289502) (lf 1417261) (lf 1417261)) (node (lf 7047094345) (lf 1144046255204073550) (lf 7047094345) (lf 7047094345)) (node (lf 8523735119) (lf 7010483400919983849484) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429708439) (lf 3375485) (lf 1153035866970128452) (lf 14429708439)) (node (lf 11215841098488869093392) (lf 11677630510) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698569923) (lf 1022424877082640398) (lf 14698569923) (lf 14698569923)) (node (lf 8389599349) (lf 1153018271159943182) (lf 8389599349) (lf 8389599349))) (node (node (lf 1548429) (lf 1080966174076698682) (lf 1548429) (lf 1548429)) (node (lf 12416508055) (lf 125356808634426) (lf 12416508055) (lf 12416508055)) (node (lf 8523620383) (lf 140752723378208) (lf 8523620383) (lf 8523620383)) (node (lf 2089211) (lf 7969687076654419230742) (lf 2089211) (lf 2089211)))) (node (node (node (lf 335889) (lf 3522851) (lf 7969822190140798730272) (lf 335889)) (node (lf 10846892702916925472774) (lf 1026940570734198874) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 17114325151) (lf 136354877866086) (lf 17114325151) (lf 17114325151)) (node (lf 893003) (lf 1044959921408114758) (lf 893003) (lf 893003))) (node (node (lf 5435957261) (lf 3424597) (lf 7305757426680649449520) (lf 5435957261)) (node (lf 103915728511117) (lf 8043744273325080887326) (lf 103915728511117) (lf 103915728511117)) (node (lf 12248998395249496195084) (lf 1035945568885276758) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 13577312605488510795824) (lf 7969840193544191967244) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877015) (lf 86870478929950) (lf 14563877015) (lf 14563877015)) (node (lf 1080961229026328720) (lf 95663954755630) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 135804250415303) (lf 1022424877485293588) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135043461982748852) (lf 1153040261392826382) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 34636696870927) (lf 14630838362) (lf 34636696870927) (lf 34636696870927)) (node (lf 1405154423310975000) (lf 9371927876426256826426) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1859683) (lf 1022418281623388198) (lf 1859683) (lf 1859683)) (node (lf 14093884496544902529086) (lf 1153018271696814102) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 7969714100451206758426) (lf 548871)) (node (lf 855771900802187406) (lf 16912539772) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 94905178124558541550665754) (lf 14630469710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003074085041039229124) (lf 1044959919931719728) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5033271307) (lf 3260721) (lf 1153030366995988512) (lf 5033271307)) (node (lf 7046897705) (lf 1135033558995271782) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 8855464088253328293964) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7584194661) (lf 7674485122781442850828) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403094675) (lf 3408231) (lf 7674701319752812838968) (lf 10403094675)) (node (lf 34637770711055) (lf 102266124582956) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302181903) (lf 138001326563388) (lf 5302181903) (lf 5302181903)) (node (lf 9445818464106941382832) (lf 7231799294908138962958) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14698373275) (lf 1144008872278605868) (lf 14698373275) (lf 14698373275)) (node (lf 31339638464533) (lf 98962489638964) (lf 31339638464533) (lf 31339638464533)) (node (lf 103972048137830297449857048) (lf 140754333909014) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466164280) (lf 7231862348601457147924) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1335435) (lf 3326221) (lf 1153035864151556122) (lf 1335435)) (node (lf 2885984291) (lf 8926265422) (lf 2885984291) (lf 2885984291)) (node (lf 68723570860085) (lf 17046683732) (lf 68723570860085) (lf 68723570860085)) (node (lf 62129454243941) (lf 882808887701962812) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887797121270329483268) (lf 3244349) (lf 7010609514903689986084) (lf 9887797121270329483268)) (node (lf 3959808043) (lf 112160789856286) (lf 3959808043) (lf 3959808043)) (node (lf 126457193447558) (lf 119853210615886) (lf 126457193447558) (lf 126457193447558)) (node (lf 15906676909) (lf 6051225687487578062860) (lf 15906676909) (lf 15906676909))) (node (node (lf 810731505810817156) (lf 3359091) (lf 1153035866433257532) (lf 810731505810817156)) (node (lf 7010555477762724118670) (lf 8043744281021662281772) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 132505178579089) (lf 1022431474018287628) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056439) (lf 7231844330904412749838) (lf 2056439) (lf 2056439))) (node (node (lf 12684845197) (lf 98965106982964) (lf 12684845197) (lf 12684845197)) (node (lf 6936804533563976614036) (lf 9150611980239078457396) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2072795) (lf 1022408385615937568) (lf 2072795) (lf 2072795)) (node (lf 9445854497302812360920) (lf 7674728321559367811092) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 188423) (lf 3277079) (lf 7674593220167616217120) (lf 188423)) (node (lf 125905692565667) (lf 1026938371845161046) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638576082975) (lf 15301640288) (lf 34638576082975) (lf 34638576082975)) (node (lf 136904835916005) (lf 936853182742134846) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 6420178585566483398790) (lf 3342663) (lf 1153022670817132582) (lf 6420178585566483398790)) (node (lf 33538393350157) (lf 9298077834343338311710) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107537483) (lf 126450683084884) (lf 6107537483) (lf 6107537483)) (node (lf 17114734831) (lf 7674584201973245181964) (lf 17114734831) (lf 17114734831))) (node (node (lf 2214797335) (lf 3473789) (lf 7969930297422576746566) (lf 2214797335)) (node (lf 11216124826914795094032) (lf 125356003328046) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 48933972254741) (lf 1022435872199081998) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389566565) (lf 7010609502809062080526) (lf 8389566565) (lf 8389566565))) (node (node (lf 18144022454287) (lf 13690830855) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819259543) (lf 138550948364346) (lf 12819259543) (lf 12819259543)) (node (lf 8523571279) (lf 1022418281489170468) (lf 8523571279) (lf 8523571279)) (node (lf 1711436586065756268) (lf 6493974572352735019030) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 598057) (lf 3260709) (lf 7674692299359418548256) (lf 598057)) (node (lf 10847144907794593103878) (lf 1135026961925505114) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 138554572243056) (lf 4765294659) (lf 4765294659)) (node (lf 1958125) (lf 1044959922079203408) (lf 1958125) (lf 1958125))) (node (node (lf 9731956877) (lf 3211609) (lf 1153025970023153712) (lf 9731956877)) (node (lf 130304812884133) (lf 981871586628550686) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082885) (lf 1026940568519573594) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192074417) (lf 7674728317161321299980) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416458905) (lf 1080950780913909790) (lf 12416458905) (lf 12416458905)) (node (lf 3959857203) (lf 9372026949020989390894) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 1022435872601735188) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080563215) (lf 1106016) (lf 2080563215) (lf 2080563215)) (node (lf 11511308765289616048152) (lf 9298185936127558189114) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811043) (lf 1022424878693253158) (lf 811043) (lf 811043)) (node (lf 9445881521099734106302) (lf 7674692293861860409366) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 6789194537325686030362) (lf 286739)) (node (lf 53328528793617) (lf 17046757502) (lf 53328528793617) (lf 53328528793617)) (node (lf 105016045559987) (lf 16107044942) (lf 105016045559987) (lf 105016045559987)) (node (lf 9003074083391570215076) (lf 140754334122032) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 10403029131) (lf 3473717) (lf 1153049058693939232) (lf 10403029131)) (node (lf 15637749927) (lf 94568603549726) (lf 15637749927) (lf 15637749927)) (node (lf 125357547602052) (lf 9150621000632472748108) (lf 125357547602052) (lf 125357547602052)) (node (lf 8389501029) (lf 6051198665889813790732) (lf 8389501029) (lf 8389501029))) (node (node (lf 12013723795) (lf 3309929) (lf 1153035866164822072) (lf 12013723795)) (node (lf 105015240155307) (lf 117659287601196) (lf 105015240155307) (lf 105015240155307)) (node (lf 53331750412365) (lf 1022399588180606988) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 6051225688587089690638) (lf 958515) (lf 958515))) (node (node (lf 120407194820747) (lf 95666572099630) (lf 120407194820747) (lf 120407194820747)) (node (lf 93091568025198314593337364) (lf 8412679166894570913844) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 136354006220952) (lf 1022408385213284378) (lf 136354006220952) (lf 136354006220952)) (node (lf 141303956299961) (lf 6936768486617095995412) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1597603) (lf 3260687) (lf 6789140497428692369440) (lf 1597603)) (node (lf 12013838499) (lf 139647037456462) (lf 12013838499) (lf 12013838499)) (node (lf 11658900734477227950124) (lf 126458199326806) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 66528037642343) (lf 1130512370738184252) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11611021453) (lf 3547567) (lf 1153024869706203172) (lf 11611021453)) (node (lf 12550774955) (lf 119857371365406) (lf 12550774955) (lf 12550774955)) (node (lf 4899528773) (lf 126450683084878) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 7969930293024530235454) (lf 10256777027746147745798)) (node (lf 8781505959783715618958) (lf 9371927868729675431980) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16107839632) (lf 140754333827084) (lf 16107839632) (lf 16107839632)) (node (lf 2056419) (lf 8560027918612425900046) (lf 2056419) (lf 2056419))) (node (node (lf 12684894357) (lf 1080962875676033076) (lf 12684894357) (lf 12684894357)) (node (lf 9002857884217955877012) (lf 9150666023434607001652) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510305359) (lf 1022420480244023328) (lf 6510305359) (lf 6510305359)) (node (lf 9445854497302006923448) (lf 1153035863748902932) (lf 9445854497302006923448) (lf 9445854497302006923448)))) (node (node (node (lf 1237127) (lf 3195163) (lf 6936768493214165762080) (lf 1237127)) (node (lf 125906229502117) (lf 1080981567373705302) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 16912449632) (lf 12819325103) (lf 12819325103)) (node (lf 136904835899561) (lf 140754334236734) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 783713206178758790) (lf 3490125) (lf 1153030367398641702) (lf 783713206178758790)) (node (lf 97318390292645) (lf 86867861684254) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 1080990361923141716) (lf 13758980235) (lf 13758980235)) (node (lf 17114718383) (lf 7674638245168773726220) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410069) (lf 3383707) (lf 1153049061244076102) (lf 3825410069)) (node (lf 132503030849709) (lf 138550143057966) (lf 132503030849709) (lf 132503030849709)) (node (lf 12544308436063486509076) (lf 1022401787740766228) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 7852564533) (lf 1153024868229808142) (lf 7852564533) (lf 7852564533))) (node (node (lf 34636831121431) (lf 638983) (lf 34636831121431) (lf 34636831121431)) (node (lf 16577257623) (lf 8855355991966666555450) (lf 16577257623) (lf 16577257623)) (node (lf 5839118367) (lf 1022425978070679588) (lf 5839118367) (lf 5839118367)) (node (lf 14020088513050675347516) (lf 7231844335302459260950) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1384583) (lf 3227943) (lf 7231979448788838760480) (lf 1384583)) (node (lf 15503581351) (lf 125351037239303) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 139654889193596) (lf 14161584323) (lf 14161584323)) (node (lf 1941675) (lf 140754334384208) (lf 1941675) (lf 1941675))) (node (node (lf 10805715085) (lf 3359067) (lf 1153029268558086192) (lf 10805715085)) (node (lf 8707655931444491223180) (lf 1134993975838244894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027432133) (lf 9371972930014716657754) (lf 14027432133) (lf 14027432133)) (node (lf 141303419347177) (lf 1153035863212032012) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 32437673615379) (lf 1144001175831429150) (lf 32437673615379) (lf 32437673615379)) (node (lf 1482931) (lf 12080283700) (lf 1482931) (lf 1482931)) (node (lf 9076770979996205891734) (lf 1022401787874983958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130791) (lf 5903651739295679725588) (lf 16712130791) (lf 16712130791))) (node (node (lf 88521357615247) (lf 15301927012) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622825) (lf 13690896460) (lf 16711622825) (lf 16711622825)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747)) (node (lf 141304359002361) (lf 1153029266813255702) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 7010609509406131847194) (lf 1138821)) (node (lf 1297089471455674384) (lf 112156629106695) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 105015911211163) (lf 14362001492) (lf 105015911211163) (lf 105015911211163)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476885643) (lf 3277113) (lf 7674638258362913259556) (lf 11476885643)) (node (lf 12416589993) (lf 7895990176750040891422) (lf 12416589993) (lf 12416589993)) (node (lf 56630687948871) (lf 6443139150) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389500973) (lf 5682272791614206427148) (lf 8389500973) (lf 8389500973))) (node (node (lf 7748434236364146507923) (lf 3457387) (lf 1153025970828460092) (lf 7748434236364146507923)) (node (lf 131403519221927) (lf 126455380754476) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418185) (lf 1022408384273760268) (lf 62127843418185) (lf 62127843418185)) (node (lf 811059) (lf 7674539167076483022862) (lf 811059) (lf 811059))) (node (node (lf 8043618172539877081226) (lf 12080021511) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103915996995749) (lf 9371927873127721943092) (lf 103915996995749) (lf 103915996995749)) (node (lf 6107586635) (lf 1130507970409906202) (lf 6107586635) (lf 6107586635)) (node (lf 141303956283609) (lf 7969822183543728963604) (lf 141303956283609) (lf 141303956283609)))) (node (node (node (lf 303109) (lf 3195157) (lf 7305649331493499338784) (lf 303109)) (node (lf 55528894275619) (lf 136347495596039) (lf 55528894275619) (lf 55528894275619)) (node (lf 12685107373) (lf 139652339056726) (lf 12685107373) (lf 12685107373)) (node (lf 62129454227529) (lf 1022435875286089788) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43433863667727) (lf 3260741) (lf 8560226089090658467876) (lf 43433863667727)) (node (lf 11745452171) (lf 131951999451166) (lf 11745452171) (lf 11745452171)) (node (lf 5436416069) (lf 1144039658134208590) (lf 5436416069) (lf 5436416069)) (node (lf 7584210991) (lf 6125039685380314759180) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429659287) (lf 3449251) (lf 8560181070686570725444) (lf 14429659287)) (node (lf 62125695688749) (lf 98967723868206) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107619411) (lf 1022405085873045518) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 7674593210272011567118) (lf 1859763) (lf 1859763))) (node (node (lf 1548449) (lf 12483354682) (lf 1548449) (lf 1548449)) (node (lf 12416606359) (lf 12482936890) (lf 12416606359) (lf 12416606359)) (node (lf 8523620439) (lf 1022425977802244128) (lf 8523620439) (lf 8523620439)) (node (lf 1040507) (lf 6936669408524805292054) (lf 1040507) (lf 1040507)))) (node (node (node (lf 139271) (lf 3211553) (lf 1153018272367902752) (lf 139271)) (node (lf 8412526040113556504708) (lf 1144031962022789206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551866543) (lf 136354743648356) (lf 140200551866543) (lf 140200551866543)) (node (lf 1117020816129425576) (lf 1044959921273897028) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 3288473615) (lf 3244369) (lf 6936804530807277813808) (lf 3288473615)) (node (lf 95119232770189) (lf 1134993975838097438) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1144046255204073556) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 7674674273965792755724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5973155865) (lf 10603446277) (lf 5973155865) (lf 5973155865)) (node (lf 132503030833297) (lf 918829987938271278) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 1022413882368851988) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114357) (lf 7674737325460087685134) (lf 16712114357) (lf 16712114357))) (node (node (lf 4228128799) (lf 688135) (lf 4228128799) (lf 4228128799)) (node (lf 1107986675349635222) (lf 1026922976333430842) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288929) (lf 1044959919126413348) (lf 6510288929) (lf 6510288929)) (node (lf 17249050813) (lf 8560009908611962896406) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1253521) (lf 3162411) (lf 8560145022098342395936) (lf 1253521)) (node (lf 3288670247) (lf 131950321729632) (lf 3288670247) (lf 3288670247)) (node (lf 8338874188302428700867) (lf 1026932871938031692) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958059) (lf 140754334449752) (lf 1958059) (lf 1958059))) (node (node (lf 14027071633) (lf 3490145) (lf 7969930285327948841008) (lf 14027071633)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 1144039658134208608) (lf 14027432077) (lf 14027432077)) (node (lf 141303419314385) (lf 1153002877996924942) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579283) (lf 11543830572) (lf 10671579283) (lf 10671579283)) (node (lf 1532083) (lf 125356405981236) (lf 1532083) (lf 1532083)) (node (lf 53332287348821) (lf 846759199962005526) (lf 53332287348821) (lf 53332287348821)) (node (lf 17114783959) (lf 6493974571253223391252) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014166282383) (lf 16107044869) (lf 105014166282383) (lf 105014166282383)) (node (lf 1116994424494424216) (lf 125358016593996) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 107598678076773038304280612) (lf 846773493613166640) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124410608) (lf 1153035863883120662) (lf 1157564759124410608) (lf 1157564759124410608)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 7010483408616565243930) (lf 90119)) (node (lf 7010483411371519295630) (lf 16644104312) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576115739) (lf 139651667968076) (lf 34638576115739) (lf 34638576115739)) (node (lf 134705812644005) (lf 1022431476434206768) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1006739467) (lf 3457327) (lf 1153029267484344352) (lf 1006739467)) (node (lf 7046766629) (lf 139647037456480) (lf 7046766629) (lf 7046766629)) (node (lf 55531042086981) (lf 1035940071327039564) (lf 55531042086981) (lf 55531042086981)) (node (lf 1663147) (lf 6124958620587021942796) (lf 1663147) (lf 1663147))) (node (node (lf 1812111379) (lf 3457381) (lf 7674692312553558081592) (lf 1812111379)) (node (lf 26941189316623) (lf 8486313016404165951532) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465223) (lf 1144052852273938528) (lf 5436465223) (lf 5436465223)) (node (lf 9445818464107210014896) (lf 6789077437138304417806) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14698111123) (lf 1026915281966759980) (lf 14698111123) (lf 14698111123)) (node (lf 1482805) (lf 918833285265195060) (lf 1482805) (lf 1482805)) (node (lf 53332287332377) (lf 1022435872735952918) (lf 53332287332377) (lf 53332287332377)) (node (lf 2039929) (lf 7969714097152671875092) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1204359) (lf 3244301) (lf 1153029267081691162) (lf 1204359)) (node (lf 88521290481808) (lf 117656804573262) (lf 88521290481808) (lf 88521290481808)) (node (lf 9224227823600260169882) (lf 16107044948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9076843046387410583718) (lf 140752723574840) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9887652990688889487364) (lf 3440955) (lf 7674674287159932289060) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 102265185058846) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821735768159698950) (lf 1080981565829988430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 8559964867118130970636) (lf 16175177901) (lf 16175177901))) (node (node (lf 10182981059645284720644) (lf 3441009) (lf 1153030368875036732) (lf 10182981059645284720644)) (node (lf 105015105872015) (lf 9298077842039919706156) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553901283135817486237712) (lf 1022421578413490188) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2007267) (lf 6789122473134578204686) (lf 2007267) (lf 2007267))) (node (node (lf 10403094669) (lf 98965106884660) (lf 10403094669) (lf 10403094669)) (node (lf 134702591025301) (lf 1144013269855109172) (lf 134702591025301) (lf 134702591025301)) (node (lf 14698504347) (lf 140752723329050) (lf 14698504347) (lf 14698504347)) (node (lf 141303956185273) (lf 8560136008302017871892) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1613957) (lf 3162391) (lf 6936723457217891975200) (lf 1613957)) (node (lf 88255274414891845003001860) (lf 117656670437462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 16980091053) (lf 136354072559706) (lf 16980091053) (lf 16980091053)) (node (lf 108807751488355205487591464) (lf 140752723607612) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 96216999387275) (lf 3227975) (lf 8560081975002093977638) (lf 96216999387275)) (node (lf 26941055131661) (lf 918821191039942686) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047159881) (lf 1144052852273938510) (lf 7047159881) (lf 7047159881)) (node (lf 8523735087) (lf 7674566187574735667212) (lf 8523735087) (lf 8523735087))) (node (node (lf 7895918115861830975622) (lf 3391869) (lf 8560262135479863541828) (lf 7895918115861830975622)) (node (lf 11216124826914795126824) (lf 117659421818926) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14698569875) (lf 1022425976594284558) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 6936804512115580141582) (lf 8121131109) (lf 8121131109))) (node (node (lf 846764701211852940) (lf 1144016568860000314) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 16577405095) (lf 126456320278586) (lf 16577405095) (lf 16577405095)) (node (lf 6107619407) (lf 140754333990944) (lf 6107619407) (lf 6107619407)) (node (lf 2056411) (lf 8559982887014198624278) (lf 2056411) (lf 2056411)))) (node (node (node (lf 598033) (lf 3178789) (lf 8560118000500578123808) (lf 598033)) (node (lf 88859811084653856798556166) (lf 1026940570868416602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551768223) (lf 138553901154406) (lf 140200551768223) (lf 140200551768223)) (node (lf 892971) (lf 140752723689542) (lf 892971) (lf 892971))) (node (node (lf 3288604689) (lf 3473749) (lf 7674692308155511570480) (lf 3288604689)) (node (lf 130304812916909) (lf 963857188119035934) (lf 130304812916909) (lf 130304812916909)) (node (lf 12249124497688531386380) (lf 1080981565830070358) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312604388730732592) (lf 8560136003903971360780) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10805780629) (lf 963857190736281630) (lf 10805780629) (lf 10805780629)) (node (lf 1080961229026295952) (lf 1080959575597514798) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 1022425976996937748) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523817079) (lf 1153049057485979662) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080595983) (lf 786437) (lf 2080595983) (lf 2080595983)) (node (lf 1405189058262892584) (lf 1080966172667281466) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 827491) (lf 846767996055027750) (lf 827491) (lf 827491)) (node (lf 141304358953151) (lf 7674674279463350894614) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 155659) (lf 3326211) (lf 8560009910810986151962) (lf 155659)) (node (lf 855771900802154638) (lf 17046683653) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 94905178124558541550600218) (lf 786510) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9003074085041039229092) (lf 140749300326448) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1812062219) (lf 3309873) (lf 8560226086891635212320) (lf 1812062219)) (node (lf 11342766245) (lf 1144040758115811430) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943860034904068) (lf 9150611993433217990732) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8389533805) (lf 1152999579327774732) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013707411) (lf 3457383) (lf 8560181064089500958776) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 112161729380396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364581849158054887438) (lf 17181925475) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818463007429755056) (lf 7674521152677973508110) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 102815008776339) (lf 11678031918) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661720085) (lf 1026919677798547508) (lf 33538661720085) (lf 33538661720085)) (node (lf 136903762043033) (lf 1022405086678351898) (lf 136903762043033) (lf 136903762043033)) (node (lf 13872496543863466033208) (lf 7674584206371291693076) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1597579) (lf 3162383) (lf 1153040262198132762) (lf 1597579)) (node (lf 87650737709102135901454371) (lf 131950321729614) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570860077) (lf 119861129461846) (lf 68723570860077) (lf 68723570860077)) (node (lf 66527500755045) (lf 1022424880169648188) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11610988683) (lf 3277117) (lf 7674692301558441803812) (lf 11610988683)) (node (lf 90067113590792198824411146) (lf 10603839518) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1035945575395639430) (lf 1135026961187029070) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484301) (lf 6125012663782550487052) (lf 16980484301) (lf 16980484301))) (node (node (lf 1237015) (lf 3391859) (lf 1153040264479834172) (lf 1237015)) (node (lf 8781505959783715651750) (lf 963864884700430380) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16107839692) (lf 1022435872064864268) (lf 16107839692) (lf 16107839692)) (node (lf 2023651) (lf 7674566188674247294990) (lf 2023651) (lf 2023651))) (node (node (lf 1269901) (lf 1026919677798285319) (lf 1269901) (lf 1269901)) (node (lf 9002857885867424759972) (lf 9371972909123995729972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2072781) (lf 1022413883174158368) (lf 2072781) (lf 2072781)) (node (lf 9445854497302812360888) (lf 1153029266679037972) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 319495) (lf 3293463) (lf 8560036935707285307424) (lf 319495)) (node (lf 125906229436579) (lf 1035945570965700694) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216705583) (lf 15435874400) (lf 69823216705583) (lf 69823216705583)) (node (lf 136905372803303) (lf 1022431477373730878) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 711647915559436422) (lf 3375437) (lf 7010609516003201613862) (lf 711647915559436422)) (node (lf 33538124849165) (lf 86867056377886) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107553867) (lf 1035953265466703956) (lf 6107553867) (lf 6107553867)) (node (lf 16175194287) (lf 7969732107153134878732) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410071) (lf 3506557) (lf 8560226107782356140102) (lf 3825410071)) (node (lf 11216124826914660876304) (lf 126455514972206) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 12544308436063486623812) (lf 1044959917650018318) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566549) (lf 7674692289463813898254) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636831121435) (lf 13691314252) (lf 34636831121435) (lf 34636831121435)) (node (lf 12013854871) (lf 139650460008506) (lf 12013854871) (lf 12013854871)) (node (lf 6107553823) (lf 846766896543399972) (lf 6107553823) (lf 6107553823)) (node (lf 14020088513050675347516) (lf 6789122477532624715798) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 79791760605869320014184452) (lf 3309861) (lf 7969840204539308245024) (lf 79791760605869320014184452)) (node (lf 11745435815) (lf 1144034161046044762) (lf 11745435815) (lf 11745435815)) (node (lf 5570650179) (lf 139654083887216) (lf 5570650179) (lf 5570650179)) (node (lf 1941731) (lf 140751447810128) (lf 1941731) (lf 1941731))) (node (node (lf 10805715087) (lf 3227993) (lf 7674728336952530599984) (lf 10805715087)) (node (lf 130303739076749) (lf 9298140884738121613342) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027432139) (lf 1135026961187078234) (lf 14027432139) (lf 14027432139)) (node (lf 141303419363537) (lf 1153029266142167052) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14563942553) (lf 1080950781048127518) (lf 14563942553) (lf 14563942553)) (node (lf 3557187619) (lf 102266661453876) (lf 3557187619) (lf 3557187619)) (node (lf 1108004270019068102) (lf 1044959918052671508) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800663) (lf 7674521155976508391444) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228112407) (lf 15301640197) (lf 4228112407) (lf 4228112407)) (node (lf 12416622761) (lf 9372026955618059157562) (lf 12416622761) (lf 12416622761)) (node (lf 1876195) (lf 1022425978204897318) (lf 1876195) (lf 1876195)) (node (lf 1153061709118619838) (lf 7969840199041750106134) (lf 1153061709118619838) (lf 1153061709118619838))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 6936768489915630878746) (lf 548883)) (node (lf 1297054836638023696) (lf 112159112151116) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 105016045559979) (lf 16643981390) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731273252903) (lf 846777891659677752) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403045515) (lf 3178809) (lf 7674593222366639472676) (lf 10403045515)) (node (lf 11879653541) (lf 774706003769131038) (lf 11879653541) (lf 11879653541)) (node (lf 1026932878448541828) (lf 9371981929517390020684) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693645) (lf 7231790286609372577804) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161207443) (lf 3342697) (lf 7231979464182001549372) (lf 14161207443)) (node (lf 97318524510351) (lf 119858310889516) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 1022401787203895308) (lf 62127843434573) (lf 62127843434573)) (node (lf 974947) (lf 6493947546356924235790) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 1144009971790233646) (lf 120409073901723) (lf 120409073901723)) (node (lf 93091568025198314593222676) (lf 9371909858729212428340) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 136354006220952) (lf 1022413882771505178) (lf 136354006220952) (lf 136354006220952)) (node (lf 136905775456473) (lf 7674638249566820237332) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 7158066364012550996100) (lf 3293455) (lf 6936714450018637217824) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 117656804573268) (lf 11476983971) (lf 11476983971)) (node (lf 1423205656064065580) (lf 131955757547606) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 62129454243913) (lf 936852083230507068) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13758734477) (lf 3178821) (lf 7674701308757696561188) (lf 13758734477)) (node (lf 11611234443) (lf 10603986974) (lf 11611234443) (lf 11611234443)) (node (lf 5436416071) (lf 131948912312398) (lf 5436416071) (lf 5436416071)) (node (lf 7584211047) (lf 7674539165976971395084) (lf 7584211047) (lf 7584211047))) (node (node (lf 10256777031044749778950) (lf 3375481) (lf 8560226103384309628990) (lf 10256777031044749778950)) (node (lf 8781505959233624260750) (lf 1144008871808598060) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131955422757008) (lf 1022398488803180558) (lf 131955422757008) (lf 131955422757008)) (node (lf 2056403) (lf 1153011674090078222) (lf 2056403) (lf 2056403))) (node (node (lf 1319061) (lf 1116991671687872519) (lf 1319061) (lf 1319061)) (node (lf 9002857885867424645268) (lf 9372026952319524274228) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8523620443) (lf 1022421579755667488) (lf 8523620443) (lf 8523620443)) (node (lf 9445854496202495295672) (lf 1153049057888632852) (lf 9445854496202495295672) (lf 9445854496202495295672)))) (node (node (node (lf 1368199) (lf 3244315) (lf 7674638256163890004000) (lf 1368199)) (node (lf 6641602578041397330052) (lf 1117010364258517078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 17046683744) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803241) (lf 1022425980218163268) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1187857) (lf 3457359) (lf 7969930279830390702118) (lf 1187857)) (node (lf 103915728511147) (lf 1026907583170592798) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1117019159478976596) (lf 14698504387) (lf 14698504387)) (node (lf 1144046262788341934) (lf 7969786150348663422988) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 5972893717) (lf 3408255) (lf 8560262142076933308496) (lf 5972893717)) (node (lf 132503030849705) (lf 139649654702126) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 1022405086275698708) (lf 1761367) (lf 1761367)) (node (lf 7852433461) (lf 7674701296663068655630) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214846487) (lf 1105998) (lf 2214846487) (lf 2214846487)) (node (lf 855785096216887446) (lf 102261024473146) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8523538463) (lf 936838889090973732) (lf 8523538463) (lf 8523538463)) (node (lf 1711436585663037500) (lf 7305631311597431685142) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1187973) (lf 3260711) (lf 7305766425083811184672) (lf 1187973)) (node (lf 8486285992611741450374) (lf 125353386082400) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13624729795) (lf 112155823816780) (lf 13624729795) (lf 13624729795)) (node (lf 1958115) (lf 1044959922616074328) (lf 1958115) (lf 1958115))) (node (node (lf 11879456909) (lf 3473755) (lf 7674737344151785357360) (lf 11879456909)) (node (lf 8707709976289488486540) (lf 1144001175227203614) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 9372081016405773746266) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303419347153) (lf 1153049057351761932) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 50031738740763) (lf 783720902088310828) (lf 50031738740763) (lf 50031738740763)) (node (lf 12550840499) (lf 117659824472116) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270018969750) (lf 1022405086409916438) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712130775) (lf 7674539170375017906196) (lf 16712130775) (lf 16712130775))) (node (node (lf 105014166282395) (lf 15435874309) (lf 105014166282395) (lf 105014166282395)) (node (lf 16711622809) (lf 117661435084876) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 140752723427366) (lf 1876069) (lf 1876069)) (node (lf 141304359002353) (lf 7674737329858134196246) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 7674692296060883664922) (lf 1204357)) (node (lf 10625756950164884619280) (lf 112159246516300) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9224227824150620029098) (lf 14630469716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 131407277777063) (lf 936849884207251512) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13624369291) (lf 3309881) (lf 7969786163542802956324) (lf 13624369291)) (node (lf 15637815465) (lf 9297942726354516951070) (lf 15637815465) (lf 15637815465)) (node (lf 98530627489893313900199942) (lf 981902372551442510) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315497005) (lf 5903633720499123699724) (lf 7315497005) (lf 7315497005))) (node (node (lf 1220629) (lf 3506539) (lf 8560172059089269456956) (lf 1220629)) (node (lf 105015240155279) (lf 136350985551916) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192781) (lf 1022413881831981068) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 8559982882616152113166) (lf 679987) (lf 679987))) (node (node (lf 10805797013) (lf 12080701492) (lf 10805797013) (lf 10805797013)) (node (lf 99517816152213) (lf 1026919677798645812) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 1022424877887946778) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 8560117993903508357140) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 565253) (lf 3227925) (lf 7674584212968361459744) (lf 565253)) (node (lf 55528894308389) (lf 139646903238740) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980091067) (lf 14630518874) (lf 16980091067) (lf 16980091067)) (node (lf 62129454227497) (lf 1044938474623098940) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 1153035864822644772) (lf 81604190059559036492267526)) (node (lf 12550758563) (lf 136350046027806) (lf 12550758563) (lf 12550758563)) (node (lf 5973286981) (lf 1080990361923141710) (lf 5973286981) (lf 5973286981)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 10671546515) (lf 3473785) (lf 1153030369411907652) (lf 10671546515)) (node (lf 62125695688745) (lf 102266258800686) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698602707) (lf 1022408384407977998) (lf 14698602707) (lf 14698602707)) (node (lf 1728691) (lf 1153012773601722382) (lf 1728691) (lf 1728691))) (node (node (lf 12684796045) (lf 963872583764852794) (lf 12684796045) (lf 12684796045)) (node (lf 12819308711) (lf 117660227125306) (lf 12819308711) (lf 12819308711)) (node (lf 6510272543) (lf 1022431475360464928) (lf 6510272543) (lf 6510272543)) (node (lf 1007707) (lf 7010456384819777716246) (lf 1007707) (lf 1007707)))) (node (node (node (lf 204807) (lf 3244321) (lf 6936804522011184791584) (lf 204807)) (node (lf 8412526040113757855876) (lf 1144031962157006934) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 140200551866527) (lf 138553766936676) (lf 140200551866527) (lf 140200551866527)) (node (lf 1117024664621465768) (lf 140752723673156) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 5435957263) (lf 3260753) (lf 8560118009296671146032) (lf 5435957263)) (node (lf 103915728511141) (lf 1144001175227056158) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 981902372954128470) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 8560117989505461846028) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10268893333) (lf 10604290078) (lf 10268893333) (lf 10268893333)) (node (lf 797232803100295312) (lf 95663149400110) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839052823) (lf 1022418280415428628) (lf 5839052823) (lf 5839052823)) (node (lf 16980549861) (lf 1153030365788028942) (lf 16980549861) (lf 16980549861))) (node (node (lf 17044242358287) (lf 1106004) (lf 17044242358287) (lf 17044242358287)) (node (lf 1107989974287171734) (lf 8043744288718243676218) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 6510223393) (lf 140752723410980) (lf 6510223393) (lf 6510223393)) (node (lf 16980484285) (lf 1153009475603660822) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1384593) (lf 3440941) (lf 1153025968949411872) (lf 1384593)) (node (lf 3825541159) (lf 131948912312327) (lf 3825541159) (lf 3825541159)) (node (lf 1613893) (lf 1035940071326990412) (lf 1613893) (lf 1613893)) (node (lf 1859787) (lf 140753059471464) (lf 1859787) (lf 1859787))) (node (node (lf 14027202705) (lf 3514795) (lf 8560226095687728234544) (lf 14027202705)) (node (lf 26941189349415) (lf 7527082324569524437036) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323533) (lf 1080990361923141728) (lf 130306155323533) (lf 130306155323533)) (node (lf 141303419314353) (lf 5682272792713718054926) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10671579275) (lf 94566926106668) (lf 10671579275) (lf 10671579275)) (node (lf 1466531) (lf 126455917625396) (lf 1466531) (lf 1466531)) (node (lf 66526426882133) (lf 1022420479572934678) (lf 66526426882133) (lf 66526426882133)) (node (lf 2089207) (lf 6789122476433113088020) (lf 2089207) (lf 2089207))) (node (node (lf 87421577519247) (lf 16107217008) (lf 87421577519247) (lf 87421577519247)) (node (lf 1531963) (lf 126457528238156) (lf 1531963) (lf 1531963)) (node (lf 107598382910851810972958756) (lf 1022420481317765168) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 141304291885304) (lf 1153049058022850582) (lf 141304291885304) (lf 141304291885304)))))) (node (node (node (node (node (lf 155655) (lf 3195139) (lf 7231844337501482516506) (lf 155655)) (node (lf 720663361889681550) (lf 16912449541) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576050203) (lf 688206) (lf 34638576050203) (lf 34638576050203)) (node (lf 128108474179749) (lf 936845487771353136) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1812045835) (lf 3211569) (lf 7674737335355692335136) (lf 1812045835)) (node (lf 3825606697) (lf 1035953267547095140) (lf 3825606697) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 8855401037858544992332) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9224444023323630321834) (lf 6493893502061884063756) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1812127763) (lf 3506533) (lf 8560136028093227171896) (lf 1812127763)) (node (lf 34637904994319) (lf 9150395803058917769260) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535523106831) (lf 9150621013826612281444) (lf 44535523106831) (lf 44535523106831)) (node (lf 8892402629997261095088) (lf 6936651389728249266190) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 12550627467) (lf 1080958477495304236) (lf 12550627467) (lf 12550627467)) (node (lf 33538930286629) (lf 918833286473154612) (lf 33538930286629) (lf 33538930286629)) (node (lf 103971162662587912732344344) (lf 1044959918186889238) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 8560009907512451268628) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1335431) (lf 3260685) (lf 1153030366593335322) (lf 1335431)) (node (lf 1335331) (lf 119855693643854) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 16643981396) (lf 1548349) (lf 1548349)) (node (lf 9076870067985174806694) (lf 140754334187576) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797105876965343236) (lf 3473723) (lf 8560118002699601379364) (lf 9887797105876965343236)) (node (lf 3959791659) (lf 9297996769550045495326) (lf 3959791659) (lf 3959791659)) (node (lf 127008023044291) (lf 1135024762163740750) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484325) (lf 1153003977374351372) (lf 16980484325) (lf 16980484325))) (node (node (lf 12147925139) (lf 3457393) (lf 7969930291925018607676) (lf 12147925139)) (node (lf 131403384938639) (lf 94564443078700) (lf 131403384938639) (lf 131403384938639)) (node (lf 101553901350691461298454544) (lf 1022424876948422668) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2007251) (lf 6936696425724523053070) (lf 2007251) (lf 2007251))) (node (node (lf 12684845205) (lf 963869285229969460) (lf 12684845205) (lf 12684845205)) (node (lf 103915996881045) (lf 8486529193584326639668) (lf 103915996881045) (lf 103915996881045)) (node (lf 1126020317460381850) (lf 140754333941786) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 141303956054201) (lf 1153024868632461332) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 1105927) (lf 3211543) (lf 7010510433512864399392) (lf 1105927)) (node (lf 88255274414894044227608580) (lf 117656804655190) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1135011022429913260) (lf 138553095848026) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 108807751488355205353373736) (lf 140754334220348) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 96217938927759) (lf 3260743) (lf 1153018272770555942) (lf 96217938927759)) (node (lf 33538393350181) (lf 8486421095098641645598) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 119853210615892) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 1153009474932572172) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 3416479) (lf 1153040265016705092) (lf 1253401)) (node (lf 91882494582086001678942224) (lf 119858445107246) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 981902380672499858) (lf 936826794463068174) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131093) (lf 7674674275065304383502) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 13690830853) (lf 1302559) (lf 1302559)) (node (lf 16577405079) (lf 131953878499386) (lf 16577405079) (lf 16577405079)) (node (lf 8523571287) (lf 1022408385884373028) (lf 8523571287) (lf 8523571287)) (node (lf 2056379) (lf 1153006177068728342) (lf 2056379) (lf 2056379)))) (node (node (node (lf 335897) (lf 3195173) (lf 1153022670414479392) (lf 335897)) (node (lf 10847144904496058220550) (lf 1035947770123173978) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1144019321196232862) (lf 139653412798566) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 909355) (lf 140754334302278) (lf 909355) (lf 909355))) (node (node (lf 5436088337) (lf 3490133) (lf 7969840213335401267248) (lf 5436088337)) (node (lf 130304007577741) (lf 8855401012569777553438) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249124496039062568972) (lf 1135024762163822678) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363561) (lf 1153024868095590412) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12416393365) (lf 981871589245796382) (lf 12416393365) (lf 12416393365)) (node (lf 1080961228892078224) (lf 1135002771931267118) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 135804250415255) (lf 936830092997951508) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121147495) (lf 5682272796012252938260) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 1089632) (lf 4228112411) (lf 4228112411)) (node (lf 11511308765289616048152) (lf 1135009369001033786) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 843875) (lf 1022420480646676518) (lf 843875) (lf 843875)) (node (lf 141304358887615) (lf 7010609507207108591638) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 286731) (lf 3416479) (lf 1153009475872096282) (lf 286731)) (node (lf 855771350710796430) (lf 17046741118) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 94905178115550791936065562) (lf 15301640270) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8707908163813707907236) (lf 140752723509296) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 5033385995) (lf 3375413) (lf 1153035864554209312) (lf 5033385995)) (node (lf 11879653543) (lf 1135039056419192944) (lf 11879653543) (lf 11879653543)) (node (lf 125907840311491) (lf 9298185946023162839116) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584194637) (lf 5682263784414951669772) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 3178857) (lf 7969930289725995352120) (lf 14161191059)) (node (lf 91277957943850287122169870) (lf 11543363628) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712209) (lf 1022395190134030348) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 1153003977508569102) (lf 974965) (lf 974965))) (node (node (lf 120407194820755) (lf 11678048302) (lf 120407194820755) (lf 120407194820755)) (node (lf 64324987297813) (lf 8043744285419708792884) (lf 64324987297813) (lf 64324987297813)) (node (lf 16644776150) (lf 1130491477735243802) (lf 16644776150) (lf 16644776150)) (node (lf 141303956300009) (lf 1153011674492731412) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1335443) (lf 3211535) (lf 1153049058291286042) (lf 1335443)) (node (lf 11208532131) (lf 136348368306254) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810925) (lf 14362083414) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273498697) (lf 891816086956720188) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758472331) (lf 3309885) (lf 7969840206738331500580) (lf 13758472331)) (node (lf 11745468587) (lf 10603888670) (lf 11745468587) (lf 11745468587)) (node (lf 126458200121478) (lf 1144034160575987790) (lf 126458200121478) (lf 126458200121478)) (node (lf 16980484269) (lf 6789095450437302304780) (lf 16980484269) (lf 16980484269))) (node (node (lf 10256524826167014998022) (lf 3424627) (lf 1153049060572987452) (lf 10256524826167014998022)) (node (lf 8781442908838841073806) (lf 9371909854331165917228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027423888) (lf 1044959917515800588) (lf 14027423888) (lf 14027423888)) (node (lf 2023635) (lf 1153009475066789902) (lf 2023635) (lf 2023635))) (node (node (lf 1548443) (lf 1026919680147488820) (lf 1548443) (lf 1548443)) (node (lf 9002857885867424759956) (lf 8855473082258443518004) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16913219788) (lf 1022418281220735008) (lf 16913219788) (lf 16913219788)) (node (lf 9445854497302812229816) (lf 1153030366190682132) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 581639) (lf 3326231) (lf 1153012774809681952) (lf 581639)) (node (lf 99517413531813) (lf 1035945571099918422) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705567) (lf 16107044960) (lf 69823216705567) (lf 69823216705567)) (node (lf 136905372803301) (lf 1022435875420307518) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 783705509597364358) (lf 3391821) (lf 1153024869840420902) (lf 783705509597364358)) (node (lf 90673421238059478307651620) (lf 963857187447881758) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980291) (lf 1080989262411497556) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 1153011673955860492) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 3539325) (lf 1153035867104346182) (lf 5972893719)) (node (lf 97318524526761) (lf 131953073193006) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308436063486623764) (lf 140752723230734) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8389566517) (lf 7969840194643703595022) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214846491) (lf 638981) (lf 2214846491) (lf 2214846491)) (node (lf 12819161239) (lf 918836583800078394) (lf 12819161239) (lf 12819161239)) (node (lf 8523571231) (lf 1022420480512458788) (lf 8523571231) (lf 8523571231)) (node (lf 1711436586065756220) (lf 6936696430122569564182) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1187975) (lf 3162407) (lf 8560136014899087638560) (lf 1187975)) (node (lf 11745419427) (lf 1144034161180262490) (lf 11745419427) (lf 11745419427)) (node (lf 13356277955) (lf 138555109113976) (lf 13356277955) (lf 13356277955)) (node (lf 2056429) (lf 140752723771472) (lf 2056429) (lf 2056429))) (node (node (lf 11879456911) (lf 3277145) (lf 7969876242132420296752) (lf 11879456911)) (node (lf 6936768500368374268044) (lf 9371927861033094037534) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724082829) (lf 1144034160576036954) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419363505) (lf 1153030365653811212) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14564139161) (lf 1116979577932939294) (lf 14564139161) (lf 14564139161)) (node (lf 3557187603) (lf 112162266251316) (lf 3557187603) (lf 3557187603)) (node (lf 972895731106496662) (lf 140752723279892) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 7969669061156398088212) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112399) (lf 15301910628) (lf 4228112399) (lf 4228112399)) (node (lf 12416622745) (lf 9372080998813587701818) (lf 12416622745) (lf 12416622745)) (node (lf 1892579) (lf 936839988602601510) (lf 1892579) (lf 1892579)) (node (lf 1153061709118554302) (lf 1153024868766679062) (lf 1153061709118554302) (lf 1153061709118554302))))) (node (node (node (node (lf 548899) (lf 3211529) (lf 1153018271965249562) (lf 548899)) (node (lf 10625756950164884619280) (lf 963882479369502796) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105016045559963) (lf 16912449614) (lf 105016045559963) (lf 105016045559963)) (node (lf 108203214782563847118798918) (lf 1022420481854636088) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476787339) (lf 3211577) (lf 6789194542823244169252) (lf 11476787339)) (node (lf 12416524453) (lf 95668115193886) (lf 12416524453) (lf 12416524453)) (node (lf 125358017388676) (lf 9150666036628746534988) (lf 125358017388676) (lf 125358017388676)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013756563) (lf 3359083) (lf 7305766440476973973564) (lf 12013756563)) (node (lf 105015240155303) (lf 11543511084) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434569) (lf 1022405085738827788) (lf 62127843434569) (lf 62127843434569)) (node (lf 974931) (lf 7010456380421731205134) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 12080021509) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973740197) (lf 981883681256456244) (lf 101716973740197) (lf 101716973740197)) (node (lf 16644776088) (lf 846761398985261082) (lf 16644776088) (lf 16644776088)) (node (lf 136905775325369) (lf 1153018271562596372) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 106501) (lf 3326223) (lf 7010501426313609642016) (lf 106501)) (node (lf 8338730055520019054755) (lf 8926265428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399665325) (lf 136353804124246) (lf 103916399665325) (lf 103916399665325)) (node (lf 62129454243881) (lf 1022431477239513148) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 1153025969217847332) (lf 7527046280383705464964)) (node (lf 11745452195) (lf 125354929586206) (lf 11745452195) (lf 11745452195)) (node (lf 5973286983) (lf 138546787385422) (lf 5973286983) (lf 5973286983)) (node (lf 8523751535) (lf 1153006176397639692) (lf 8523751535) (lf 8523751535))) (node (node (lf 10671562903) (lf 3408249) (lf 1153035866567475262) (lf 10671562903)) (node (lf 1450033) (lf 8855473077860397006892) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 1022399588314824718) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 6936723447322287325198) (lf 2056371) (lf 2056371))) (node (node (lf 12684894349) (lf 1144013270325116980) (lf 12684894349) (lf 12684894349)) (node (lf 12819308723) (lf 112162668904506) (lf 12819308723) (lf 12819308723)) (node (lf 6510305311) (lf 1130507970812559392) (lf 6510305311) (lf 6510305311)) (node (lf 2056315) (lf 5903651740395191353366) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1630343) (lf 3277083) (lf 7969786161343779700768) (lf 1630343)) (node (lf 8412490009117514285188) (lf 1135024762768031830) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 126459138850916) (lf 17114325179) (lf 17114325179)) (node (lf 1117024664621465828) (lf 1022431477776384068) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1140973581) (lf 3490127) (lf 8560226090190170095654) (lf 1140973581)) (node (lf 97318390292621) (lf 1035914782559551518) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698504331) (lf 1144040757645852756) (lf 14698504331) (lf 14698504331)) (node (lf 1974385) (lf 1153018271025725452) (lf 1974385) (lf 1974385))) (node (node (lf 3825475609) (lf 3473791) (lf 1153040265822011472) (lf 3825475609)) (node (lf 132503030849681) (lf 918829986730311726) (lf 132503030849681) (lf 132503030849681)) (node (lf 5973401671) (lf 1022407285298987028) (lf 5973401671) (lf 5973401671)) (node (lf 16980582645) (lf 1153025967741452302) (lf 16980582645) (lf 16980582645))) (node (node (lf 34636831121423) (lf 688133) (lf 34636831121423) (lf 34636831121423)) (node (lf 1107989974287270054) (lf 1080966172667134010) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8523472927) (lf 1022431475628900388) (lf 8523472927) (lf 8523472927)) (node (lf 17249050869) (lf 7674566193072293806102) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1253509) (lf 3309863) (lf 7674701306558673305632) (lf 1253509)) (node (lf 1384489) (lf 126450683084807) (lf 1384489) (lf 1384489)) (node (lf 14161600707) (lf 963882476215320652) (lf 14161600707) (lf 14161600707)) (node (lf 2056431) (lf 140751984681048) (lf 2056431) (lf 2056431))) (node (node (lf 14026940557) (lf 3539291) (lf 8560181059691454447664) (lf 14026940557)) (node (lf 8707709974640019669132) (lf 8486529181489698734110) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 1035953265466703968) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419347121) (lf 5682263785514463297550) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10404224882845061103626) (lf 810742494416699399) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12148170915) (lf 119858847760436) (lf 12148170915) (lf 12148170915)) (node (lf 1108003719927611542) (lf 1022408384944848918) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2040055) (lf 1153006176934510612) (lf 2040055) (lf 2040055))) (node (node (lf 88521357582479) (lf 15436128358) (lf 88521357582479) (lf 88521357582479)) (node (lf 136901614280873) (lf 119860458373196) (lf 136901614280873) (lf 136901614280873)) (node (lf 57731139018789) (lf 140754334040102) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358969585) (lf 7969885235038023893014) (lf 141304358969585) (lf 141304358969585))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 7969840201240773361690) (lf 1335429)) (node (lf 1297089471455625232) (lf 1026932874152804428) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 9224227824150620029082) (lf 786516) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 128108608413863) (lf 1022431476971077688) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 3326265) (lf 8560081973902582349860) (lf 7453250302387237781643)) (node (lf 15637881001) (lf 98966650126366) (lf 15637881001) (lf 15637881001)) (node (lf 98531217785703672605851654) (lf 117654187327566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177957) (lf 6493929530858903093260) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182836929063844724740) (lf 3285391) (lf 1153029269363392572) (lf 10182836929063844724740)) (node (lf 131404458762415) (lf 138550008840236) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192777) (lf 1022418279878557708) (lf 62128917192777) (lf 62128917192777)) (node (lf 111830139851395718072385586) (lf 1153006176531857422) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805797005) (lf 918833289090400308) (lf 10805797005) (lf 10805797005)) (node (lf 103916265447589) (lf 1035926877187604532) (lf 103916265447589) (lf 103916265447589)) (node (lf 12765696388194831515674) (lf 1022431474957811738) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905641238745) (lf 1153022669609173012) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1155205) (lf 3277077) (lf 7969732118148251156512) (lf 1155205)) (node (lf 55528894341157) (lf 139647037456468) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 125358956118106) (lf 12685058221) (lf 12685058221)) (node (lf 66527500738601) (lf 1044959920737026108) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370651179753903570950) (lf 3342661) (lf 6789194543922755797030) (lf 81605370651179753903570950)) (node (lf 12550758539) (lf 138549069316126) (lf 12550758539) (lf 12550758539)) (node (lf 7047028805) (lf 1135033558256894030) (lf 7047028805) (lf 7047028805)) (node (lf 7449927759) (lf 6789122472035066576908) (lf 7449927759) (lf 7449927759))) (node (node (lf 118208171532435) (lf 3187075) (lf 7969930296323065118788) (lf 118208171532435)) (node (lf 62125695672361) (lf 112161863598126) (lf 62125695672361) (lf 62125695672361)) (node (lf 14430134467) (lf 1022413881966198798) (lf 14430134467) (lf 14430134467)) (node (lf 9224480056518695862450) (lf 6936768483318561112078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220749) (lf 963872583899070522) (lf 1220749) (lf 1220749)) (node (lf 12819308695) (lf 119859250413626) (lf 12819308695) (lf 12819308695)) (node (lf 8523620431) (lf 1022435873407041568) (lf 8523620431) (lf 8523620431)) (node (lf 1007675) (lf 7231817313704694988822) (lf 1007675) (lf 1007675)))) (node (node (node (lf 204805) (lf 3277089) (lf 7010591498306157215776) (lf 204805)) (node (lf 1368103) (lf 119855693693018) (lf 1368103) (lf 1368103)) (node (lf 12819226783) (lf 139653278580836) (lf 12819226783) (lf 12819226783)) (node (lf 1117024664621449384) (lf 140754334285892) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 2214731789) (lf 3342673) (lf 1153022671488221232) (lf 2214731789)) (node (lf 97318390243469) (lf 86867861733406) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 8412697199984778100822) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577312605488510992432) (lf 7010609501709550452748) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10805780631) (lf 10603446279) (lf 10805780631) (lf 10805780631)) (node (lf 1080961229026328744) (lf 95663954706478) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311441748167) (lf 846758100450377748) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549813) (lf 8560226076996030562318) (lf 16980549813) (lf 16980549813))) (node (node (lf 34636696870935) (lf 14362402902) (lf 34636696870935) (lf 34636696870935)) (node (lf 1107989973884518550) (lf 963872581281824826) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 53332287299617) (lf 140754334023716) (lf 53332287299617) (lf 53332287299617)) (node (lf 9445872513900345131196) (lf 7305658333195195957270) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1384601) (lf 3457325) (lf 7305793446681575456800) (lf 1384601)) (node (lf 7046766631) (lf 131950455947360) (lf 7046766631) (lf 7046766631)) (node (lf 46734412161093) (lf 1117004865827618892) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859755) (lf 140754334580840) (lf 1859755) (lf 1859755))) (node (node (lf 7674638256168252850316) (lf 3375461) (lf 1153035865627951152) (lf 7674638256168252850316)) (node (lf 34637904994347) (lf 810742496564248620) (lf 34637904994347) (lf 34637904994347)) (node (lf 15906480325) (lf 1135033558256894048) (lf 15906480325) (lf 15906480325)) (node (lf 132506789224625) (lf 5903633721598635327502) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550660251) (lf 963864887183458348) (lf 12550660251) (lf 12550660251)) (node (lf 1466515) (lf 131953475846196) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 1022424877619511318) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 6936696429023057936404) (lf 16577781975) (lf 16577781975))) (node (node (lf 105014032031895) (lf 16107233392) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638710399019) (lf 131955086458956) (lf 34638710399019) (lf 34638710399019)) (node (lf 107598678076771388835266596) (lf 1022424879364341808) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304291885296) (lf 6051252716781923729434) (lf 141304291885296) (lf 141304291885296)))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 7674566195271317061658) (lf 286727)) (node (lf 855771900802187414) (lf 16912523388) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 94905178124558541550665770) (lf 14362001486) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134705543946405) (lf 1022435874480783408) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 2885787659) (lf 3244337) (lf 8560181050895361425440) (lf 2885787659)) (node (lf 7046832169) (lf 1117018059967332359) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 8486529206778466173004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941613) (lf 6936615359831718608908) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3359079) (lf 1153024871048380472) (lf 10134659219)) (node (lf 34637770743823) (lf 9371756731943835041836) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465167) (lf 9150666049822886068324) (lf 5436465167) (lf 5436465167)) (node (lf 9445818464107209818288) (lf 7010438366023221690382) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14698111115) (lf 1135001673023848492) (lf 14698111115) (lf 14698111115)) (node (lf 33538930286613) (lf 98962489589812) (lf 33538930286613) (lf 33538930286613)) (node (lf 103972048137830297584074776) (lf 140752723296278) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 1153009475469443092) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1204363) (lf 3293453) (lf 8560226083593100328986) (lf 1204363)) (node (lf 2617548835) (lf 119855827861582) (lf 2617548835) (lf 2617548835)) (node (lf 33539064504365) (lf 16912449620) (lf 33539064504365) (lf 33539064504365)) (node (lf 1908841) (lf 855787289937690684) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 1153022670682914852) (lf 81000834017446539126980612)) (node (lf 3154468899) (lf 9371783745845017919518) (lf 3154468899) (lf 3154468899)) (node (lf 117661100425350) (lf 1144031961552699470) (lf 117661100425350) (lf 117661100425350)) (node (lf 15906676941) (lf 5903651734897633214476) (lf 15906676941) (lf 15906676941))) (node (node (lf 12147957909) (lf 3482023) (lf 8560226102284798001212) (lf 12147957909)) (node (lf 131404458745999) (lf 963864884029325356) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461164236816) (lf 1022425976460066828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007219) (lf 7010483402019495477262) (lf 2007219) (lf 2007219))) (node (node (lf 1269909) (lf 98962489376775) (lf 1269909) (lf 1269909)) (node (lf 134702322458773) (lf 8855464075059188760628) (lf 134702322458773) (lf 134702322458773)) (node (lf 1794253) (lf 1022407286104293408) (lf 1794253) (lf 1794253)) (node (lf 136904835801273) (lf 7674701299961603538964) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 122887) (lf 3227927) (lf 7305658338692754096160) (lf 122887)) (node (lf 99517413499043) (lf 1026938371710943318) (lf 99517413499043) (lf 99517413499043)) (node (lf 1564735) (lf 139652607492186) (lf 1564735) (lf 1564735)) (node (lf 132506789404901) (lf 1022424880303865918) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 96217938911371) (lf 3293511) (lf 8560118003799113007142) (lf 96217938911371)) (node (lf 26941055082509) (lf 8855355976573503766558) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 125351037239380) (lf 5302231115) (lf 5302231115)) (node (lf 16175194343) (lf 6789140486433576091660) (lf 16175194343) (lf 16175194343))) (node (node (lf 1677910037) (lf 3441021) (lf 1153049061109858372) (lf 1677910037)) (node (lf 11216124826914795126800) (lf 11677728814) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 1022431474152505358) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121131061) (lf 1153022669206519822) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454295) (lf 13691297868) (lf 18144022454295) (lf 18144022454295)) (node (lf 12819259559) (lf 136351925076026) (lf 12819259559) (lf 12819259559)) (node (lf 6107619359) (lf 1022413883442593828) (lf 6107619359) (lf 6107619359)) (node (lf 2072701) (lf 6051252714582900473878) (lf 2072701) (lf 2072701)))) (node (node (node (lf 598041) (lf 3227941) (lf 7010609512704666730528) (lf 598041)) (node (lf 10847144907794660253702) (lf 1080983766396960858) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1597507) (lf 136355548954736) (lf 1597507) (lf 1597507)) (node (lf 109412288176133264657432618) (lf 1022435876628267088) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 5436219409) (lf 3178841) (lf 1153024870511509552) (lf 5436219409)) (node (lf 103915460010125) (lf 9371909846634584522782) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249124497688531337228) (lf 1144031961552781398) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 132507192074449) (lf 7674701295563557027852) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563877013) (lf 86867861291015) (lf 14563877013) (lf 14563877013)) (node (lf 1466419) (lf 1144009971320225838) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1022431474555158548) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147479) (lf 5903633724897170210836) (lf 8121147479) (lf 8121147479))) (node (node (lf 34636696838159) (lf 786439) (lf 34636696838159) (lf 34636696838159)) (node (lf 1405189058262794264) (lf 1144016568389992506) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 811075) (lf 1130506871703568422) (lf 811075) (lf 811075)) (node (lf 1153061709118619886) (lf 7305757412386998288406) (lf 1153061709118619886) (lf 1153061709118619886))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 1153012774407028762) (lf 548875)) (node (lf 1318945) (lf 17046683655) (lf 1318945) (lf 1318945)) (node (lf 94905178124557991190806554) (lf 15435874382) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9003056068993060733092) (lf 140749300523056) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9597722763) (lf 3424565) (lf 1153040262600785952) (lf 9597722763)) (node (lf 12416524455) (lf 1144052852743716988) (lf 12416524455) (lf 12416524455)) (node (lf 112163408068740) (lf 8855473095452583051340) (lf 112163408068740) (lf 112163408068740)) (node (lf 7584194605) (lf 5903624713299868942348) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403111059) (lf 3211625) (lf 8560226100085774745656) (lf 10403111059)) (node (lf 91277957943849737030778894) (lf 11543412780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523156041) (lf 1022398488668962828) (lf 44535523156041) (lf 44535523156041)) (node (lf 958563) (lf 5903651735997144842254) (lf 958563) (lf 958563))) (node (node (lf 102815008776331) (lf 963865986829303854) (lf 102815008776331) (lf 102815008776331)) (node (lf 93091568025198314593337380) (lf 963869282746941492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564376728) (lf 1022407285701640218) (lf 14564376728) (lf 14564376728)) (node (lf 141303956299993) (lf 6789194534027151147028) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 1597587) (lf 3244303) (lf 6493992592248802672672) (lf 1597587)) (node (lf 11476967587) (lf 139646903238734) (lf 11476967587) (lf 11476967587)) (node (lf 1423171021246464044) (lf 125358687682646) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 57731273498665) (lf 1022425979681292348) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 112711552835723) (lf 3350935) (lf 8560136017098110894116) (lf 112711552835723)) (node (lf 11611234467) (lf 117658348077086) (lf 11611234467) (lf 11611234467)) (node (lf 1035945575395639430) (lf 125351037239374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906480301) (lf 7231817308207136849932) (lf 15906480301) (lf 15906480301))) (node (node (lf 84023517438318590189256710) (lf 3473779) (lf 7674737351848366751806) (lf 84023517438318590189256710)) (node (lf 8781505959783715651726) (lf 981879283209945132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131955422757008) (lf 140752723214348) (lf 131955422757008) (lf 131955422757008)) (node (lf 2023603) (lf 7674584203072756809742) (lf 2023603) (lf 2023603))) (node (node (lf 10805747853) (lf 1035926877187244039) (lf 10805747853) (lf 10805747853)) (node (lf 9002839869819446395028) (lf 9150620987438333214772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510305367) (lf 846764697520144416) (lf 6510305367) (lf 6510305367)) (node (lf 9187586568371679461560) (lf 8560226080294565445652) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1171591) (lf 3162395) (lf 6789194540624220913696) (lf 1171591)) (node (lf 125905692598437) (lf 1080981567239487574) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216607263) (lf 16643981408) (lf 69823216607263) (lf 69823216607263)) (node (lf 132506789388457) (lf 1044959920871243838) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 783713206245908614) (lf 3457357) (lf 8560181054193896308774) (lf 783713206245908614)) (node (lf 90673421238057828838834188) (lf 981871586225799198) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 1117018059967332436) (lf 14698520779) (lf 14698520779)) (node (lf 16040911023) (lf 7674593209172499939340) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214797333) (lf 3359103) (lf 8560262136579375169606) (lf 2214797333)) (node (lf 97318524526737) (lf 136351119769646) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544308434414017740820) (lf 140754333843470) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7852564565) (lf 8560136005003482988558) (lf 7852564565) (lf 7852564565))) (node (node (lf 18144022421519) (lf 1089614) (lf 18144022421519) (lf 18144022421519)) (node (lf 16577454231) (lf 918836585008037946) (lf 16577454231) (lf 16577454231)) (node (lf 8523538511) (lf 1022424878559035428) (lf 8523538511) (lf 8523538511)) (node (lf 1711436586065690684) (lf 7010483406417541988374) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 1253511) (lf 3211559) (lf 1153024869437767712) (lf 1253511)) (node (lf 15503515811) (lf 125351037239301) (lf 15503515811) (lf 15503515811)) (node (lf 13624713411) (lf 139654620758136) (lf 13624713411) (lf 13624713411)) (node (lf 1941707) (lf 140751448006736) (lf 1941707) (lf 1941707))) (node (node (lf 14026940559) (lf 3342681) (lf 8560172052492199690288) (lf 14026940559)) (node (lf 8707709976289488486564) (lf 1080950779504492574) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980293) (lf 9150612001129799385178) (lf 13758980293) (lf 13758980293)) (node (lf 132507191877809) (lf 8560226075896518934540) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1269787) (lf 1144001175697211422) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 12080234548) (lf 3959840787) (lf 3959840787)) (node (lf 1108004270019068054) (lf 140754333892628) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114800375) (lf 1153003977911222292) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521357615255) (lf 15301640199) (lf 88521357615255) (lf 88521357615255)) (node (lf 16711622837) (lf 13690847308) (lf 16711622837) (lf 16711622837)) (node (lf 1859779) (lf 1022431475763118118) (lf 1859779) (lf 1859779)) (node (lf 1148555360443678910) (lf 1153025968278323222) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 7674674281662374150170) (lf 77978150488493595035746308)) (node (lf 1297089471455674392) (lf 963882479503720524) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 103916399583387) (lf 17046683726) (lf 103916399583387) (lf 103916399583387)) (node (lf 108203214782563847118798886) (lf 1022424879901212728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624270987) (lf 3227961) (lf 6936768495413189017636) (lf 13624270987)) (node (lf 15637749925) (lf 783713202218582046) (lf 15637749925) (lf 15637749925)) (node (lf 1630279) (lf 9372026965513663807564) (lf 1630279) (lf 1630279)) (node (lf 8389501005) (lf 1153002877862707212) (lf 8389501005) (lf 8389501005))) (node (node (lf 14161240211) (lf 3391851) (lf 8560145037491505184828) (lf 14161240211)) (node (lf 97318524477583) (lf 125355869110316) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 1022407284762116108) (lf 62128917192783) (lf 62128917192783)) (node (lf 974899) (lf 7231817309306648477710) (lf 974899) (lf 974899))) (node (node (lf 120409073868939) (lf 12080685108) (lf 120409073868939) (lf 120409073868939)) (node (lf 101716973740181) (lf 8412697181293080428596) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1022420479841370138) (lf 1794139) (lf 1794139)) (node (lf 141303956283625) (lf 7674674278363839266836) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 172037) (lf 3178773) (lf 7231862355198526914592) (lf 172037)) (node (lf 1351717) (lf 9060483156) (lf 1351717) (lf 1351717)) (node (lf 12685107381) (lf 138552827412566) (lf 12685107381) (lf 12685107381)) (node (lf 66528037642341) (lf 972880880249536572) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1171471) (lf 3227973) (lf 1153030367264423972) (lf 1171471)) (node (lf 12550791339) (lf 126454441230366) (lf 12550791339) (lf 12550791339)) (node (lf 7047028807) (lf 139646433230926) (lf 7047028807) (lf 7047028807)) (node (lf 7584211023) (lf 6051252709085342334988) (lf 7584211023) (lf 7584211023))) (node (node (lf 118208171548823) (lf 3424633) (lf 1153040264614051902) (lf 118208171548823)) (node (lf 26941189365801) (lf 9150620983040286703660) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1022401787338113038) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 7305658328797149446158) (lf 1859795) (lf 1859795))) (node (node (lf 1319053) (lf 12483338298) (lf 1319053) (lf 1319053)) (node (lf 12416606375) (lf 12482887738) (lf 12416606375) (lf 12416606375)) (node (lf 6510272591) (lf 1022424878290599968) (lf 6510272591) (lf 6510272591)) (node (lf 1024123) (lf 6493947550754970746902) (lf 1024123) (lf 1024123)))) (node (node (node (lf 57349) (lf 3178785) (lf 8560081971703559094304) (lf 57349)) (node (lf 8412526037914533249156) (lf 1135024762902249558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911243935) (lf 131956697071716) (lf 105015911243935) (lf 105015911243935)) (node (lf 1080992019110461608) (lf 1022435875822960708) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2214731791) (lf 3211601) (lf 1153035864956862502) (lf 2214731791)) (node (lf 103915460059301) (lf 1080950779504345118) (lf 103915460059301) (lf 103915460059301)) (node (lf 981896882577490058) (lf 1117024657037197396) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129722499121) (lf 7231952416195958210572) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972959257) (lf 3506559) (lf 1153049061915164752) (lf 5972959257)) (node (lf 132503030833321) (lf 918829987132964910) (lf 132503030833321) (lf 132503030833321)) (node (lf 5973401623) (lf 1022408384810631188) (lf 5973401623) (lf 5973401623)) (node (lf 16712114405) (lf 1153029266276384782) (lf 16712114405) (lf 16712114405))) (node (node (lf 2214846479) (lf 1089620) (lf 2214846479) (lf 2214846479)) (node (lf 1107989974287270038) (lf 102261024522298) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288977) (lf 1022435873675477028) (lf 6510288977) (lf 6510288977)) (node (lf 141304224719037) (lf 7969714098252183502870) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1384581) (lf 3326247) (lf 7969849211738563002400) (lf 1384581)) (node (lf 2751782949) (lf 126452897726560) (lf 2751782949) (lf 2751782949)) (node (lf 14161633475) (lf 981896874993238092) (lf 14161633475) (lf 14161633475)) (node (lf 1958091) (lf 140752723837016) (lf 1958091) (lf 1958091))) (node (node (lf 11879587985) (lf 3318163) (lf 1153030368069730352) (lf 11879587985)) (node (lf 8707709976289488437388) (lf 9372026940224896368670) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513101) (lf 1080989262411497568) (lf 15906513101) (lf 15906513101)) (node (lf 132507057660081) (lf 7674512145478718750734) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404368998033136959498) (lf 11543814188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12148170899) (lf 12080382004) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 1022413882503069718) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 6051252713483388846100) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014166282391) (lf 15436144742) (lf 105014166282391) (lf 105014166282391)) (node (lf 136901614280857) (lf 13690994764) (lf 136901614280857) (lf 136901614280857)) (node (lf 107598678076773038304280644) (lf 1022418282294476848) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141304224751857) (lf 8560226081394077073430) (lf 141304224751857) (lf 141304224751857))))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1153024869035114522) (lf 1597573)) (node (lf 10805829785) (lf 1144026464464650316) (lf 10805829785) (lf 10805829785)) (node (lf 9224227824150619963546) (lf 15301640276) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266394310) (lf 1022435875017654328) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1155085) (lf 3359035) (lf 1153018272636338212) (lf 1155085)) (node (lf 8560118009301034123428) (lf 8412526032412612132894) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821732469624815622) (lf 1026938369496236110) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16980517101) (lf 7674521151578461880332) (lf 16980517101) (lf 16980517101))) (node (node (lf 10182981044251920580612) (lf 3375473) (lf 7674737350748855124028) (lf 10182981044251920580612)) (node (lf 131403519221903) (lf 139649520484396) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192721) (lf 846753702403866636) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023669) (lf 6125039686479826386958) (lf 2023669) (lf 2023669))) (node (node (lf 12684894363) (lf 98965106835508) (lf 12684894363) (lf 12684894363)) (node (lf 101716973625493) (lf 1080962874132398132) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569931) (lf 1022435873004388378) (lf 14698569931) (lf 14698569931)) (node (lf 136905641107641) (lf 7674692292762348781588) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1220741) (lf 3293461) (lf 1153011675298037792) (lf 1220741)) (node (lf 88253503491431971867082756) (lf 981902375437156438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139100905971885) (lf 126458467762266) (lf 139100905971885) (lf 139100905971885)) (node (lf 108807456308923179341512744) (lf 1130531062436134972) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 81605370723237347941498886) (lf 3162439) (lf 6936768496512700645414) (lf 81605370723237347941498886)) (node (lf 6862972516324592599178) (lf 139648580960286) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5973352521) (lf 1144040757645852750) (lf 5973352521) (lf 5973352521)) (node (lf 7449927727) (lf 6936696424625011425292) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 3219847) (lf 8560226106682844512324) (lf 14429642899)) (node (lf 62125695672337) (lf 11677581358) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 846754801915494414) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 7674638246268285353998) (lf 2007157) (lf 2007157))) (node (node (lf 1548437) (lf 102263641866298) (lf 1548437) (lf 1548437)) (node (lf 16577454265) (lf 12483035194) (lf 16577454265) (lf 16577454265)) (node (lf 6510207007) (lf 1044959918857977888) (lf 6510207007) (lf 6510207007)) (node (lf 2072827) (lf 7674539171474529533974) (lf 2072827) (lf 2072827)))) (node (node (node (lf 204817) (lf 3326241) (lf 7674674284960909033504) (lf 204817)) (node (lf 56628003266595) (lf 119855827910746) (lf 56628003266595) (lf 56628003266595)) (node (lf 17114325167) (lf 131956831289446) (lf 17114325167) (lf 17114325167)) (node (lf 909421) (lf 1022435875957178438) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3375445) (lf 7010609521500759752752) (lf 3288473613)) (node (lf 130304007577765) (lf 1080950779504394270) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124497688531386436) (lf 9371927891819419615318) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 111225344864161882050265136) (lf 7674692288364302270476) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12416393367) (lf 10604306462) (lf 12416393367) (lf 12416393367)) (node (lf 8855234388183685070992) (lf 1035923578652573742) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311441748119) (lf 1022420479438716948) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443547829) (lf 1153035863346249742) (lf 16443547829) (lf 16443547829))) (node (node (lf 2080595991) (lf 14630469637) (lf 2080595991) (lf 2080595991)) (node (lf 1515577) (lf 981886979791339578) (lf 1515577) (lf 1515577)) (node (lf 1585320401054597152) (lf 1022413883576811558) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 2089087) (lf 6936768487716607623190) (lf 2089087) (lf 2089087)))) (node (node (node (lf 756688309946728580) (lf 3522861) (lf 7674728328156437577760) (lf 756688309946728580)) (node (lf 3288670245) (lf 138547525812320) (lf 3288670245) (lf 3288670245)) (node (lf 55530505183301) (lf 1135019264605536332) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056395) (lf 5682236762817187397644) (lf 2056395) (lf 2056395))) (node (node (lf 1204243) (lf 3391845) (lf 1153040263674527792) (lf 1204243)) (node (lf 26941189349391) (lf 8043591158634331406380) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758931085) (lf 1144040757645852768) (lf 13758931085) (lf 13758931085)) (node (lf 141303419117745) (lf 6124994650483552600078) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14698143899) (lf 981879285692973100) (lf 14698143899) (lf 14698143899)) (node (lf 12550824099) (lf 138550545711156) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 1022425977131155478) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023655) (lf 7010483405318030360596) (lf 2023655) (lf 2023655))) (node (node (lf 105014032031887) (lf 16643981317) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638710399003) (lf 136353133035596) (lf 34638710399003) (lf 34638710399003)) (node (lf 130307766132901) (lf 1022425978875985968) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304291852528) (lf 6493974574551758274586) (lf 141304291852528) (lf 141304291852528)))))))
set_option maxRecDepth 524288 in
private def p37755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x464462d87c51c8a327c1ac8cdca323219429186810cea1f143838c5b1c8a327c07a82f319bb2f042158b16993f27b44f8807e94df03e403f4a6390ca148c39487210f56194c7228a6f14c610a462d4a6f8f8a2f02531c7350e422de41d68c5b007e1a0421589f1162e01fc1ac8a6181620bca432c5230e6a1ca43e28721143a193472288650f5a38940b383ad1ade0e1c5bc48658c9a316c3268864943b1ca439087a902da1eaa432d19108522f02291d2670e421ca443287ab0ca6494c33a86d514c6327c53087071ce228740728cdd14de29cc03f80ed0a46342e2838d4e99bb176c7384c2f904224fc4224a618ca61f0c61785ad0a5216cc5304c9f94c61c8439488650f56192c3d6925300de162c0b08d890f8612b47328c9f0ab6337267cc4ad0a063992291ce710f8619fc2d681ad09b207046d28d310a02021424880a508da2084732893f0966235c2914a63a4a61f0462e4a6194c6298403f4c9f8b8a172464f4ce980d60904657d193102930be3e187c1195e33e42e48ce890cb21943d39253185e342a933c1b91b85342e33a87071cf2307c0df8d6f0a92397402184f10929206640c811f123a20f2617d25310ca1bf450e8d0b18b610946175255a4aa205a932c8eb24ab24c446c4c2f8f4e192c14e86270f6a27c462a8c2f12a225043e687cf0e9a49548c8926186b201fa617c7c118ba1da435d87c3187a1ccc39489070c2a125c2e2856b185d2876738867f008600f42808e5d1a62136c50e4865a4a61ca433a87210daa1e0c38187010f520a6407d816d1cfa498416082e105b634c46ee803505064994322890f127e219412082271bea27b48d35265896e12f47328e5d00aa498e021807ea4c31f1492fc3ef0889497641788679262219a929c7310cea1f14390864d24a61c0c30582db0889496e077807ea4b30704178525782da01fa92acc5b0d322c5a929c7310e521d6432687ab073a182a205c2a50856102a928c351249f1b2c197524d8a7611d4253516982fa10e48b4521587020dfc90348f58f821b4490a48a7914e22c447a524b81ee088a46ac8fb11a9492607d807ea48f22c4453490b924e242a8f3c66723ce22924a7c94f113e1f863dc87e10e2e101a922d1811281490e336866908c2456a920c0fb0a6548fe90186848c33179430c523d81da032a91dd15924730a641fc484f927a213a91bc85d239b4734035523590b6225e4988896913723dc44d52338c3a1962918c13500fd48be48c8666a45b1b243f3432b8d960caa904c7790fcd250e3e2873b06fe0e0490485a4901b20344a1522b8a261b82914c37923e5489e15b8684a44b481c342522382fa4872910c7c5056e1164368841b0e5e1fba47cc6af11f1487e158843911f302cc17948f192a223c2407c80f11f1473e03591cf07d147963e2837923c948763e2837908a610721b0c7c508b61fba1aec36100f60d72408c78102820f722b9c8f11022247c370456d8ae61cb42b6521b8f721f248f892198f721da435d87e08fa71a5c3a587d2a42f1fcc3f4521588b21fa2909c45f0fd14846148828b0c15245e2f685f104e5245640889150ccd2206333830b122e2514440520f8cce25044a88914a41b1a8c8d682ef06a209ca905c4d52413134c019520789a213340195205813611dc08b8032a40717bc2f88032a40314ec2d251ff9292233e49388cea3fb1b748fdc943128a24828fcc7b90fc147de2f5875b0d4a182a8fac5eb0d5246a28f9c78102820f5a8f8d1d7129d47be39d8574a3db10e420d5167a2ce199a30cc4990c3147ae0798362a3d3199c47991e7924e24628f2c4530835478e05982f4a3c314ec3c091df828215d28eec16d07f1476e29d8574a3b305f421151d792a22502441c9271105475606880cf004e01e40a151d3820e04a28e8c3e700d6473e44c91cd923a20628e5c37d0e7a044c1eb461b88da12a218cc0530c360c6413951c980820a2c1168256876700ec0a9854902450ea61d487270765471e0a78103023a085c8e2c839238724fc42c51c181ba084a086c10d02161cf28dfc373083546f63c08142a3770dc41eb515d8efe457282bd1bb209e0a2482b51bb850a0a1c83151b9807e059403f51b7845a0954129875f075946d61168254a3670a5c32c51b180a60ab41578272a35f41cc25b9078a35b0a3414582eea35746ac84084b9211541f683e90870962420283ec4b7097a41f28d5c4c1097a41fa8d4c7c505621a128d3c053051e01fa8d2c28507c1468e15686af2343133c342519f8df214ca8cec05500fd466e84886d9211946661708364a32f17b43e087770e7946563d186f90cb5464e49f8864a3230fdc3268b78a31f05a41114001801e000c000806b0936204c45fc93d117d1f4640889410fa1463615882f5035610828c5c7bf0d4a1d6c3ee518980f2163a8c3c8d10cce203c48d5185831a064401951838a761f0c2d284d3095146064a8889ea2ff0504106517d8a22131c271515fa2be16928b5c5e30ea21a548b5517b828215ba8bcc207063608128bbc5eb0c1145d64238931105d45ce3c0873ca2e31d3434c842d0f9545be4a988a1928a22828b6c369080d45ae11e85fca2d30ac420f5167928a245a8b2c46d0eae12428b1c7bb02e6102a8b0c951129d457e2a08543006545762f686cf04e218928adc77b0fdd456603c807d06c9) (ReplayFast.packedGroup 6 0x1edc4a7528182a2474293fc7250abe1eb2446c5e311fa22342fc838f0c4e0f7c3d552778e921a443e5c7b70f9547b62f691d89cbb0ac41784599a3da16647128a0700861824020838313da25dc216823d24ee397247ac76f11e949de2cc8225056e0de4228841b035a108a935c38f059a49a6448887d924e21f292ad0b11f4a0e2488345998b3247b653189968f9b1edc3e6516d855245b28ecc64b0ee219fa85ac2d30d09166602186090b3227b243dc25d066a0c2a2ccc775140e0e0c0398077044a16641ad91d710f611140208977085a08f4858487b80e601dc1ad86910bc61d341bc9191141a25dc216823d131627d436182a30ed242d4223844f12b6476433c87030c4e17e447e890112a224e4483887b0c2e0c0416650b5808242d4229911712b5475e32586c70e05464622a8734a22f17544e74599940e1a443ba874d0f6e08942cc8735141a262c8f689b708520aa41b4844b2321253e3e591d7129d444e889911691a7249c46951138bea444a8f6c379056247b22ccca07088e1a443a687b7131616644db842905520da48c8c4070fa31f4444f4e798a9249da531c75914c5166601e80410b31399601f804106e610dc1d84903871e240c49388909cbb11148584e25807a01041a882ad05e137761668901127221ea698c6790e0d33e644188a494c700fc020837107de0eba4bfc23d1b9925ee13b8df091d749ac035483986260c6c211482180d649ac05448178d960adc22883328b330ac42cc47b580e601dc1ad47358d921fa233fc6c70c4118262f586088ceb0de41ea46098eae1934304459988720bd2112c225007a01042cc87c10d0219d437e82f10e6a19fc4c447358f8619fc4bd85c912fd19fe01e80410cfd1ca649389028cff38446ee82c71a6119d6112803d008619fc280803d0086271c7388e5d09b634c22c4c931102e01aa293c8dd042a22bc42f45258a4a49540354523952a112c55142258a4e1c8439485990ca619d48c887070a46298c93492810c96189c2f987b50e6a1b543c18e711b8616243d3882100fe162c0b081671ade33e473284b31bea00dc6c480491c4a055473880e50cea1c1c47582c106a220e41128e791bba0a041c48caf80d632bc11f4e798e6a1ca4728d1c907b137d63a486910bc60ebc1d68237084a17e43e58d0b920224e44a348eb8f8a23aa67ccd6f006e039439a87c50e4212ac018846d1cba12e441c835104aa0ebc475c44524f2391241ccd89009238940aa82731bea09ec8e848219c4a055473880e501e603b41aa8d311a9e020c0238821017a20ae415893d10ae4702410c7c10f8a07140ea84651ca1162673887210e524a046e180e50f061eb473c84bf02ae177429288d911ae24c449f88eb104216242c38553107212ac2368e5d0076120c2a48d6f237206f40768d311a9e020c05248398aaa3992293c7210e521664329867523221c1c93492810c961b543c18e711b86039467c87ad1cf2055c2ee8527095a4a0c076927e8a4f39c473c84bf0e661ca42a9858711d623a4498893f11b220e42938d0b250615c4076928782be01fa685c4d90952186c0158e5d09b634c407980b503820b740de8e451bba35bc1c583b299f339c467c858b00fe03b46854cf999f239c2942c31504e54a0648c88650f5949be4738843927a210a432c16910c949a6027805524d21e9c9379283250124ae4a2892b0e394a0e7388e650a0a353a940c73300a201543948571144639e42ac8e64a4df01446c451918b3249bc8c85279a4f22c242148af8a4f310ac2168b6aa3231ca439091910f5a1bf4329927924ff0fcc03f527d8a92206640c806aa4f7085464fcc9f108d49e673c8e110e661ca4340867500a2013c02980551b12353c6fa832d1cca15c41818559131d49de938811f24eb23a4939c93f107149be291859914c6464437e862701a603d407c80ef24dd49c625d8588a4df1d2434885e30f6a384473c8dc31a62353c0ab80350106011c3e48949124e240c2fc85f704fe0b1c25d926d80d6028c935ca891029494e42d821ca3231f0c8c887a70ca6494c934c05300a21ca439a83d8a4cf0404097525380fe162c3e092532387470c2d785b10b66329a8e1d1c3196e170c67352538f861f049298ced24bf32a42e78cdaa4a71f0c3e08c9b195b337c2db8cac993716e42de8c9aa387171461651918a5216b273ec897110d38fe8e188209c63014402983dc925b24e4496871c9bcf24c44754ceb90ae337649e882a995708544758c9f9262216a531ca630f8231c2544c93f1041298e3e18a6319d616f46554a638b66314250ec5010b5924660b5886581ee01fa2ccc5230e621ca433a87210e061c043d58a1d053203ec2cc891900fe469c02a862110ca2a222ccc599123301040218e7d1bba17d472e45998e921a4407d87210e521eac50e85e30b31219673e8df50c2639922ccc6750e621ca48d38621053201fc02a87c5137227dc2cc835112f210ac92f8c9e8b331f0450887690d761f0c4f087c513721ed44c6844b05520fbc4cd842906d2101c45288a3124e24e448c892d0cce166438e45238e621ca433a87c50e42148c4328a630c9a1c0c38086090f56182c14c80fb008601fc8d380550c4228244dc89f7193e10ac214897904a2266a64fce3f1bce184c7184a638cea298c64f82990ca61c0a64fc8650a46)) (q (ReplayFast.packedGroup 6 0x4c5640d8940a46f48dc109531380fa1652988c741250948fe34182f2832f065c0ca8419247d4c3e0b58594a61b39f41a5530b80f214ca968c43925a10ba61748684a61349cc409530784a21aa430853058a6a152a981c3730e794c0640687c8a5ff1a443a487c8a5fb025406851bf856246fa97dc24705dd4be632487a8a5ef1cf497ac471091d4bce3bb86cd0fcd4bc645888d8a3e347c43e552ef8462094a976c8e512954bae077832ea5d310a420452e788da129a204c7cb248a1022471c8cf11c54b960e38feea5c7043c8de52e18e964a1296fc485115e01aa96ec8db12654ade35292b6a5b7024c06452d9901a24d296bc16d0b294b5614e8656a5a71d0c3158788a5a30ac421052cf886e1082966c81510da0982965c2b708354b2611e888ca58f024c06852c58cd245da1a4c81510ea0d22961c62b23331a4c8cc52c18d321f2a108c21123a14afe24185790a6a1d3c2a552bd900a20b295dc75907594ae6098884310154ade3ad9176a56b024c91e52b38126032a958c6d1255f1dbc3f352ad8da24822955c5f7251b152c4728904a50b1a5c3e4527f81de033a933c6ab0fb948be14291d0a42f0a4c12d52138eaa1eaa906c29b0cad478e3a285810f0d475640a8875069546de34b921aa333120c2fb51918afa1e1a8c6c29b0cb5460e07680cea2db05548e8515f8af61e1a446c751111914960268524904300d44104df58f6e37d24a8c7c52319251602792aa927f17ac946493d80a6483249cc7c322bd24de02091b6926301548c1492f8e5a49fa494c7c12321249e3e0921290731f1441c49258f7a45b248ec04924cd246e029928490cb0a64432440b8f7a102a489c05123a9244635791e2920f1f0490b48ff81e646622fbc5e30bed047601b811c8c2b179430a424180720902121c039048508fe01c823e890f00ec243448580761212244c03b0911029e01a80a6814700d405140a5806a0292054c035015104c60248130825f01240974133809204ca096c0490259048601b81208177011c05d40bf808e02fa05ec0470179030602380c084c7012c131426580960992130c04b04c109a60258268824700dc091448b8076122a122c0390489099e0258266823f00dc08f449d809a127224fc04d093d126e026849a8947013425144a1809a128230bc5e50c2d23364a288cc91f7251447f481b92a2206a46dc951120d202648e88089173247445c4873923a21ca434c91d10d1209648e8824911324744444831923a20c2462c91d11b5230e48e88c4900f24c440348b7926222da438c93110e1211e4988846907724c441d48b19262230a115c8b1045521fe458887e91cb23ec47248d191f62342480c927245d23de493892491df24e449b488f9272223a470c93911c122f649c8900915f22bc45e48dd915e244a464c8af11dd22d645788dc915b22bc464488b91ee244243cc8f7115921d647b888a90db23dc43a486b91ee21aa402c93f1009218649f88b490a324fc42842ab927a0aaa401c93d1005207649e886c8e3b24bc38e481b92521c72333c91b0ccd0aae43c82aa84572184115406b903a01aa40ac81b00d5204e40a806a9017204c03540179016005a404c809002d201e4038016900b201400b44078f7a101a207c7bd081d10263de8408881b1ef420647c98f6e1f223e7c7b70f9d16763dd859c8bf3178c2fc45fb8bc617ea2fec5e30bf911ce02a8472a52f013c94b47358f821cd291ec04f247919fe2f6867ea43f1abc90f42258f7e0892926c055249945a63e29168a4a30ab4928522d8f8248b2904c7c1241146f602891bc86330a3418c52118bd648428e9c03f23a5186e02a861aa4031f0c90051bf8f8a46fa8dac28b2369465614e919484e7014c13944af80aa12ba254c0550951129e02a84a6895b015425647eb8f821faa3f4c7c10fd11fb63e087ec8fcf1f043f347ef8f821fba8adc7c122b50956020825488471f1421145a58f86169211ac5f1046911e62f78478819b013c06640d1809e0342312c5ed0c49050e0288142819f013c06740c9809e0322065c04f019502d601e80b4825300fc094460b8bd6182a307c5eb0c1d188e2f686228c4317b4310461f8bda187a129c04104a5096e020825a84af010412b425980820962247c043091d124e02184928923010c24844958086125220dc7c5083510763e2841c883f1f1420f44218f8a10828b8c7b722e118362f5860c8c2317ac30847dd8f7e1f7294dc04f2535009602080248c131a743044e258d46389248bc053122d459602191649d9b0b241628ecc9007200c00b452581ce12cc29252ab81920254954c0970d094136035811d24e62052807d00f209a072479d52a79ec60724816489f913e25444998786a54b31a45a88339163912ae25585ef08ea1cf2951c73d02324a72950c67d057a0aec39e929f8a7a14fc019529d8cfa4a7273cc153007639e294ec67b013a480a94dc0ef252d11ce23984a8a5331c8c39587a8a52f025c06551d98bda09c48ec52958eae19343d452938d2a08f4166529186f2114c40847b38f664a3e02a856ca51b17c433e825705e14a261f992888f671dcc2b6856f08ea12a23d8c7b10e3e1eca945c16102be1eb2944c3f100fd40163ba865307e21eaa012c071004a095a794cf291fa2076c80247d18f6e1f42941c6910e920aa422586c3129f) (q (ReplayFast.packedGroup 6 0xd040518a891109519647d8786a8c71e24a30c8ef1245517e1bc841aa8bb1b24904471d92021c72a2dd2f5091e11b42b548f38e5223caa2cc8d11209515e14b825aa8ab19243d754538f821dec9f65451854a101aa27c6370bf223ec3c445f78c6e17da47dc8fb126951360b5944b81f2088aa24c377024a0eb2a23c2f705e6091c1598032a88b1dd41f791baa8871d3421487caa883059c2c7531d8d524c72a1fc74b0f9150f6a1b81610286157c1e49434a87711840a145998ca6166403f54398a62192c25654378222044ca1ac79d0f261cf2a19c30904c150c61c4823ea85f044c088873c906b22b441a542d82c2158c0a1542b8cd219dc280531f8cae4c7c32e452781ca149c290542986fe0aec2105427823a0f84a12c89b107d500e2588469023e500c24254238c26098aa10c843103a04b413081c505f20322a0fc03501c2202aa0ec7a307f1506e1cf8128a8331e9c32c86110f4e4fec34e8658a82f1d7c3085415915a2132a09c6cd0fdd0d1640a88750689504624288af1051503e03e8592a81b43dc2848f40a81703d4298536980fa4da2a04c12d00220982a03c27d1041501636884630fd94cee357933aa80722bc420540183663e529ffc07b0a614ff63148486a7f71e9c32d51fd8d1647f29fcc5db21f94fde25b8588a7eb0dc49de51ef8f0205048f78810a7631dfc36782710c410f6e14080390092052c8e643d387b61cbc1e951af82a604042ac813095270ce4549507989fe123a838c0e9276113a62749079235e130425e907520e24fce23693daa7e318142484115822a1cf29f7c101023d4fb61b8873ca7d708c412b53e98c06095a9f3c06700c601a411f886b107e209c9f2c11d0016028a9b5c06700c60034008936aa7c7154c2c753e1904602a29efc3c507721cf29e6c3cb0e7941ce41180a289d341cc83b84e9279a16529b5c0a326d6047a9eec103023d13a6274907720e712ec83884b520e611b425f907527b713c424753d9801602929ebc24327a709949e8c81d10c54f1e435883ea0bb210c098504581064f1a81aca8910593dfe354868505b2182a274c4e900f2411483a8f7f20e212f49e990789eff13a4822907500f214b49e8803102c23f3c0b38f7f020205b482e807d00ce12349eb8823107604741c1838904ae40d29ebc16709d2411483a84f51d824f4424684d9006200ac973907302c23f3c7bf810102da417403c807d00ce018c05280a901060b047938255019640d40e283890ab64f5608e937b025d4f4627492e7235e411483a81611f9e059c7bf810102da4174033806300d24f2426c84f51d8212442f98605206a0e2408e883d104a21a4052800d04854f2603c852ca08b12cc25c907325ce41c2274c07909d214b483a84b3097241cc838856188da123a279c37d006513a69ea90710aa605847e781671efe04040b6905d00ce01a4274907509661304839907908da186c248861d0be618148229035044e0e24098824310d6212a274d3d520e205b40b0807909d213cc29893d1235e1584236861b09224f24363862107ae08cc037807500fa1c9c305837d06e200cc1598252a7ab01e425e84b920f241d49e9c53127a31be483d53cf810602fa9cfd39f105d4f1e05e93c710594f363d0907aa79704140bb812f108e214a9e4cdb31b6a14c429686a10d0a1b9c36384a9235d4f1e54480a4a78b02140518177109e207a3f0c08f01d2032a38cc7390e560f62389c7bd0e26240445289550fc11c4e3898719278747e48b7d16f080d4f061498256a3fb47f43e453bf852a09529dec77507a94eee07b918ea773073c0a493a3020a20bc423812ea76f181424a53b5a4f22dfc9d9cb1d084e2f229d8c08f01694ebe29d856e96372c6c2158bc6a75b44942ed906aa757197c8fc53a9903624ca9d3c10502594e9606c80d720a54e8e04580bca743039406d8f20a1db12fc25c90eca73f211c096539d806e00ec01c8f88a7371dfc3125399844e0992322c815111619129cbc73b0add4e5608c8032a727089c11f539185ba09529c7c38b1baa375c6d38dcf0bba39e29c6cd6b071637629c5c31b01da0d6a9c4c74924354e1e021803d0a014e163e283730eb2108433e873ca7071f141bc9172a6cf0de49b353818a6a15329bfc0eb019d4df608e937ba4e621129bcc1db1e4d4dde2d48c40990b1444642537587123af29b9c37907ad4dc614191cca5831d2c960536f86f211549aa9356a6db1a4c999536b904a20f29b4c07906c54d9e2289365856e108a9b1c4c909c94d863aa87a8a6bf4a8420d53438eea4d0a9aec37908a24cb29adc27107b94d660878142a65b0adc99692caa5770fbc95d4bd197aa14445e853578ef611543f453558cf2108a9a9c6ad0fb94d461bc873ca6871d649a1534f847a1d442fc534d8852249295dc37125754d2e3a587cca6931d743ee49278ef61b4449353478eaa1eb29a2c37b04e54d0e1f787aca6830dc41f783aaa67f0ab4179533d8ebe1cf299dc2ad0d094ce606e80a8a66f08f41c7532788aa0de43bd93270fd14cd636884590fdd4cce24185fca66310dc98d532f85260d8a996c1ad08454cae3be873ca6531d7c8bb53278cf2108c0d6841aa64b1dbc3f55323811e00ca990c6990f914c7e3b88624a63b0944305531b86e6107298cc4fd0d090c3605c86c506194c5e454883b0239) (ReplayFast.packedGroup 6 0x54de0a28157029e16546b4527da9fa49f46ad8d611aae356467d84bd0096038c1c195358b1222a4219527da9fa54cc038807d052a480c2ca8df71c2e378407f927d1c3d54ce2f585f104ae0e0ca999317020604046b8553380a2480c07f9316aa6321e4219552f8cfa54ac39b87390bd61c8c02991c924060eb41e08118aa3353f471e8dfb1c2a365c6af8e2b050e038c67d814f020612f41c1811d107a473402580491bca0f046bd4bb1a9fa1ce42f585f10e460f7c0aa83ad04ae00948e4807d04ea480c2ca80ff176238f46fd8d5f1c56379471c927d81c612f4025927c976305541ef94fd2a5e54c41c395151762356402584c301c6475436a940b2a3154c621988a9112e20ec1f4811d0f0a35a2a97c15529fa382472c8d6b1be239cc0718387023a012c25d9308aa5b03a404780c8aa57010401e82f4aa53053ca8b9317a62e10caa93d1cd0f0a549644c83e8aa4738f439c85eb0be21c8c1c183ab08664e444558d2d104a548606e951f810a028aa8ec5eb0be24f02a8dc1670b295466a7e85ed0bd619540ac9515009654646b38d6b1ab2130407386d923a954662f685eb0caa0e1c71e8e2b0f0a15246674bb19c3e38e41c38d68975f2ec45d75517aa2e357c1c28d54aa2f0e1c1c48dccaa2b37941c38d56aa270e1ca6f55119c6a177471c550f850609f46e2550d807600e46e7550b898212f472a4caf844e32baa84c4db104153fea7f8812aa0f03740728d28a80f012ca035503a9fa359c72a8d291bde053c25e80dd2a0554160a79503809609f4a80c5891026208c9f2d27327c953fe9398122a9fb00dc01d8d609c5f03b418d8362997717b471e8dfb1c5e1b6465d54f381ca053c01b883d107e473443c84c129e553ee01b904ca9f30e7c67d54c99cd2177473954ad80aa19f42f685ef095e502c17a82f300820a5407d94ad299201fa69dc04b008e34eaa7bc08f01990d1636c8344a9eb53d470482791be153d6143827d1bbd53ce2198e3c94e3012c5388df0a9e353bc6de85d71b7553be2ed85d91ccd53b66b485dd1acd53ae424812e8a4b140c01b85ed197636a46ef814f0a4953a62f68d6b1ace35646ab86d91ac632ee28186131975539e37e92d4a9bb037404294dc99af040c73c4cd380f601e41fc4ccf8bd617b466b8ccf0c52334aa72c12f24de1612630c62918c1538e2f585ed184a307c3158c20976318a45d854e181aa4732a6fcb7116f2120c5b654dd8146536e71f8214a9b3215ca6bc843025953562f585ed24bf0a7432c4cfb8bd617c492f4cf599ee33d431b8cfa99ef18ac3188cf6a9a7387470b84db1a3953462fa8db6a99f052409754cd809a01246bf54cb81c64752a64c15f298f1cac39b85ed0bde12a42b854c58e561ce42f685f104e6117c1eb54c38bd617c414b8256a5571a4c24192aaa983146c2418e54a97f396c2a48e76a97b36dc2a48dbca97717ac2f78490927f01cc03d80f501f624faa5bd4b71b5152e64458814a96f184c6dc434586060d12a5aca89014552ce73b8e6d0bba370298ec03f263952c639587390bda17c41eb83d908ba09caa57cdd91ad60e247104a7b83ea0f5a53acdc90bea385a538c5eb0bda29c453a862914f552862c494a0a95b05b403f8299052a0bc2a55c0f50a5952a639587390bda17c403e816d294b09cc1ec41918b9e2b420c6c191031a480a64ec5d51939497e14a825686d71f7c8e1925e854f36b46d383891aa5097e1a8870284730a34139422b854e097c11c836b04554c76084809124054bc62f585ed00fa195a919c52d0e0d3d5e3f9922c9e8f12647304f3b8dfa3cce07d85309df3061c0c1803297bf1d7c98e4bdd8b8a16cc5ee4bdb97b616e45ef43a780920e9c7864d4fa5e21482543c8151136469244ec64111ba22741f34a39a392527c300c6a922ed0e9e0258f3b009a3d6c6a783c11e8e18043ac86071ec21d7c3ac804b1e7601347ad94a71eae48cc7b18785150e28e47998549074e3be2303c1610ac61642300c04b1e760f047a38d4f009a3d6c8e98ef90c023d840b085630b2245943ab879d1eae4724a528f628c03474c77c804b1e760f047a38d4f0c0e15243008f568c0f012c79d89a107123ccc8e486030eae3d8c3c28a388c03474c77c8d4f009a3d6c8b2846d294e18043038f62a4670a449194a878f0a17d454354a788da1242303cd4f00963cec1e08f470f0a28e44d9854907123d5c79986070921529679983890bea26aa6a7c04b1e7601347ad8d4f1a9a0f441e594a50e7a11d425354a58ace15a439e54a3a4e60472a50c85b04354f368de93cca3a7056c8e9549f845a094a85fc309217d5276146829b0c45526e12b91c9052e1882a4cc37f0576106aa4bc611052e45daa4ac51b0a2e2d52a49c6a7091a1842a48c6af05e917de3a185f6a91f03cc07d8500a91b1e443cd873ca9171bdc3778684a9130144027820ca90f064c4a194858326520c21149438e76250aa41c68305760af449c548188aa456aa0ec29d02d25072a3fc7f328b951f60168256a8f71b1c32587008e171dd41eb47098e1619a4384547982ba050aa3bc7c925b21e1aa3ac6b10fd15186a3086da91b7236c4a05473929223dc36d49438b4a13544a154718a7615aa929c58924a54d463ba9350a8df189c36d546d8c6e1e1a9a8c7c526a151ae2679200a8d31fcc3ee546781be)))) (q (q (ReplayFast.packedGroup 6 0x22a426ec52b1b750ece356872308861f7433e85eb0bde0b042d5849309ba151c1d98db70ae606f4648457389ba110c1d985470d5a1c8c2d587dd0ae617ac2f784931b6e19f416081ab19230bcc68a88a91b762ec637f92409153136c07080a88ae713741d985eb0d5a1c8c22187dd0cfa17b42b98dbf2a6646cc17745738766110c0e180ab09ba17ac35685ab0bde124c33e952b0e6e1ce42b988a90232480c4d9c06f0b2922a62c68051027e480a2b9cd53297a538a219c5f517150ece3568723088616ac33e952b0fba1cac33987370e7217ac2f685f105821f1c3df81a1036e06cc17a82f3052654cca8e80f707060eb48c78169038a32441398363104a1bfc45583bd2546165421988a91076211c1d98d51174e35c21d9c5eb0bde124c1d98bb129c6272c24189f0886717ac2f784930ae626cc422884924e60ecc2198d251caa350404280e10a0e20c405e43b39cb235ac1d98e72936717ac2f78493176210cc6b589b31b092ec66b08d7d1367040c0a3812c8ae717ac2f784931b4210cc6cd454789ba1ab439184430b5619f4a9587dd0e5619cc2f585ed05821f1c41388791366333c17a82f3052654cca8e83830a8e06840d980f71b4215cc5d8918e8a8f0e0c2a34ccf835606dc6c549b3904620ec26e86ad08861f1c66781b7015606f46d88d53020626cc6d68cd1870e054408e49b382de19f4a958cd119f626cc1774cd19aa6040c6d8882710f2208c41d82c1070610c408e83ff028e36cc1de8d72999f333c0b7882710f213743568723088616ac33e952b0fba1cac33985eb0bda0b0417a82f31a2a15cc149951d2a6606cc0b480f7070634b41118bb199222ec2667c16f103e337441388790d5a1c8c22185ab0cfa54ac3ee872b0ce617ac2f685f10582027c04282f505e60a4ca8e9533070615cc1cf81c302d203dc11181c5192209cc1b18bb1104a1bfc6a58e6901aa141c05e4c9186a211743f787fe976303dc0b48223038a209c43c8823108e17ac2f784930bda17c43e38273104a22ac22385950866333c6b08ba7828e24f6080812c886710cca718d5f0a9238e2455c72b0e720f74718813b25392096395873903f207d41ee45738d5a19f422182f305ea54741c187230e72137416087c7075a06cc2a3c4331b6113762f586ad0e46110c2d585ef092616a433e952b0fba17b42f882c10f8e2ec4a99893d05ea0a4ca8e84dd034e0e7c09285471c7a365c7158d211c2a00ec25e80dd2a42055414488230b12012c0228de5253a0c5c13945478d5a110c33e893d05ea2ec4a8e87c70e461f742d585a9052613740d383830bd617bc24982c10a8e366c69280dd010a10cc05188251155151e3e382c108862ec42f685eb0d5a1c8c3ee95330cfa24f417a82932a3a16ac2d484dd034e0e7c2a383830bde124c5d386ff086622a44558897104a15cc6898d9d01ba136c05445738ae6055414483e08ae73474a6980dd010a029a2a3d5231b4113761c185ed0bd654cc10785ef09261ce439182c103860eb40b784dd0a8e15cc6488d25174f2e9c2f585ed19a132462f585ef092617b46488d61174e334662c8c57192b18c462a4c9199223252667ce47199b0ef46be4c95829e0374051800b262d15ce6968e5901ba324405484db0a5639a22a3c5ed0bd654cc2f882c10dfe0d444d782730a8e34b472c8e6901ba136c64a4547a9fa540c07285730a8e37a4a828d608a8f03942b984db0a8d15ce6878d19029e15ca2a3c0e50a8e343c64ac0a9192354c441345478bda053c2a38d190ae7012c13e95348a8f02a4411883b116e047400280131042121c31e862f192113762f685eb2a6617bc24985f1058238f46af8e2b1a4212f40a780dd09ba1bfc1a88e3504e6136ca038de489bb17ac2f784931c560cd42f68ba709ba151c64384db248238d22a3c5eb0bde124c7158ba70c6233dc666858125ae38e226ecba70bd617b46678d0519de322c68385470d6613242ce84db09ba15ca5d3c5ed174e333c2418c95191f18a46484ba78c6e18ac647848319a124f62f685eb0d5a1c8c22187dd176254cc2d585ef092619f4a95873905821f1c0d580ab037a0b741d8893d19d226cc5d39517175238f47158df10bea37326f8c5eb0bda2e925d4d5170e461ce41d8952901fe266c9014ba78bd617b470a8e211b9229d41c58ba5974a2ea43188ba699d317ac2f784931ac21c8c39c83b11366356ca8b94de93671cdc39c829907f201bc0af89ab8232480a49ec7230e72110c5d882dd0d5a06f41d881ab0bda17ac3ee95330b5619f42f882c10f8e0d5c37f893d135605140aa814f07f2356a4d5c5eb0bde124c4d7897b29fa26ac6aa8d6b1ac2355c6748d66935717ac2f78493135e25eca9b87230e720ec4a9e953b009626ac1c58dc4935f542c72c84b91cd126ae2f585ed009626cc4d589af0c5637c24bdd50f12f63762a9ec5eb0bde124c0728dd51caa0e2ca6f553ba9fa20548e6886b107a54ec1c5811d002208faa9dc7230e720ec46c7810327ba54a46e483f902da373c2a48dd6aa730e2c9c95537a9fa38f46e68d5f1c56379471a950f2a16053c674c5f50096089c0728ce8aa671bec32a4bb18bd61ab422185ab0bde124c33e952b0bda0b043e382f305de06ac05581bd2a5e46cc5d8527d82ae053c6b44bb197625464a7a953724fa38846b582952a65) (q (ReplayFast.packedGroup 6 0x1a7430555ab89ea02d2ad4c4f5091d045ea5c8640822b045c08a55a78106035405255a589b254baad1c6a70c15568616c8684802b0054120559f88d25582acec5032ac1566e07f8130ab33089c130559780f613e42965595807612e48e6559389e214b29dcc08b01ae05240e393b9279616c4aaf54dba9b60292a87c08b2a1d564601a80e52a630524a98558f8f2a1e7c08654ab89ea52aa82ec11f20ba20daac6c8ad00d5128645f84a0ab1712f491b5589aaea070aac3c6d50a55561607780caab07176c10e55818f321e3ca17557f838e0852abec0852ac555ee26c848eaaf3021407088eb2ac536461c483e885ef0e246c842ed85da19c417b55778106018c5449273014a11f408f557589f252aaab9c1312ae3505424f556f805e4fc2ab6c77f0cb155ae2ee821aa98305aca60556983560462ab3c0eb01951806129860104ad55960b687a70b215366a6c8212aa97552c08e533d86e24cf2ab1c0e109b60292a9dc0850149235e46c88d711622a24a9d95618966126aaafc149038e49ec097555d853a01faaadc16b01d6088aaacc16b0445555e1f395559136212a49ec147023e20dc421893caaa707bc9ac55518106035405e554fa85e050aaa6c213246b48d41f3554ba4e62164109554987920f3c39e554790b20872aa2c55b0935550e083820102850efe1df83b50e79550614b919c92e31dec3f5496f92e225bc03f553f853a0fe2a9dc00f01494fde02693f68743037ca9d401b8036008c03f40218032008403f439587420e5439e553d8966140c29053e595124f92a9dc151050a0b241c383e7284e225400594b4aa6f5094091553580f21652a98c049038e48daa97c0f90a5954a62378492a5bf013423492de87470e5412b439782520e5c1d1873caa47074ca675519829e4f72a8bc6050925545628381d70179544e18480baa93f0a2ca4f550f8a0a02f2a85c1db060602eaa82c07b016a00ac247550383b64e8a40cc037103153ee2348613093953ce0ff92daa9c70b8c1ae40a78106136c05354d382c24d62a60c03d01e201fa460c4b108d2126c2428861118152b6238849286270c4c18f8684a80f156409753bd82060e2408e538f84f60f8298bc603239149d602584b70c2620548e2c86d04c946ce01c814d0092130c9b84e4d829204140e3927b025936ce08f92750b09364614083e09aaf00ac0664d5184ee089c1214d3b853a0a543054d07812a0c4c0664d05842a471408f4cf7862e09cc01480cc99df00ec25d91cc99d3022c05d4ccf8eba1d6c12b49b18ab236124d6cd290bba34aa4d5cc490c52312a3e3c5d91ce515ce04992028a8f4e3471e44319b3e17746ce43b38cfa151a122c3ef19f504f621886ad0e46110c3ee83b30fe21fdc33e952b0e7217ac2f787c70b56124c09e824505ea547414992bb034e0e7c0928573253a268e02880530e3115ce076836306360c5c9de42458bd617bc249813d0cfa54ac39b87390e460b040d580b1015606f416e92d1076215cc4d19203023209143d283bd02762ddc4d68b6b13562e024d6c5d91c9926ae2268a9c934717ac2f78493134626b44d889a9133a502ca6042458e461ce41d889ab0bd617bc2498244975338742ee8e1e848b014490180ff0f0617ac2f6920d048926ae2f585ef0926537c6b04245829e047441e883f10d2226c1228dcd17523722122c24505020f92122ce2114ea0a0c122457385ba19f4a9587370e7232ec3d1857300a60f044d54cbbaa2e372470a838b1ab515ce64882dd2a2e53f4160897b0ae635ac6b08d571ab635542fa804b044e0a643d2824106c649f4431919305f22074409942301ca358ca568d668ae7502ca8b820f0f0654dc1c58d8f1b92040c3d2938e827b19f4a95872b0e6e1ce42f585f10e460b0417982ef035602ac0de952f29fa15cc67d94c304ae00943d794f5192201f4901940b0b1e03fc08c813d0ac653a43f08d3b199e1494a8a8387197638d2292d4f5041e37dc7108e1d1c321b642ed8524999f053c08e883d29e64734413c0d71a8d15cea7e87390e460e0c1d683df0f461e94a8c94f524fa324441385731bfa366c6f480e30206012ca7d4c91a81626ba2b9d27d29fa209c2b98d9f1b22364c2a4804b01c653fa413cd591aae038c02595348ae7040c98b443188621ab422183b30ae606cc95d45738cfa06dc2a3c2f52a3a0bca26ec6d91b7510ce6a981531b7910c62218db10d5a1c8c3ee83b30fee19f4a9585eb0bda17c42f782c10f8e16ac2498db7007613744138a8910f210cc0d381bd1b160bd41798d15052654741c1839f024a10c46d683ff1b66246c6d4804b04f6151c3d08dbf097a15cc409814b1ae60144717929c8ae7034c06a8363063634e22a3c72b0bd617b4391920d0f5d10ce26e8823107617ac2f784930cfa1ce43918d53086606ac17a82f32a3a0e0c1d687a51b7a52f40a9812289bb17ac2f784931b6e19f42a3843303560bd417992bb2a3910ce6a985eb0bde124c6db8db10f061ce43918d8b0386040c05584dd1b4e0ec41c585731b5a1e8c3d28dbf297a10ca2b9cdb107160544140811d107e226c1f244dd9aa617ac2f784931b6e36c416e952f1b5636a4025827909ba33eca898dac89bb354c6c581030bd617bc2498db70e721c8c1c183ad0f461e946df8dbd097a054ca7d80e709b9151e16081bd1a2a) (ReplayFast.packedGroup 6 0x14d449656918eea1d641f787aead1f222c320568d8bea121a967c373259d5a2e24195c8ad13064cb0d56878c4e11ec8bb568588ae107ab41c7710c3d4d8e2419362ad031c9c39787aeacff131c480567d8d8a2402b3dc05300aa1892b3cc68305e121ce13088731091167629b859cacef08b413956758d6618c43b28616ace71aa43065671817a59be6758214a9b7021406e94daa6fb4df4096566d82060472b35c0370076153a46cc8d9116e121ab34c6a70c194d561bc845526aa5202b12c4552c4924b62f2892cac230decb0856678a2657229b1c54f26c6046c04f81c2a6831d649a056658f220e5a918c45d26b503161048207018a48c2b31d45926c559862f286bd1201597e29d873cacbb1af448a565b8282081a8afc74522bd513e35b963ca2bf1d9c8af490380fa19722fcc68f047a18dca2785f90e2e240ab1ec5130db5229e453963c925b1db4496565984ba0f7c1ea56578d9a1ddc31052dd84ba0f7c96e563ba69258ea2cec4cb0b3947a63de8173099247a2b28c66f0d060bd2b1dc5eb0d5219b4b1d9650acab1b4422f915aaca7123ca0b5651891e19b2646c68d0d123232b27c02f0331593608a8198a3431a848d0564b8efa19fa03cc07d00f20d6ab24c4c709c947a68f4963cac8f3ffc0ef8fc8ac8b1a6c480564385320d6a8dfc24705e93c8e79281e91f993c160e981d71e093c0e7818fcb03d23c8a781c1d303ae3c0a21ac435237d48ae35b922aa02340448275641a906250c2105011839a40429b2c4230cf21a0c3f7872d0b49116622c936491e71d3c24188f32c7b14dcb1e563f8ee615baa27c689289d58f6264859c91e723cc2fe563b88de1a12b1cc6490ee21882b1bc24b00654b2e22892caac6b11bc24748b580d622d429041178982045ab19c167025158c602a84a5006558be33b85a4ac5b05840a1562b85360d929adc77f26b558a629b859cac4f03ec1b2447788ee1512a4bd4970cb645da908d21104e55896a2f867922b54b763b286b30c62185c96e878892571eec29b892a8c17484432d860aac470ccc0768364ac4305f4b0d561fa906250c21152c5a58a187ab0ec17d26cd586e1bc84530845586615b84570845585e351870690f71b1c382887b0cfd4bee15792faac2b189c36e5613820e050ab08c2b504da08d2905c6910e9217e21bbc73b06ee482c2d2560f84de08d2b06c6a305620bba9abd3570cf25762a49c9410cca524ab05c2ad0d461a12b04c4a722b952460c4837908414f06357949127820bcaa31d4630db9581e0bf85a490ff10b4151833922e24a4c43f894ca3e347c48fc5605a88649149a6545186d2109ca2855ef901221540bb535f8f8a4d7a0cbc7c5032d55de0a7957691af038446b52df89624b7a93ac27d24e90e5e0b283969a0b053c682542782a2509a7bfc5eb1efd4a863e292a0895701542555349887a4d22abfc4c32bdd4c163a59304aa07076ca8153b9820a4ee2aafc1052abd542e045950a97bb0524abf4bdb97ba2f6aa0cc29d2831471e01b91c6926f0a2c49b55fb829a57ea537c05114dd4ef60a893bcaa1f036ca87551581b65452a7dc4bd29f54cf62f5933ca80f0534a0340a781b6029aa9cc2772a7108ae2f1822a99ef03b467b5601829e047a822c0d52089508e13e9422a8630a04a1853fb853a4fea969c76525a557c60799600ab6b0a5caf853e9852e4fa2aa1c4d12b690e8e14a83a2a9ef056caa1539384ee4e4a49fc66b127d17de34485f6876719ac1d954a982c252a2a0dc16528354fd61f793f4a79f03549e7539185264e429d2c0db27494e8607393a0923b051c48e491b851a246a483c6c9120d23fe14c88fe92531dec49443a7808e0e9aa09c0e929ed4c1e3bb94128cdb1d7c98342258cda08928dac0412369576622a945ea67f0ddcaec5215a40e48540c084209b67054c6d9524786a24cfa3e6d247129a1f32ae9c76f2ba5580e110821f00fd524e8c08406a6931d7c128891129260acc157803306ee04941d8443f887e4d22453c8a70819197e32f86632785495e14c9256ac030a4c16e8364abff1bf414d865cab47123cad18490abfb12fc073880aabf715640828130a653094c9948254abf309f42fa95f7844e0902afac7570c15341e07680cd1a0e4aa205fc00f017d0c9615c8325255157ce30e84a8abe3181412b55ef851205642c455ed807622dc2c48009090957ae07692daabd338fc8e0536ba6d64f9aa1cc0790b1650e2674c1c919d1579e14b86052bce0b0412a803127e1579e54482970c0a019c03193e501520e0c26c82570062545aaf2c6690cf20bba444c88910b9578e3b98574abc303bc06655ab81ea56aaaefc29b2491577604d80990d09576e07c8532a31b1bf48c655d986ea00caaebc0ef0a5957563508684832b06540194a6f82ba29baae9c7f524594c0e3e29302aba31b4423187e8ab9f4b448d495cd830a060490155cb862603b44a255c9898e137aae3c5810f161c542a555c5a3f61b82ae1c5ef0bda1cdc39584a90ad5540ea818105273d0cc666e8843017a002c0964329866219e419455c188a64cc2adfc5e50d662452adec64927614b2e1bc92caab7703ac95955b98e765212adbc68b288556d605795b38566027249ec101127954f625c84690a0655129f7c14727dd235ea9e850311ad56c68e688ed0b0d56be544953aab5b))) (q (ReplayFast.packedGroup 6 0x10a45c05761a5b249dab8fc5eb2e3d5bce39c96f2ad9b1eecb66568d897a5a328d0c7c32341542e06c950a84331f0c10c536d8e9e4db2b50c67d2d4146663a79198991b1a2c646560f86f6583a9a7c695269d0e8e11883a291f71a54315934f11f64b4abafc6932ea55d7638f8f56aeb719a43ee53a98eee4ea2bacc50915995d5e18a96ce91c730f42d38bf889cb238c27256b5ad6a4bfabaac6a52ca55d4e241974aaea3191c306574f9292233cba5574d8c564b0c47d91e2ad6b18acb5a5187898e461aba5c5112b912ce6359863116715d2635b85170db55d1e35986daad6b4b648f1568781660bb2a30c4830a22131c15496b492572cf419c8b0a9037160429b87451256206a59cd46123c5237e5be8b3906722be240dc81b126a237cb4391e2ae8b317431b8c6aae8705fc10253d582024f52915c68d24555d062d98c40ae7f30242d98c0aae7b203497f425f8d461b2c12f573b8a2e1b829d5c51b0d1a1b82499c935126620348b093aaa9cb0534a725739845a56d2b3fc6972cfd5cde3de82a50d1e2402a36c74328d931e628b851b18f15cd628d8b82ae67038c91b443f8d5a10fab98c6cb065904869848120ae5f0ab4196572d85a20b7c34256378d3a1d7cb1b51f18cbe47c210cc5ed04315cae3518702ae1b1f44203441f8d8e5c321b0c41f0cf20d82995c68b0f91086629d932a842f085c02f8218a6034c0449a570d8d3a5c32b93c2a92dd14b06152842b258249142035645898e5912961c745258552660a087810e4a1c9ca4c515f8e8a14d48af571f8bda195473d571da36a0f629e1c44b0d860aa49e157078a764e0aa4cd71123e51c762e68ab2861f0c3c38e52dd8b9a2bba187c5a9061d1c7638e91bba93230ea483d18111f91c761878c532e4e0c3c3bd970708c2241c62692dd2dba2efcb2a8b470552302c3a2853709961c742e18c2c8e3b302c35b87bd08c21dec0a09307189617943b291bb2e3a1c7296ec68d2e3d46ee1b891bb25ba0f72b94c75d08821f72b83c30f0b525c1ab93c5a918755c7e2d58bf6ae3b0da45bb571583ae3d22b86c6470e055ba636284c7122959f6265967c861f0c3c6285485993e04ca98ac289246d100e33c82f2861f100cb8a830f0e8a314c3b19315088e2acc22e8b470d8647e44a9880d2e194c56187971f18a5100eb8a972708060de44f289e9290a2aca89bc26d07a9100eb9387832dd21634b8e87632e2a0c3c89b8c2d0a6a15ec2014e758e7613cc26985a488071edc3a28783177e1fec5598e7502fe169c8158bf708064c549425137add20c3c89b53aba7561f2289bc7830b1a1fec89b8c2cae4f5ba4b8e85d3185944de2bd9136ae4b123423c5723830e13542d256e98f065c54b74971d2e435c7c55956e9adf205fc0a096e8ae3f1754605571d861e314a31ec63d284d5c6e1449426ae331a8c179565d8bca5972b8bc5c515c55c56187971398765c0662994998b92302a965d2cb293209ca187c30f08aa5c02b88d2d70add5c2e1b497098552103299ec285150d0c3e3a297092e02111c22f8bbf18a22d1c18787cd16ed0c3e2308ab318a20c3c61685d118150c3e22f8b470552118455984470ef61f0429d933d18924bfc4a48c0b11061d1405c86c52e160c3c31386370c560974626867f18955c2e39491992e155c3e8e981c2ae1b4a14b85c5a717ed4b0621592c0ae135c042309707ae0a30ea3e6c4290f995c1655985cb18155c0e3448900ae031e0cb7fc77b2dc95a4eb49894699ef0a3467b56fd88925812b79c7230bd646d41d54b85ade62e12b7dc18925a15be63c0853b22f55bde118873c89e70dec27956f5a41205fcb7a53338d264ccaa95c68309a61354a958032adeb19dc90056f3973e144c5c356f18ef21cf2b1bd6532c6d5bbe1cc873caddb06b42d256e58fd65b943f756eb808200fc1d847138d82131c38956e9a61e081ab73c7790fdd5b963648800adc75b2440096e18d92456a999c3df09061d1445e88e12666466411b87850752046c2a8561382b6584a8bfc45d22fd336e2e98cdaadbf1a5cb0256dd8876488ab6dc6c323f132763bf867e832332742e98190993b327457156d78d865b6a8d1c7c30d96468a654d6d72dba17542e68ca8adbb33b42e58cb6adb71b045ae47cd8f9a2492b6ccf5103ae41bab6bcaf315d2172456856d5a25644742a48fa4ab8305f4ae0560b8d96582ab69c7250ae95b462b7856d0a7a12a2b67c28d06b55b362f284cb2cb9489e3e086d1244d5b2e0c49330ad931de43f556c78f821b448d156c58ef611843f547358ef6118439a56c39ea207a47f6536588b6064c9b243618ef20d82b60c18908aa4cc2b5fc351055a23e2b5ec46122b54df6080814726f95aee15895d8ad730cd411b82ecad6f0ab4488490392061652093c371024e0fb41d653a98d9a187a8afc7672752457ab5ac6c5230f461cae456b38ef25aaab29c04300821842b1bd6372ca55a7622d969cad63083c0e156af8ef215aab56c45b22d15aae36884630fdd082e230814104155aa60368032ad4f059409456a583120adc96756a38bca1af426589008a7f04fc29f8118ad0f5a1c2a556a18e560de4229961b031e38c40c59202a5431e04950569f82be48e2b4ec17d26615a6e1bb96998cf61cf2b4ac47d2d290dde1ba8376ad2f4cfc39e56958a32137ab49c74b0f6e) (q (ReplayFast.packedGroup 6 0x1b8c2df8c1c8dc71b8c8cc947706161a4411985e315862b2ca3089411926595454b490bad7a08ca460c93315bd1b8e2d38c1a8c2b10f4b4345f7ac5e1fba2cec59d2caa08ca2cecc1d0e7e0c2c4ab902328ee167456986370d2208cc37192ff1292251c394890b11ee23bc2fb8ff116c21b6c28d8b57230a320c46086148dc72d6c18589570dc651da5adc73f0616255c81194770b3a2b4c8a28b5a96c31ae45ad46e38c6e1abc21e80b325fe252439488f70bee482c371847b046e1434b28850095a718dc34892450d221edc2f18cc517ae2b4c5b0459d8b4e0c2c4ab947718e6167431b86911902491692297488b3b1a442ce8921101a4c42639d47712ae0c2c31b869118e6136464c8b5b2cb2146c35c947298e7169c6394ad3acfa2b4a922d73d124146668118bb8881710ac2059191a48a49da20cc4192905408e11996c1204545168a28b0ea047306c119969d155a16d460e4ff18ece46422cec6b72c7908ce119859d185118563b286bf0c292ffe3498bff23313356351924699271ef4b93459d8b3a0c2cbc0861f06165e0466a823312ae592c649830f19ff1d94b5a4715a3321ca449d858123c61c549554cd9845e0afa66ac5a70466586a65fc4eb0e01325e0e085008c3f5e0c8cc459d92ae0c2c31b82330c3e5e042ce8c9719b21a449708949119e3304ba9830e8c3f167418597810d22255c31582330c3e324c66a8cff287e25244679753197d187e30f823318511d7e380870301f614b230fc75f0e3e1b1c313861f294e1674b25830b2f021a444ab875907061cfc241830f2a9650fc982894711c223bcae393332f0e3fc40d681b92046073484157878eb21d743fd561b98a6311c5a4c5b1182d16762d3830b2f021a443db86270466178cbc38c29188e4bfc9d8894912822d4c4788c170b3a172cb3e8b4902de2afc5e582a12c355e2e87885f5213d5e1e18589570c5608cc632578581da0c5cb67578184661d7463855bb83e256eab25c233180646168c286cd2d7a2aa28c2c957230a51b61878bf0a30b16fc5f751458c6e1ae419c91fc8467255cbc0978b04651e1e49891e084675e1cbc2978112ae1d8c3ef830b0ebe1d643ae83830e7e1c8c38f830f2a961fec2de85b9182a273c4e98c070d2250fcb5a8947181e2384477878728da1e2c3138c112c961b1c30f94a7094a3fc45f791a1046646127f8c4830aa245140a8860727aa3fc2bc4cc072f122fbabc3d78112ae5e1c555578b8b820c3abc4c57b26095e16bc289572f023024bc3c5bd061d4c1624192e125da4c12590c45d16415e164ab97810b660c3abc1cd0b25c15e0660e977d8b7a3012b1ec6372c7946162679185240159d6aa5878aacb34c44639554b8b020c3aa3bc75d184d5186348943f1559255eaa589570eb216f460953818d2250fa5ffd4592ea52d3e2bc938092af1d646378759189e51dc61289572cb25df418586910f6e178cb2a85a7169e51845ff495792ae59d2bbfc483230d5df6bbe875912ae5e14621577d8eb22f1ab3ec2a92cf95c6e24186932e3514d629a977ca227444c854577d8af2152ab8dc511230d5b2e4348898a9331d64a4c56758eb2310a8ffc689090647fc97056598eb2304aaa5c759189d51de3ac875d18d94d8e314913ea3ff47fcb33535ba332342c3e551b78af243fa5a4c7b70bc659f4569c94925fd255e3ac8c4f12ab16c4609493390025b12471c1031107053caa5487b8a6e4d8a185c7590ebe0c2c62c4789ac5e5af2185c30b0ebe307a30bc94711de252448587650e7e1c9c38f86172cb21e222a6c6cb23410c2ebbe88e30a9a1d8c187830b0d1650fc4a388ef23c6189c9d8888286170c2c3af8b492efa1534187887b0e7e4c84970875f0b661c8cbbf487b90f6220e185978090f715343b1830f128e23bc8f186272762238a185d77d0a9a0c3c361876315a647e44a9880d287e1a2c34386630e7e4c844ab880f12aa220c2c089330f16478c144862711c61d7c1c1871f18ae21ec33f850d04ba177c185815501c65e22569c54d088e113c225854d061e16cc3af85bd15a630f45e089f113da521a2a6c54d061d1c6e345943e8a9b1d7cbc3978311c6103e36696bc86df16044a3894111c223bc8c0840f0e361c5c1b7854d23c65c6c3c54b21a6b6181c8ae48e3861e51dc3af8c5d2cea1d7cbbe8c550e7e16cc5908bc1089646dc4714b218ebe5df4b3a8c550eca16cc35f873f2d96254c40692e1264230f43938b20ad9747e461e84472d955e2698691a496435bec2d38b20a8ef0c3c3af947718ae1b243af96bd2f0f2ad42df8c0ca8ef1604bbe875f0e7e51dc62a57858e4e1c9421b818908421a0c2d25675acea0c3abc0c75f169159d6b3a97812f071d7c62e57818ebe16f4606577f962e315c61e91a317f159d63af9655169151de3b2868b0c6251da46dc68b2cea236c3e4577d8ebe1d7462d54b98c9a1c22321d4b90c855ae63b987ae8dc71a2c31b920b2d721b8a530c6a314c15936aee964caef703dc1b25779a31214b2b7fc4612dfd5dde3b787ee995f09dc6575409908e21c4a045775810602eabb9c4d90ac15dc664f8ba6aedf1e7c2af873caedb43fc7ca854921e10ade21c82b68243054c0818120aed703cc1b25663a332120cb315769a2e22c7ab42c12903850ade15b817d2d095d9e9058d0b25fd5d964759520aec7) (ReplayFast.packedGroup 6 0xa1449191d1097e1b6a95ec72b0e6e1ce4398872303ee07cc95152ab8bd617b4949c07b0cad4a462208b80a48b0f94b659392a45317b42f784a8a3e317b42f5920d0ff331ac39587230ff21eac8f847f98ffe31ac39587230f061ebc53d87f8a2df06842104a7b8bd617b49148c5c8ff345bc3fc8c6b1c42376453d8d4b248a36fc0b592911c124a4c953cb5306722c7a949cd4b1c12036402382810ce619f4197832d08ba0f341118d8501f203c40a594bb1cd234b472c89af058e5422948c72b0e720d7407b924b06ca117413583d4a48b011c71087f91bb20a0401c80d702aa17ac9488c5c94f738843fc8dd9050200e48b785eb248a382453d8dbf02aa038c62e8a0f252330a48e884812976396253dc16b01d61cac39c822303f229ea934cc3918a616bc6235185a30a088a923c5eb18b949166fa835ca45318a4632521d8db23832543c2ef03760bc23fccc6b0bd617c45438259027a1fe439587230ffa1eaa3fcc7f923e317ac2f68c5d18ca18a4b8f4ac38e721cac1ea841501262b0c67f8464950f17ac2f88a87052609548b7c13d0ffa45ba8f2c72b0e7217b42f8827307aa2b0c2324df58e561ce418d831707a92a1e39c87231bea0eb41c1804118d619f42f5866b0be217bca2491e504aa0bcc47c81af0156124c0198a8700a653d28f2c7390e4637d4093838318d61cac03d8275051652ec1ea83d922e62a1e2f585ed18ba31945078a0b185218a47108e091b7e39640aa80e309022a1a8b9c1f7044537d6635872b0cd61c8c1d291730f565ca46fa519f8bd617c416d9199852609528c2c6730cfa1174a5881f5065d37d639c85eb0e4631746378c710c6e37d28b9c4410ff913766df84dd1b5545be39587230f5617ac73d974518dd458e339867b0e7219acae7514586d21d44152823d252649a41c750759b6e34946cd80dd029e5d92811c62d23a108e611c83d48ae7043c2b94ff18bd617b4148865699ff19cc33e826b065933e6a9a8530998b19c433c8702995f0374101c14f0425062e0c58203195d32f626484cb17dd105e07b9642857b0c3c627418f968a0ce4589418b8316080c229922902820de4948828f0f0238c40be837f0846063c95082bd0e4a1e7c2b89631037e14fa0c5c2030f020de42298e312452050490e91e526be062c392879f0ae1063eb0c837f04e5062e0c5818f04064a442299229051e105c15d9631259528d61878a34840705f422983790282586420e81b900e600641014cafa522114c914828f0f020de471881412b8205f466996190846580c15e8203819a080a656c4f322e5329634b87410c6251cc9424ca18ca601fa641cf5f0a124532640c7790a762d6a63fc06f2ba61652639c6cd0eee59ea5ebd2a721212f56325968296c30104aa04aeb9d9e3b9c1dd8ed894fb1d94ba64a2b94fa28ac5754b5b80a201542ba4aeb95d631ac57785bd15ad2bae63585c10baa32ca515ca7d18d62bac0c98b5b291228aca434b5b88a62baa5abd2bd017928ae51585bd14f12bae53e8beb17c616f45ea4adf8f020dec39e4a7d94fa2b7c22d8bc495cb05fc9004adf95722b5660885bf189929f656a8bc514fa06245644ad98bae41d253eca7d15b22b7c2e88ce295bf29f45778ad98b7e16dc5724a7d94fa2b5c2dd8ca294fb29e453e8aca95ab2f142fbc19326ca1cbc39d85f693af275c4ed807e95a7020cb384acb8312587a564d2010cee5b9a29cc539125902fe0358589115a20bc05f849c958b10ac152844b0e1b1b0c3864ac387aa07f41ec42198f0e086490084d51ce91db61b4874d2e191c4638887ca8c331db430c4aa582e21f0c33d84d52d2d2a6e3e196990b492a5e0b887c30a761de4b4d920084df09bc9cd47d18bc65c0a186c2a9061a33e48b146618fa21032273c0f5233d1386273866109c1255e2f685eb0cb1253e9708d0b26d91c364a7870d0e2245ba386d1f90e1a253a499c68b0f95242e34596048ecf0a5c12a437f86fe0aec21146bd9fda073c7a846198d7a18623aec09100651cfe34893888cbf1f0cb2f459d8cbe47c4a4987ca86df05c4020803f075d0c2e8e18cac8467176c89841718b3a08cc4ab830f0b5e05c2119c90b1266169c4ab859d02e215ec2a9876706161d7439f82332f1232f463f862b28ca4b0a119c9570b3a05c42bd836f04660c2c3ae9185260a2b642dd830e92673024485c17112ae16742db830e919720ec403805b02390dbe119846106dd230640092f28eb3178cb8d46e38c6e18ac62f463d800e08fa30fc5a7177915460258cae82e3255c2ce8171061d0dbe3ac875d0e3e5b920b8c1710e3e1d7411987592dc905c637182330eba1154230845f02e20dbc5758a9b15b21d742ce8aa50616187c34985508c3f178c30f88cb2ea6154230fcc930aa3169c564436f95560c2c4ab859d19fe1a449c08949119e5d4c48585a7156105c62df88c10466117c22a84470dc6302418589570b3a4e044a388ef11c216041c1873f167e2edc154836f02e2169c5f784830c3e571c31e8550918316fc46046e38b3a08cc4ab830b0eba16d42d88933260e2a5c371949919fe328254bcad919fe2b52499c2330b6216d42308aaa9217592c56248c18eba3052371c75d293232922cec2330eb21d7438f859d08c25b922cecc1d155a16d42ce82330eb21d7437181c512161b2446046e3980a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e413582e114f60f542238351292619ec39b85ed08d611941b78a8f136a2a2c4c989c302821edc3a6934d06d25bb452c88a30a7229aa03cd49304d6268c39587390e4601e4222836f075e069409281bb253a37d4bc2947707a901e69ae87b500f2524c13589a3011a1fe4395867d0e7217ac2f68723086e1054211862f06b64e2c079929d020e04fc2f086fb0cb2163c3d6462f853606fc2f0441593461cac39c84152b9a0f5403996ce8bc352bc5c043e39b9a37ec1638d2086db37dc6e482c71a390d0e14082851b8d09ae11b808d0bd63174bb38c70849b4a2ca4941b18e561c8c3d786f90f5902363fc872b0e46189c638808d06da1e0c3d787ab248e178437f81b104d60932167d38107a909363fc86d50e561ce42f585ed0be23194317824d04aa46d403d82ce849b01044d185ed0be20b044968383049a253438c94b104e60be4a268dad1b560f8c73e8342929b0584537807f1b5a36ac069930d07c524b639587390bd617c412b91c9127e0b3e03e83d507b2190c8b994b684d71cac31387230f5e1fe43d586ff0daa1ce42f585ed0be209ac12b8259239209d416083d90c8631945078a0b0c5a102c0aa94cb125909ae39586270e461ebc3fc87ab0dfe1a4439c826b075a109493b894910fa0b3a496cdff0c26377a205cde10c263862167c7390e460eb421282370e5617ac21e91b5163e102c1ea809f059e0a941518bcb08a22d4a205cc530082268c39587390bd617c412a91b507aa0f64205892d0a7e04ec61c85bb157d24b639587370e721c8c94e8201157e2a6c492c5b5188d102e395873907b2268c2f885ef1586043c019426b8082268c39587390bd617c40b383a504d609548da8b1f07aa0f640839203124a069c223872b0cf61cdc33e9385013a2f2c100840b039a2afa492c72b0e6e1ce4391931d011e4e1467f846502822a6c934426b808219f433582f3049a03d403f41b18e56189c046872306da1ebc2f087f90f561bfc923878313461ce42f6892506de4d041d78167036209ac4a6807f04ea52eca868a75125a51924a6c9a30e561ce403d80f501de245c1ea83d9020e4a7420a91e484d71ce439183af02ce0dbc4d1826b00fe496c07a8125034a4a72492c7f90e561c8c313808d06da1eac2f086ff0f5e2534135892501f205ac8c249258c4e02343fc872b0e460db43d585e10dfe253413587af248e268c36a87390e6217b454382c11c4a24fc03f81450b16058425594bb299a543453a9465124a0a24a65862d18c909ae135829e950f31c4923872b0e46189c046836d0f561fe42f086ff131225349ae8444931319f433582ef131125363958627011a1c8c1b685e10ff21eac37f924718e219f4335894d150e06fc4c4cb8112ff103458f494d929a1cac313808d0e460db43d794a906da1fe439587230c4e02343d585e101f2088c37f89a3141a2e0403f96a119760a7c22281b514f525363fc872b0e46189c046836d0f56178437f92470f0617b4a5d950d14ea5194144892d82aa24940718c65141e408a492cdc70bea37f22f0d24706da1fe439587230c4e02343d78783134619cc33587052926058432185fd297617822fec5eb0be20104149926104a91786339866b0c4e1fe438289a30daa19ec39c85ed0be21784146827306a20d5403f836f136a4e1c5408989145e08f450f85111ba9178653a8627135e524c395873907aa17f42f046438bda17bc2b184ae8bfb03dc8b945e185125434a3281550bc2012c2fe8dd51ba2039430986428bfb17d41138e551ca6039493a45e19b8a17d46f4459bab9a108a235c9a30e561ce41a8835705c2245c98f83d4811b17b4923808d04551036216897e811b491c313866b0ff219cc04687030e0a31c433e824507de1e945c0839324ee45c421282ef163d0e4e5088a0d07de2e0412283df07222c7c49f92888723251c44789490e521d24348842d047a375c2fe83930a9230a2046c08d06db17ac62e85ed045731943158c6e811b284450685eb18ba0a643fc8c710f06189c12283ef07e652643d286ff06da0d4448b869107de0f7c5c08b5322c62f2cbb194430bda31944a6822b128246044a3888f12921afc5058a0f0e921a443db87390bc20da4b7e82a9124a10341c88abf1202111c0468103102230e4496846b0b3657ba1b6c33507be491c348874917022c7c216823d22e245141b68bcb1b4e5a84925532da65a11121b6c947111e2524394823d1bae37542fe838f072617741b68e78a9a3573421054998ce619ac38080fb2511524e39587390bda17c41eb891b0e3151de1008464a8cb53446d35461835e066c94e5389aa2236c29c0d17307b14c7e395867d0e7219ac1788a7b06a20d5c1ec846523ca04ec100929c94f719f433582f106a20d5c48b49238712509a3ffc29716c24c7a3fcc7f918d617ac49187fd0ffe04f41f782450f46317453d8b1f1fe33fc45c053339ab215246fe4ff1847a3762491c7f918d629ec73d85eb0bda4b523fcc72b0e7217ac2f687230ff2195497889230f5a3fc499983d8a6cb376c70682c71a5d4cce62993330b1d4d7e6ed8e23071235b2999c14125972afc2df8c16a3e30a4448b49238bda17ac3fc86550f4247c43c1862718d61ce42f887230ffa04f43ec8767075631746328a0f14162c7c5c086890d6608f49a78dc91b8e375c45e8159067e) (ReplayFast.packedGroup 6 0x395c3d3925ea72b17ac2f686d50db239643d18654a70f07d411144359bd221bc39586730bd617c49c383bd0fde01e472d93951cb209f421a86131ca6518413082271b9e091414a8255027a1feaa30ce470e5619cc3f7807902be19f439c82f906120c042258d411bfa0a640769461084651960fd92daa8c326dc8ce44359c8e17b413382650602112c1138dfd1786373ca8e84350e294e5672d85eb0bda1e8c92f5387908a35f40a3810102624e162a985ed0bde156c2578e52a70307149c08d4101da0c6ca798d9b038e463c6db5381838a073c9dd8db6a6b7012c13e8812a63f012c0248de9078235f2167c25d263e03dc1ef872b0e720b3a98fc3df02ba1c62969c1b90fb94616969931f028a05540a58db71afa0144083918503ea492a98fc3df04ba4c7c38c52cd80964b3298fd35b25a600fc13d804b00a2041c9018081263e4e04966cdcf2a1a089c96653818bd617c49c88d25006a23ac905531f84ba1ce439583df07aa4b4c0ad80d3263e45cc6db535b8bd617b472d9247135e4d3e07d93338dfe14c2969c3df25b24b4a98fc0d701ba350469282010636023c06980c8a63b2a1c25b93018c86394a96cc7390e46467c1d6951ca5a735840a8827b1b9e089c1c48261103a224e44983e0a52305441f05275836636da826c101209949a60da8e2aa4c306dc692525987be09740958718a48f0a6c37d8656a427053c08e520b8e2a0b0405151fd8956394a8f2c27b04c146660bd92028c5b2c5c314862d23a934f606b80e31a79461601f9460a2c727b49a78976a0470a444ab50058c5618a46334de19bc2071c0e48d349fe31b748fd89329e8f1cac39187ab0f5a059c6504dd18df6374273ec6b323f9393e39585eb0bda1c8c90687aa9c3357b44114de19ae6076c69c4109807e17c42f78093021200ca6efc08528cd377610081189ba34aacb154d9381ae363e05d8d7199ba34de42b821299ff4a9c6354ac3958636e2632c2c710412b0e6d486131b7d2a1e25e84c31cad29d62ac95b0941f349469585491a1d25fe14c9626929b52f46a9493b8bea375a483ce7b1cb617d46ed47f9a8ca36fa23fd3331c0d0fae6b68cd71b45093666b8d92845719f439c94d0837717ac2f694e6811b07e48c7407980f21fe439586730cd602343fb8a11141a06ec3819499242506ee03c813d163e283450885eb0be202343fc87230fee401412a86730cd606ec383822b251203d49b2422b8ce619ac3fc8079011a1fdc0dd8707297604f458f8a0b141e283450885eb18ba17c4391900504aa1e0c39587ad049a08ac0b08a6f1702328411e80d30a52373c6e48da7180611fc1a1916c849b1fe433580790e4602343fb872b0c4e04f458f85eb18ba1f7439c83d70e32111c8f8845117964a449a7890728a106ee3fc808d0c4e17ac62e8079027a2c7c34a8a0d14221c8c3fb866b0fba109439581bb17020fac650928904991d0e14d89568e5319ac39181c10fb91c562f585f123310e4e6ea8d1709b6373a1c8cdab058a36c2115c079037719acb94408d8bda17ac62e822b18de17ac62e874300f2314c2d58c030e2a30a203cc5eb0bda01e41ef8c5d18e231943488749072210940468c6f129a1f2a046c391084a31c42f58c5d0d22283450881bb00f202343fc86730cd60fbc1f98ca10f4e1e8c5c083eb0e0e24fc1c9976887d70cd41ac8355163e2d4c11e934f054637721c8ca0d18e228442f58c5d037601e43fc83eb048a0fbc1f98ca117020e441ac897e872301e41f583ef170206ec3d3824518e217ac62e83df0cfa19ac1778b1f072245c21f5cc710bd631743a486910bda319403c83df18de4c0496941bb98e206ec03c808d0bd6317458f83eb19f63fc21f5c5ed18ca17ac62e81bb14ea01e41ef87390be21c8c1f783eb18de09541d892d3084a5d820ddc6730cf61ce43358a11141a573c53a807907be023439c85eb0bda1c8c62e8c6503760fbc63792d3127624d4394880d241649dc11b8425076106ee5e5808d2ec638f40dd81ad1b4106ee0468bcb2ec638f40dd81b91b7d06ee0468a751ad6040c71e807919f617ac62e87490d22283450882c1029e2a1c55f8ac31b0a06ec49e812d136a4d6c4228d2d15124ce2561c5ed18ca02342f78141187212bc7a38c16950f072c0e38e4f077a361253ac1bf011a19f439c8e3d14ea2a1c0d18421151f31c4545d76317952a1e046807919f6376471e867d0cd62a1a53ac08d1c7a01e433e866b073e31c46ec8a75150f34b417a82cb163d29d6508803f0cfa1ce42f885ef263a10845e5842b163e04940558032938719cc33587050f461c1a4dac0f305c206a422293672c85264e6908e2b09b638d24c4d4bf1ad9253696c92d28bc334546d582c71b4d11ae2f885ef00e65aa2135c255073a0bca03cc26b00f211ac39c87230bc206fc1d7492d9ae234dc0e78d8a917b0a44139462f9b1e364c1638d1283771cdc33e87390cd617c42f782f1037602ac0d493948bc309ac03c846b0cfa19ac92c8b8118e217ac62e808d163e4d3c29cc8bd128e45c2235c7390bd61c8c1d58c5d131231c203cc26b134619f439c85eb0cd61c8ca498079075631746388a0d170232ec083920308d6373411e8b1f01560bd2235cb81141a19cc33d87390cd65d8c2168bcb2b9e2c7a20acda71b5a0e146d8407980f210e439c872b0ff2)) (q (ReplayFast.packedGroup 6 0x37a418b80c886930bdc1a38348910f0a3418b8916869300dc17b8e550c5a024470b8151239a012c6f480050122385c2f583492392373c1c489988c5b12fc25993011cad0d261c1942685ef0bdc6cd81030122385c3168383069118b604882f71b36040c70b862d06930d24a134875810a037c051462d85ee366c0488e170692054408d80370bd617b42f885ef07120e1c6e78e2b25b2530c12c82e71bfa39641608d2501be547c316882285ef0bdc0d08db685ef024470b815102360bdc07180dd01ae37f46928d4125b200f40d4804f0ae632ec6be938503a64f5217bc0911c2e0d242f585f105ee0e0c1c483871b9e38ac020802504b2472417382c11bd2349443a80a30102480c08792591af921d643a8822869317ac2f6827505120a1472c8dfd0dfa195a17bc0911c2e05441a4821303b2391c0e285ed0be20bdc4118887127e26d448d8de9230a0be4af581d71a8126d6048811b0e721c8c1d78dcf1c2e05446fe89b5199a06ac6924ccd806e0b1c05193e512ea00349f38812936b19f433582f103520bba49fc091023617ac2f892d91bfa26d412c91c9058224fc6f4834105f20c0c96d8d40936b024408d8e1702a200dc39c85eb0be21c8c1d683e1284e2264002800b020247340d48d7d263a349472c80a305821d9a17bc09105ee385a1a4c0911c2e216c0608dcf10ea0e0c1a448758122385c08d92d91bfa0a140a880370bda17bca618e590c5b4fdca4c43498122385c08d80c11b9e4b646fe828510b60bde44b92908183216c44b809382a20bda048ce5b0122024c6db814f0692030401b85ed232a39646fe828701c64c7c33e85eb0cd617b40d581ad1a4a0bcc666862d16311ca60d68e2a886b020c05141bb85e21112049c1a1069102461a4843524e617ac2f880931a4a00f404893910352373c715838b033a36dc0a7811d01fe040490180511af9024e0608435151237740498d4101061ca405140939bba21d406081bb1cb20d2421a9273009e52f40498dcf050626d46db814f27ca047416080ff0202480c6be87b5263a5e1417c92cd1bd137761a480dd01aa36dc6a089b582d207c492548ff863653ca43ac38319f6373c1c58e2b035a0d22394c2c10e510d2647f88751b6e10d45448d9b0692349408180c124e6047402f95a52a7523fe43a8db7070633ec6e7838b037238aa43acd9b069234940608435151254841608ccd1bfa1ca614c80fb06ca1bfc72d43499b36040c98f80c1086a49cc3948db7029e04741c18cfb1b9e21d41a4827f050637f40dd8e5890eb030443a94771cb24c74a54487581ea00f472b8a8723fa12d472c815f1ca60a748ce47298e5237f443a9269020610d4939811d07060e2c67d8dce90eb05a406080f5007a10d48c981471afa469c5378de9052a373c0da8e2b058a54e2394c0c1007a040c21a927305321ca408e814714de35f2394c5f10bd64e446e7838b24d10d260608d9b020610d49398db7029e04741c18cfb1b9e0e2c71583491bfa23fc37f872913690d266db814f1b3600dc0718589105e0d246a08ce906060c146f483bb1c8d0d2601b8db7029e038c2c4885b1b3600f408d87370e7217c42f7804f011e00cc08c815f039a08542ec8e5b2426395a060c11b006e1cdc39c85f10bde3954a3080c11bd2012c1a388751bfa09e49058db7029e4984723834905f20c0c6a0804f272a41d401e80e9011e00cc6ee80c8a0eb4e5490580c11bd221d46fe82790096518401b8d25199a41d29cac8751bfa03046f4803700960d1c13c920b1b6e053c72a946124c2391c1a483031a820be49c0c1ff258d484e3d285948693395490994610691498613c804b06020d24909d3951cb5482e43a8dfd086a0d1c5449261199a547ca574ccd8bd617c416082c7277e373a43ac435232603046f48347151221d46a092131a4a020c6668db701460b0438a94b11b9d333643a8d41242634940418435018237a41a3804b28c239545448037029e482c6e795a704ee162442d882f270207546668e46a70302f42888214999b4e04666521390ea350414c80c11bd20d1c0259461006e17ac2f8939101e6373c13b921305c206a41ad8d9b05f2022c0da8db7029e07242c4882f0175484e2f885eb2722373c21a92731c560e2c0d581b71b3636dc081921290eb10d41a39273009e52f46e794b71b6e053c43a803d011e480c07f81c11c5652fe1c5811c90eb00dc0608de9086a464c1a394bd1b9e09dca30804b296e36dc0a78d2510ea38aca5f82c1035a41d2a5fcdcf04ee03b414c835b05f24b32a5ec04f053210d454485eb0be2010467d825527220e0c1608d2527ca547c0a38d9b0ae635f2a5bc435232603046f48dcf036e3494a58c1b91c5621d61659538868f395407080e51a4a06dc6db40c1a8c2395414789170182039c06d8dfd062e3502060c0c1078235f40a383bb1c8e4c7c01b91cd109252da060c28f122e0be41dd8e47078235f4a58884b109221d441883471bfa0c5c6a081e7018214149148e52868f0a3c48b82f90bd617b42f8827f050e373c72c824504aa195416086d5068d52de0f58ba6886b211421a94b187820eec6be8e47174e07440ee8db7295f06846cd54a98bda17bc8fe94771cb212dca4cc4a91ca551de14e87a712ad47f639587390e6217b43918e57096a531c8fe54618bd617b472a84bf135e) (q (ReplayFast.packedGroup 6 0x10420d8a84802f0b9c06e812b01ae34344438d192a0e33d469692291a4e184c02780910cfa1ce42f585ed1a26005c01f815b027634842108bc307fe348c100925b039a0a4c57a841b8bea345a09dc2e701ba04ac06b8d0d110e3464a838cf51a5a48a46938613012217ac2f6919f1a2e17d462a401781ba0b9c689812b01ae34344438d192a0e33d469692291a4e184c02780d3012217ac2f696b1233e345c2fa8017150a46e49018d23039604ec57a401785ce037409580d71a1a221c68c8d17044e0244a838cf51a5a343c08192291a4e184c234805900c600ec040841b1a46072c00b8809115a2154a7d849f0b8605da20dc09119ea34b468b85f51a1e1ce42f5872304020ef468e83af039a0e2454f42e78256039402f80d3012211ec2f585ed0be21c8c01e939123fa209c0e08dd5009e023c4438e35240637bc07f841b0bea39a40d58d9d1ca60b9c8dc8be91ace392c41f838b0396226c8e3938f1c3a5064a774e53a3fa209c027803d011e394c9014be99c6a00f4930441b81ca17c409585eb272247f46ea8827110e37bc113804f007a023c90180ff038238d402f867d0e72491c20d8be910c621a441e92591b02498617394bf1acd496602f806101a650825f4c22700c2034c2f58d5104820b042168427016a16ac5f45247825647f4413831b2825487611380612389484e029920ba4ae524a3aec05f00c61d728fec12b01ae47f4a0586ff1a9947f60d5804f007a023c901812b247a04ec72951b984020c6c0644e538e6e1ce48dc475d8eba04ba69ec469093521ce439812c8ebb2124461849a8257038c07287370e7234f47298e03009e023c01e92030eba04ac0d591b9837a04623aecd770eba1ce4391872b0e6e2a6c27c9071027a16b2135c275050e0a24141826b1bed08fe2f585ed047d4666071821ca32b1be42985185896647328b9c4b7239941d609192732a8d09ae33e85eb0cd617c46e3826b19f523fe07688fea06b56bc4094e739bd60f04a6648198206206272bc5eb0bda395c4ab4e5b8a524aaa72cc29d24c5395e0d886569cab19cc33e85ed0be20a3c13991a7077603ec97542e780a20b9a2c2c4bf0a4249942c248898392543a1a0c21d11120d02729c0e301ba346a723c1570292360a6f5c04d009637aa715c2bd183933260aa8e1e904f03944134cc7999218ac6634e17989e0c3c5c44dfd8e561ce42f685f104e60c8c1eb49b19ce626c47304df18dfe20025d7c7d910012eb62f68df1175e401431b8bac9beb0414a724de98bd617b49234ddd8706474a6e7cda7110e36a411380ff011e03a46a987370e7235cc08c81a9284236c441b94be9b6f0a748dc4baf8bda2ebc6f84d9b8ce617ac33585ed0caa1d0c3834d7f887a09526bec14727a935862de8ca886d716f41b54d418a12349a0bcc179233134de43688329a4b05748b94cf58bd617b437e920c812352ec0484ccd9cf648747364c9b99360daa4dac9b50aaa155c6bf49b59cbe156c6c1493f82ba554a3aec051021e1d72394d035014518b606e955e8ae31cac39b805100aa15c217bc2f7189d0d260279322868f210c69b42f78bd617b467a42e7820e480a11fc6f90ca902460488d61034e02446b0823f037a349211fcd9b0122358411f81670b2a1e0c0d98db7039a037472d87a10f4a396470b828902aa084c42b885b1086225c17383e9070604a211fc23f0122358472b85d924e908fe0488d61047e395c0d381bf036606f46cd8e2b1b6e34940e6815705ed04260278108868b17b42f784ae847f08fc0488d610e561cdc0b3858f16b649d40488d61037a34940b3858f0aa6069c6cd8595007e1ce439181cd01ba557c6be810723a64a740df925b1c560fd470b83ab02aa0a4ca6e82c91bf908fe11f8e55012235842ed9274847f02446b092751caa02446b080e5047e366c0e6834502aa385ca7c8dcf037e06f410b8e2b1a4a21641658a892a3d0d1611f8d9b039a02446b081bf037a38ac69282f7a9ba0b0416582c91b9e1c546fe42e78122358407f81071afa4e14a6742cf8b0a552c2c3423f8122069c6b04091847e024470b811b050a0a046fe92d91b9d08fe17b80911c2e054411f8d7d02020d1469282e7023a0d1c16742e78122385c2f585f107060e241c38dcf1c560b9c12c4345847e35f408082f71caa024470b81510bd60384167811d07060e246e791c90e310b3e08080491caa024470b8151006e17b42f78837107a210c8e684b31ca612bc2a98130847f0bdc72a80911c2e054401b80510c5a0d2441e82cf127e3504023881323260d146e78389277a04746cd80ff002208fc3ae8d2505961ca23aec5f10bde00f43ae434585ee3954167862d0122385c0a8893f1a820d2441e811b0e721c8c1a28383075a047408181ad1b350d16048811b25b237f40238e1702a200dc2f585f12392530c12c8de91cb20b041a2493f85ee39541678349107a18b402880911c2e054401b85eb0be224fc6fe89b51b9e01042b98d9b020604741c183872392530c12c8e2b1bd2396416082e726b634945448874936b0d2441e893f1bfa0bdc72a82cf0c5a01440488e1702a200dc1c493bd023a366c00280110ae6204c01e91931a4a0b1c11f493f8122385c08d92d91b9e4ef46cd81fb1bea57aa167c0911c2e034c07380db01c203946fe8d411a4a36dc167808f03ea) (ReplayFast.packedGroup 6 0xb0419c823d06be42725c5cb271419289626c85d300e601dc36a86370cba14cc5124b538a364262593c9e50b7a273a571c8f70082010cb29860f0d0e585254fc03f00820e141c38f8c950b00fc02090a707163e72540c369278529aea45850094bb10ec52cc69f0eaa29623afccbf0ebd29663fb87dc81430e140504a558082010cb34470d8852112c3864a538d8e2f52386c2a90e19292e34e8a4a949f112c9a64a4b8082010cba84a478c2e262a521c1711cc928fe2418a3ba2e2342c8b54a318ee2192c3d44a2f8e924a12514c69d0c190dbe1b8836e944f012495c4a25807a010c779914709b6455a511c51b28e5288634587ce943f077c77e4a1589b6569a509d0310716416a4ddd00326f23f3a4d2d03b211617d483f49838ede5aaa47ec1551f3120de3bc93ae8e531d9431891e28c2f01dc03a80730035173e34886991305016604180d50e525dd200dc05900fe006c47e805900fe007c41b845d0b9e05044d2861723c212a42f693b112fa2584a9f45cf8036016403f85cf153e28822e7c5bd0b9e290a00dc05900fe595451d883708ba016403f801f2caa006c0a086170b2a25f425491e111fa28bc54085b114d523f647e8a5d0b7a28924d2c78107ae0f4c39d8271131312a42ba497da76209c43d383d291fb16cc2e48a288c2f1e040a0856f2da21cec918401b80b201fc00d86172caa23f450f85cf142523f602c807f0036185cb2a89bb1462173c2d38a248c2f595450a89bb0b4e28fa00dc83700b201fc010801b11fa174c26c845d003e010402196552c12288c52c8a2114aa292c3608989149e389434e86092c6e25f4b29860d14a6185c4d249898ba6295434b86c10082010c28992e1194a25244c48a52944759545718a308c2f189c30b9170937726ec2e28a26937726ec52c48fd80b201fcb2a8a8511fa288c2dc85c514b9288e51f89bb8b92288247ed65500b201fc41b8a23150a1ee45938a21148e292c26384830d262d4c712897d1376597447e92c322d6294c53189a493770a84152968913752d4e5258a4714421364021852f0cae293c2899362964f595402c807f150a2b8e2e78a9f8b7228a2542ca59146328bc2db8a80944f16bc5404a23803e582241bc05900fe20dc4ad49898eae23dca37860e92df0da43a9869725d125863c0817106e2197a41bc059106e01fa465c48322d520deb2a9117145e16fc54048278d16486a2e9c75b2ea915ce0b883712dd50166b2a857314620154b2a857300a601644b7845d23de296c2db8a828ae715cc2e9845d2912209c51185c502fe289a413c5bd1013173c52245d38ba6258c2e789608ba7174c2ea8a228ae7015402980510f0215d439d853b07ba117423f89610b92259223fc5cd0b82297a02cc05500a2172c2e88a6d14b61e048ed405788d201ac45693e3093500562fa80152d19001e02b8009000e001400180590716232c839441b81de355c254436b806a011ca704349a8624f1c9de434596a606a62268b3a8277071c0a494d881430e247d14011802e004405081b71ae50426048847b1311028600881bd002206ac09d8011007a005c02f80d3012211ec39b87390bd617c408c80a10212354c69c810101b603646dd8dab272233d49098da70ff236a40e08db1071604749e38d508277004409d8349035206dc00b805f012236f46a98d8b0a9204046f0811f106e531c1a28843280e36e20d4c5f10bd64e44048847b0e46005c39c819d035236f46a98da71a7236c41d885490716036c5c58dbb19ea1fe21a4c5f1002217ac9c8801700be018439b8739014204640ce8dce82771cdc00880170e7204246d580d91a7255a40504109836e0042050c03d0be217bc1a44011802e017c048847b0cfa19ac08480df0276531c1a280111bfe36ac6bb8e070ab206cc0dc8d5908fe0bcc080940301422c9a008d4930276042406a801701a6024400888871a7234d46a4918f038a0b9c0d98d3285cf152449e4011a9260b9c67a813b298e0d1408480d5002e017c031806101a602441b5841b1b7a36a45618db908d2156424f9573118e00448e2441ba31e106c4128d4c8837463c14c872b0dfe25fc1b1813d2d561ff21b5d4930212035400b80d30e561ce46b9836b1a6904ee09d82e78212038406f8e0301aa351c44380171b76034c395873905ce0dae04683dc85cf042407080df2926380a09dc13b245205ac39587370aea163a09dc10901be005c0698dab0a621bfc6e04109821248a469341099a2202443958737092e11a40848d0f0202156c2ba813b05ce0dac68681e90a121d721b5c0d325650b9e09d855b012211a439587370e721c8c6898a9b03be1d7457185b115c104ee2ad809108d2125c00b8d150e5619cc39b87390e4607143ae8d411a1a07e40f887ef15360dac03c412b82d6163a084c0170366345200bc0630122037406b812b05ce541c6868cf5110e34b468c92291a4e11a430980171a2204246898105038e04ec20d849f282a533a20dd2291a4e154c2ac94411a5504ee17380dd002e3444031950701ae343409588871a3233d469692291a4e184c0848d13038e04ec0488469009e034c687841b0ab2482c6954109812248a469384690212343c0e9855b083755c448e401781ba0b9c095950719ea34b406b8d0d110e34649148d270c2604ec0278573002d04ee04885eb0bda)))) (q (q (ReplayFast.packedGroup 6 0x5c41d843ad82e20eb23b0c1710ec11c8639087230e4a1c7c1cb4a798eca2ce22fcc7470bf1298e3db967e8f9b1d343e64a558cde54aa525c03b25bd291e34696669487006414d8918946b54542ed8ceb0cb128b6080811c945311c42484a25940e283630e84aa940f05c498b4a0181ca4612301c1e9028e04042ad860329d500fe2eb803e93f727ec55e49f593ea41ec0f68f2c93f72a8c2158a9093eb07640eb8f5493db4b2c4ebc5c1139f16f45554663901a22841b494430cc6101a4e3c0191595166e00c867d0b351df63be967a9383055c0aa878a936f0154028853b2bc50aee037806d0445065600c82bb0329265e2158abc93170f2439e4349844e0d221d7c171075d261e6698222930b32ac167497782e2474a4b6c0eb231d25a600c91cb2449256e94d80cf019614c429680950d965752494cd61195216c457648a38032557244fc4b7057d21fe01a90348e2f071c097465d82a203048e046039062230c05e800f093509be14a873d072a4fa4301865d24be1b1c1374687852a0e7ca3e941a8ceb12e401d80e502aa204a32cc1d70429185e01a80d5101517ce0b385950b1e1e7c3ca87a72b1e0e5ca0d853d2b45173e3ba87ae8ae71e042b5449787a64d141eb438d81ba54ea1b7c4b9098244e2183c037006a3a3a17fcaaf0b6e2aca17ec3e72aaa04ca166c68f05460ce416642fba7264974a8540af8d5e0acc05782f0857f00e49b840b9829a04ba03bc51b0a262f4a03ac6ad05da0bcc117825680e7006403f925705361eaa021c01901f6577c92b87aa80831a7432695f4807f054c2ab81e9059e49bc48e403d80320144943401f806a0374a98401d8cd219e417a401980320dbc5938a0d007a280400f87170eca00744fa8447260d007e00c8573084a228c00f87490d221f2c4a388ef007a0f7c50088a3003e1d2403a807300ee1e2caa589d6803b00642b98425003a26dc30b898b0552228c00f9191080d007e00e89b70032010c00f866d13d9007e00c80410086007ca0b89ec803f25dc00f803d114610ac52388a3003205c44f68a010d3a1d044fd87cb0d720ce45718948807b298c00c401f9146006402080430d0e505c2e7401d9486006600f8a070032271c00e89770c2e262c4cb803d0c4e29542f9887f13d900f615f89fb148e00644cb801f0d72281c4e3874d0d1600744bb842d06723fc200ec61700e601dc15f8363007a010402186af05e21a0c29885008033273c523801d057e006428989fa803301cc15f861700ee02e41af84d90a5e00640668997007a00fc19c82ff058e0bec744403f8d360a8c03982bf0c2e01dc05c835f0d8a131c26c852f132e007c01f80411c0a3e4c84c8e01071a0e2c8b396451242252437087cb1519007605c82bf003e261400e898685f700fc01e80411d2a3b247688389060a0c0c57540b9857e0bec05c851114f102e615f801f05f62a3434b89970e9a1edc362807309b214bc5c580190c2e033403b80b91a8a4a144a489412cfe324c1b189c11e7e115417e8f5281730bec15f801f151a1a5c4cb874d0f6e01cc26c852f017225a424b8305060e1964b7489410f91196615f861700e601dc1b18e00892f0afc00f8a8d0d2e2e2c4cb96052d5a270217fc2bf003e2a3434b89970e9a1edc362807309b214bc5c580190c2e03340208dd31e5e02e44b4928512922504b3f8c93060e270422d90b285f7228c00ec68d132e1edc3a687c90a261a3436284c700e60afc26c852f1716006430b80cd132e007403b89491282234c47b86e10db6189c17f850b1a8a125cb7493a905f609cc79c42ff8a261a3401f8041060a0bfc18196e91bda39246b28dd307760e2470d46118d165bf22f9c2bf13f514e61c4902e857f265c5938a0d00ee01d415f83f90c2e01cc00e80410086228c3a6898b1402256c313853913da1a74525861113ae09cc4fa871f0e4e1d9433a83d5136e111c9a6954b113d14e64ad862700ee17cc32c896d136e24a437d86f10a7200f40208e5c92db1ddc4b6495b93ca256c4db49e58d9252024b9c2730ce9256e3bd895b13da25b634886171316581436484470fdd256e0208043145119d63bd84550ce9228e00f8a068a7325dc29c91628ba7514411e918111190afeae98b8a803f007c2b98997057e007c03a804100ee0e0c2e9895b114642c41c483f9220d228e2e98383057e01d403b88a292b7174c1c182bf003e01d401f80771f4a228e1fc88a28ba72794039801f14b20afc3aa87dd0d5614cc30b80770d5a0d7c2e98041131627b44fd8977138e08f419c8b5291472a7c54247b5a1ce3b54165909e857f007c5c585d30c2e01cc01e804100ee1fc43f9857306c60bb403b865d0c2e262c4f6899712ee28044fd863717a9007e220801f0fb22e2c3bd8073007a010c3da84610e6a1fa4298942b057e27ea3dac01f0f6a28d44ad85bf139d1ed66278a2d0b7e25b215fc5d3140227b451289c6803f10ec30b8019003a1ed422182bf17161b342f687bf0032007c3ed85ab0b52135c342488f878e465a3dac4431146111c4cb86170f6a10943ed85ab12e60f7c4db8369111d25ce5c5876f0fe21d542e9807300ee1eac32b86c92465223e2e989b712e6223a451cb8b0fe24c92447c4071146223c4bb89ed0ea24cda4b9c61705520a944b940a1814244141c58f9a97ab185c039804100ee) (q (ReplayFast.packedGroup 6 0x145c63e4ebd9f76400c0e78f149d633ac40f081cb03ba3bf2758c9bb0392071c7834873860621ca4c5c55f13153abe0e68a1e9cff3a647588e8d1cfe3abc25886038a12180a75cc32125f9287e75c81e3143d3ae678781e91f693a3e75c8e8f1d363af475b814704f60e24922520b8bb63bc273cc08501063c3a502c1f926fd004e73c85490016004c50252078966140c3015205a31e088c0b587aca37314248dc52039e82141487b4ecd8a0e140c7ad4d238cd248223dac7b51d9a348a8fec7f10eaa4abc33492d2a1670aa485947e9aeb61fa2388c6550c36525a203c42b054a1a6438884068eff05c42f6877f27d9476e0b480f91145471e2f586a90d0947160b896ee958b1a645624e95809e3a528dcc0d50c05469e23488b1116e4ff424e519d896655128cbc22f04a537d608284bf1bea552c56e5191851200dc0a893f6a14f054c0ab81591ef540b601b950091b312e446c8520905322b441446fd81f61bf42994f93862e341a789c22d0632014c30291b52e5a3534a944ced8202548a66fd42f28f12cbe7898fff039e3eda596cf2b20920c0c8294b2b8fbe2ca45958b2e96532cb42d985b916512cb659885af16592f4628d8bd095c303b403f45cd95c217345798ce70b8e33b266dc60528ad2f8e028805307a52eae029829100fd2e5611e90a6846308c412c45d386d2109c2e94b8faebe120c7c94b5f8d721adc3598b5e965717145954b8d971e16cc2dc8b8c971f2e542e28b8e97272e8c5cc85af17252ba63a78753175517362e68cdb15d117362e6971696c72d8c2898b5c97a3144c5924bcf859617d458b4bcd80ee2f445f1407780ee2f3c28b8bcc95db405481486d920592b9e1638ee095c32b842e085bb0b6a337a570cae115da16bc5734ae18b7216cc570518583d63f128b8c5db0bb24552653c69525912e2e2df85bb194d2b360c88adb15e616dc5734191832217042de85b915990c2e8e1830a959f2e2c2d985c1159d45ae03e858e8617326c1858cec8c8b17d425e8644a2c70c8494d8684a28b4fd48da91168cc7198c4a9437586ea0952552c4d3154944e63aa87f124cd445e1b883ef075d1d163a29674a1671ae448a44df8a6e1324241936d214e24142eb88d109bd429e241928d26d9426614b829d075d41ce346851b2e8d40fe3048c5ca06b2ff43048bf8a05f0b141c28af89f3302140ba4f8985320a541764f558d3e1b243f987009247040c4914f538202334264fc21b193e33a256ec14d0b0e49bc05c4a0b81c254ea331c4290cc52816ab184db282127fe2f587570e7927e635495f493e70dc41d549eb806e053c071880a90e709e4a04882f0176002c006887293c70354b378aca93bf1d5c3d549d5887616b24e6d5d3189d27163558c4b0d9a5af4b824995857a2b72355c5b50b621aac4ca86cd2d7a2aaa4cac5b1181d1f6e14596768d5716c42d98c168d130a6c146867e8bf71e3c81744e5806a00e401d80371d2213fc7c444e193e627fc2fd8a0509c227e43fb8a59006a00dc0e08f9889c327344ef85fb140a278c27087db0fb216ac4e289d52e5213943a9899489c31d54344918b0fba27ac35584e113891a263f88688939b17ec2d48a048bf717ec4e685a71389273634b89cd119e252450549cd9ea62732505c697287e27522fdc9df0bf6278a344c5b3141517ee2d889cc89c317eca2c803500761382272c0350076132434684e51ea917ee34485faa0631dbcae8435f81e60d7a817c10d2c653e8e302903e9f3306fc74b45fb807200ec31485fa89c3146c2704f93a8b245aa7aac5372cd53d4e01a803b2c913d1e5da842916d9395608281dd02e923ae06f827911d621d2516d539071621a441e8a2c8033006472a4ef980323d1a0bcc01902f13a5600c925a9ceb0064ae64e6580324af2115c0190455328600c8ca0952f006454b4aa580322a9272ec0192c0532b600c8cac8433006410c441980321062729c019290d392e00c964089e700642794e49803239d2712c0192541386e00c9630818b00640624e03803258ea1bbc01906ed29be00c8a6e9c03006490a4dff80324d226f7c019267d37b600c92569ba70064adc4dcf8032520a6dcc0191df136a600c95de831b00640c648ab803222aa6cec019288d250e00c89429aef006494f41978032065a6b3c0192545359600c929c9ac300649024d5780324a2248cc0191231219600c88649a9b00649034d458032480a49cc0191271350600c91a69a7b00648ce4033803200ca03fc01900fd34d600c86a3288d34ce16482c51d91348e77282c72161026e04d84d688b71f04b78436182fa116c1b04d198a8214ec2574d118da21b341394ccf999e1f72686c22d05ba4e44994869d2be1342e00c924899d3052c0964cbf89ea5414127849499571dccbb74a01809a280201fc4bf007d261e0b489868277041409d4015850600523b6c4290ed90c36224830c8aa300e42a84be98d265a2a0cac7bb2cf9026604c8194913f013444f45f3a97617ca0d4c44f03512f56213914497171f7c6b0408d81d6023256fc5f115bd2d4e349966291b71d0446d48f38d2623ca516c14714592ce60818cd0964f12c469e40078596001a575c2772b312b8e06b8ce88bef116c2fb4acb81aa5dd229fc37d0a7d049e0b88126953f05c49814a8d82e25122542c17128a50eae0b883aa8763) (ReplayFast.packedGroup 6 0x413e5e1862917813f2e59f833916193ebe36c90ae9f1f484c627459382c205042c94f7d829e48da596c14f1659248e85c8faf221e43ec813827f12453dee25e916c9e6f10a48514b2d82aa3e3a44fc14f246a080a05fcf371f0a422c596905f210a3cac9ba889f209200dc0a884b70c2602fa7bbc1d71e723cbc7a283491e3122c64588b269427284c7bb8f7b070a3df27c5cf8b1f963e7c1c490aaa077443c85c83891f5d3e0681d8f808a733de429c904ea6eb3cac28490849f173f2c1c383851f154d3641195a6a15f0284857503ba0be0e2481d4c7998f23122851cc010a3631427eecfdd1f0120660a78818a13b17b465d8b851baa38d470e934d1cd13fce0aa954c9f97428c7cb838b22053cde026804b008e3cda5acc02916b13e6e16d835c9d2700dc01d80351d253bbe30093eb2139245e1db873d0cfa245a744ce8926e932567e58f6702963dea630c04d00923fca5c2c6d5170a145cb9a4c5998c2325462c4b378c6e2cda1a0c341176a2db4b028c009d9f41fc7cd4ec99d3e3b247678eee9d13038c74453759d12039c06f8ec29d2300dc01c80351d214dc6015964ea5d32a5419c8a90911f223cb2b52df839a074c7e14f1ba00e3af60ef8fd4965f3abc5978f1b1b8f1b6475845e18ff2178458b4d1b81220bb468d8dfb1c122f3c6e34a938dae2a4a5e8cf0125bd245e197891686df12cc1b741e79d7a079a5acc02d03312c8e9748f2a8daf1b5c03b8b5906722f4459196fd15f54db63bd8496a6c7022c05e52a382323512549cb5915822a4a630c63718c13c6e0eb8f1aa14b1dec7e4503783ba40027e4c0e9011e4a8c3f04eb1839a3ac23aec55b020a1d727decfc90db23f621edc14b2b2a0f6c81b4eff80923bfa78bcf17039e3ef27eed04920be401c1a4903a9f7f075c77d4a0181ca085442d885d0b1228041b74eb183a63efa4ddc0491fb9079e4dd8eb11e1e079c7da4f859f0a3e0244fd0a5113d4b360e68fb68683038c1a04347868e533a7b4c14f1ed14af60a4948504253c060eb8f008fc71f043f184110e79429607392cca10302c403f448b897a17d424592bca0ff0a1c13f8285147242926c7c083039e47046c78859067252d2831c6d521021b64295907e9d57418c7554f9b94723e6a877d5dd006508c61188259213b17c439e4a3984ea28e485e5063897213048774f9b85020a2484e4f859ef21b647c24f8f9f1e1b647cd4ee9a09e1b6483143e985020fa2767c1551dd23acc76795f9038e0414a6b8862a69b0e145bdcb7b0c522de29a4c18500650fa61c483e8a68b185c66e93ce9fbb01340258fdc9dff012c0238efea67f464c1215337aa3a0a4cb7b8600a647014c146807ea10f4dd475b50338a1a46ac26084b325ce421a509ca13070e0e248194f3183ae3cc2245c48b10454c7e82c8f41039e3f8298ed059038e3f82780c1d31e0120ae4159550a62f2b04559448b916e122a849c28304fa424a981c03729fd4a26144928891fb429c47e504b83ba2e9a578cac115e1410604195149e3f46ac78f904110253f2e0a8814f028e3f2a820d04120954c067088e0d0e79479607290fca1d70dc41d84ae1809e2b82756c05300fd3aae87d84bd21d53aa67558ead1d52089c8f24ebd9d623af40ea81d11df53c867909157096e4532790c4c109664542768cf41208a3b52744ce8901ba03947684e899d7603848294e859d0a3c8406a8eba9d033a2474093009583146c28b8ac09d03038406d8e80a6033b0c06a8f2a9d13037407280d71d114bae8068f2d03b63f6a77aceaf1de943ce87d917321e54ba60f48fd49ed305540a48f689e7f013c074807e965f3abc597489fa74a4e8479f41238246227c41e52df9e4207a47e44e8581ba035c74242ff85fe2aaa7f8c4d92b4d0c3660a8b51179231141868abc9ee71a2c3a08ff0804303d40104f6b9f023dac0e78ef69ee33e047b981c91ded3d96814908d038e3fe26b8c14f1ae10fa60a8953707d13bd677a8f71039e3d92969c2b925520cb2965d2cb16c7146c2898c0a96b31b54a4a8b6316b14b3606c8f2a8cb7196c639807ea5973004bb38bf8a29f12cc8a752c98a3214745fb52a1839e3efa7d4cf6b1ee63ea40248149038e4a82961c7c128761f8ca1752bd858e02a295cc0d901be3a02098c10102614a8eb5580cca54300ecac5529f8f4a20027ebc2c9086935c60a981471fad02f66b880bc9edb05240ab8f6c80430084ad5529d8bea4a461638b16a2e701348b9528d962a0ce45a35075829e41d2297c0ef0a5d4a26261952680072a2400180a2a50f03d42995275a4e619d2937c15d01d64e1a934c6a917271d5c8bb48b9829e546440c883d001222e42424b8d971a2e4a933c1610b1d498602480371016497e421858f0aa6247292ec91d26f64fba92dc04d246d496636a87fca4af16c42de8c4695b724a456d5249897255e2923c66b0cf6140241ac5052a1e20d459352458636460a912c0e11016162466e88232aa2144405250c7a3a605c44c550c382e20e6c39e4f1f8096011c78f5047809a012c82350bda18642f41438279218d42f686190bd04fa436a861c27b05120a1486150c9a19209e486e504184fa0a24820504ba09609ec8314d9183ee51e243cc1611a7920fe1408d90885f59b41ff883f10f210ba90ac147174e55541f04e2586f23892909cc670a36))) (q (ReplayFast.packedGroup 6 0x1b548b583650a6209ccb5e80cf262e0c8c31d90bd074109ce1028273262d2a4e8c48ad0943b0bfcb16827280ef16343cc87a12eee19a43f885ad0cee16942a0848f22ee10244e3801523121b548b583650f4a14c454982e504b601dc7c58a1d16d92bd62228f8b16de2dcc2db8b7695e306f492343a19d120c1c1d04a93a28a11124d5c4d1013926968878f90828708140a18208911f4a5c2d24639a62e2a4c5e842e585ca0eb21bacc9520d90b961ba83a8802b0b9405980148c031ce439b92a2802b00542c6439b9fb2077c805414382c250ea00ad4410f42005498393a90f32129c23a888e802b0b940d587a10f820b943cc80ab002a1e943c787f10daa462429981b702861f9431c926922d63f241cd81612876425c0168a8d0c02427231cc4952c6a3dfa0a1c7f10b5a102436a91890a6645ac3c787a105ca0054bbb86770da23f2449c91eb041200c401695e505fe41e4124827302c2050a2fdc0910a2b32eca6f440980de163a1cdc2050735050e0a18205287608220a1c14307350b968c486d522d60b94b2a836287370bfc50f8eaf25be3ac478b8c790bea1022172c6d5002a46248b5858d0a2a5ddc17281671a7a1e849d487990f1e1e943e08f6905da425c2fd839b048e259a204cc79259626ac3148bfa85cb462436a85310b1a1b5400a918922d61e643c787a505ca04ac0e1840906c64884b5b96ab25b218e2204c0150daa16348c4916b0a2a0b9409581c30b4e1abc3cc878f0f823da490f96bd2c990e8681983a087b746ac1d0cf851f7a012482642e58b1a1e841d080150f4a1e3c3f88af1038616b40bf94d30b42168c0c4816f0daa46248b585152eee1e6495982e5111e12b2172d2690daa1454bbb84470fe21f041728d6307664cdc39e836707b610244d243db8daa2f345c28f3707b50b9693482e505d90e8600a858d0f421e943f88af1038616b40bf94d30b461b548c4916b0a2a1e0c3e094bb092a15844fc91c727524accb9691b1217a26ec74082e909c20bfc78191d107ce4b2444a88991f3e3dac93990f307423d4c74f4af18daa46248b5851515a305acb5e8222943b2dbc5bf8b7123fe2de228ac6d106c6100a11dc23b0a3a145460540158382005409e94bb0cf61cdc33586d523125bb42988a1c9403129c9d44967acaa5292491c04d00923f4a44fc04d0096433a3a8d0bd1376162231dd2df1b8e146231cc6d10f821abcb63964c88130bfc0e981d71e150f6e64686d5179a2e1463c87510812428a1b7c4b3098243d200ac1ad038200521a0c2ff04e72cbc50f401584e6005217dc22d1a2109ce8b5858d0da21b343f287a50b1e05849b6423b89c248da00ad1890daa14c400a40bf95462a5454e9605157900562c687990f1e1fbc84b87a1017e49a48b587a50f06462416087c10daa08ec26c86af0a02133c26684a7087a06e40df863905d23ebc74990af252e0d8c74082f9062a0f6c00a8eb112ce01640548f5d1eb2208c84993f6802b09cc00a82131e060a2496f401590ae216466e881d1512464c43080a91d520054571827b1d0509ce1b789bb1016208440e8ea91d5e176c500423b8b1a1e643c787ef212e1e8405f926922d61fc43d2878323120b043e086d5087a17ec13981b90b5a0d0417182d306c61a1417c831522f20c6c2698e811dfe129c1ed823b1d62259c02c8f451dee3cbc78c83491e7108ee5c28c7905f618ec11d92df2ece2bc217dc36f05d23a4c17d85891e063abc77a8823071239fc78b80a71e210f6e74082e91d263a3c78f8e7929690d062c687f10f1e1fbc0dc85ad0b2e1e941748e93087210f43d09269191a111c3cc8783058211bc74483db06823ac444f8f971fc63b6480b81012789227e44f8fa912450d061a092df0db214660e992cc86832b4436c8341246e01240028ea3278a3f0a1a0c5190a3a0d02568ceab115201240028e9d278a3eda454d1cd10ba14e62ed821487b73a247c291ab07b63b0c8038fd50206077c9e243db85d23a4c7748fbd009204041ed8589107a208c08e8539210e22a48314273887a1634934916b0f820b5c139859f0c71259e7648ed8802b3b5c76380151db518e61398601005a11da319c2e3216911be767907f212a0a0c86d42fb85f62b044b342fb95822802139d1c51ddd02fe8b5858d0f321e3c3d287a10f06462416087c10daa04aca20846f0b1e1364357814502c23e044fc95a3294e00ac01884cd27524cec1b18273217a26ec3f784f11d1203347d780bf165e3a4431986392076409c87d90b91fee3d7417d90d48c73145428e8ad08c6718cc31c8af49d233a4491b40bf9d1226ec85e8e8f017e40cc4104f818f8213bc16b446f892a123c4fc846f05ad358e1d492d92e592e460488d631ab6055452549a5934a42147c08fd50ab62e42909c29b15c1473e55b8629156946e60aa91ce97f7146c5fd50d98cd619f417a42e5a5764fac72842d585aa0b943424f698cd619f41794c95a0a21b648344c878cde48fa201c669080518de31b8631190d0ba67b48c9485af0b5c174509782c24b0a7d7c7e50f82081423180cd05664aa20ccd11f07b259540cc802904e501de5c28077212e3ebc7c85097a4f2109c58e4f91a12e43641c48f90a23f11549b9510fa4f24eca175c2eb2b4142be33796789f3f3e7c88f91271fd23d2c76f84b7237142ae5b7851716ed) (q (ReplayFast.packedGroup 6 0x464489944e99d8213a44104e91a4ae3a4275bc6d5251a33fc2d9818e9d4f12dc91b4e91ae7e305a6a2c2851fe50e861d08d4504252cce79690451d890dbe1b78526965743f4594c50321ed18de5958b291665044631b81109d1f3ffc80586d9200d3a1e774905e869b0d3c1a6807e9cf3035c06e8e869ac70b141648eb693f3093c4fc4c8fa10a417c7c2908b096e00dc9404c8b85ca096a36bcea703be3a6a125c24b201a077c7ed43db81de4b6a125c1cd1d2104466478c8a802b51042c6824b1d8e058400a8e7912e250ec088811307b6249ca0986d528164bcc25687c10aee1dbc95789ff0ce650dc36b87551d1e3b3c1ae80b31ac53b3e7518ecd830607345764d639906358a74ece9d2051358e6b18bee9d93075c0e98f0c9d8f163412586d528160054125876f1f9239e476381ab07313b1e00a824b0ede3f2497984ad1d1e3a8a755c7550fb93a8e5558c839d9a320a742c72707b13a0e06d80e71e8139e60db824a9c7f03740524d8f9fb607a4796439ba5be0e6a125c24b0b19151606f80e121f9092e2a2824b2575358e60a8c0d180a4c146034b1da28e136c77949dfa236136c771424b802a151421e876f264a4abc33981710dae4bcc8b5858f02da092a36bc7c102c21b5a4d2c50323391b5ea17943a8a8b1b5400a8b1d002a4abc2a286d51b1e13c400a92af0cf219a46b182f30a8a44e436a8d8f25621dbc36b916b0b1e05b44d28cdb13be096a4d2c6d51349358e36a8015255e15146c78d6323124ac4b6280ce9b1f19dc3348e790a01358e00a93251b1e04ac6b181ad073132366468e849ac700549928d8f035a358a6c7c76f0f820584a1d802f022604447414d63802a15140959325088e4ac410285ab26de2a522a2c0150a8a1b5458ed2b126d2163a36bc015264d151600a8545255e19a436b879d1b1e0054992854507b63aac95886d72d8a4b1c3e092af0cd219e433981ad05e6358c8b585ad03121684a1a92ef1639358e3d392e921ce3e5486e8af5870e358a36bc545002a4abc3348dc71d5600542a292af0cf219a40d682f32d8a005495892c7255e19a43e0876f264a19cc7518b9307b61b548b5852b0b5a096c0c486d71c7e1e7c57a4ea3892a1d5c75187aa9d87053c0a48f6e9d6312f425b913a9d5706842a24ea9829e05547ce4545802a15143aa92af0cee1c942d285ac9d3b078c7af4545802a4ac43b786d5081246242a2936900e5151674e80150daa14ac8c492b10b1e0584b6280cf07324c5c2a24e9d802a3a749924ea3a5ea0efa74ed18908c25562748c1d31f89146628c96469d1f0054b624b1d8f6a1af493c8b1c8d7b1af48374e8ba32e1a12741c9ff092139fe06b80dd1d1539e68c48530927b24f47ca49a595ea42ac4d292a524f2495236bd3170dae4c7a71fc7ab1bc305b42c74dc78eaa363e0d687dc9ac74df47f04d4590ae216466e8a8927460e347454a95952a2a8c55e87cd153934461098e3f07192e165c29100992b1c8c39c87371acd24b66f0892c991b038c95c4bfb8d5e0bca5e6cffb1fc21b647fc4b85a18a184c87b407781b201da5b1c2dd2ce508ee11d8b6303924a825b1cf19038e3c2a597c75526a52c8e79e901303b63f7a568c07100e52a4e7f48f4b03b6406a50ec0f300e5284e76a8ef30db23bc2500ca01204207447e24a0183964b924fdcf951f661b647d84967850a48da439cf291e2e07240e38f0887334bac1cc8f1d039e3f123c7c927122518e6bc591008a8b3a2487e908d1f623fe47af8ef1029e363a292d1892ab113f61cc83a19e3a3ad46c78fc4873307240e38f0c868303b4039423b9faa3cac0ed900684634c7480a419996c62fbc28b8bf68307466c82c414387324bba050caad157a2a449608aa280ef052c4394015a2d610248c4801502ce01fa00ac07702860f6c0d5918900ee050c1a087e5030616343cc87f10f4a1e3c3d086d50a6200548b583650c724acc0d685a7046208ec9b88a01094e3a243f88783257606641ec80a10a4906663e094c5078e04540cc40a187b242f44dd92ef014108ee2c6878f0f4a447a050c23b1e0242ac36c80a11e6108c674487c120ae13741ba8115223e27ecb26937116461a9c27e854505ca08c41d0463988c2050a11dc2e90475060e03b814303060f6e0fe94d2830700548c486d522d60d94298858d0f4a1fc403b814306821e643c784090f820f6c95981ad0b5a06242d081870306351439e96550fe24aec31c8525a5de2bd2125c2ff222e0dc4125896687b7163403b87f102fe16b21a0c1f32ab101de00a91890daa45ac1b2858d0f321e943d087830a6201dc0a1812b0682425c43c85f10cd652eca7e89af09ba0f349949247002e42f4a748deb0382053c29291cd197654921d0d39d05d2284c1ed434182861f948c496bd068259540674341802a16343d081430fca04acb5e91890daa45ac1b2853106810bfe88b83712e3909cea5d931882871634bbb87a50f1e45ac98386d10b1e058424b4077802a462436a916b06ca16343d0853100ee1f945498273038641c405a802702862872139c0150b1a1e843c787990fe201dc3f28a930b5a462436a916b06ca14c42049355088a0ddc54d8737212e09ccb5e82ff0c763c6a139c58d0f4a00543d0878f0f321fc403b87e5152616b42049355088a0ddc54d8737212e0ba41c191890382) (ReplayFast.packedGroup 6 0x403d83c70ee61e843ce833d0abe0a4414b85a70b5606b456d80a11b86032c4c59351015e4fd422243c7800206b43d0824b00021e840e0877307463b8ca1585a7078d0e8e00086510f3a1e842c58773035a169c1d18e95099a1b4e19e84e981422b6a266c0010b161e8432883a31d2a363c250c5a71e010e8e2d381ad03821a9c00086490ca21e743d387a10b161dcc36a83a300a2157c2b1807f099a03f419e84a109c3370c56d44a18abe1dcc4c58ef715be030c04a86d312d10c1e1748307211a41647c390651d8a40347ed8a0b050a012441192491076420c9de8fa2878f482456d43a38f42092c78043a19b4a071c6c4436f8bb62aca19ecebd0fd502862b28dc31e55000605080010daa33e20c1cc8d1da20e8459940a1800202840e081410daa2ebc19e40a18372070436a8001175e02840df89fb006e181c0c18e89029e12840c189950bb643f4274915681430704050833d835a06e474483c68143000436a8bae800306e405086d509c2158c00081830a561b540c1940b09b213c419e907d1d8a424484490831e5a14248d3934c867b060c36a8a3880130134409806b10c222b41d140018daa0dbc29586d506de502c2708563014206fc2a984d909e2002419e87e310e600040eb8a391e8121ce0eb8a391ec5000675880008fc7053c7548d6f1e11000614380e3009a3a4c9fb880b1026216c41188bf10c20e8c7759199014a16fc000433d83ae28e47ad40098daa0dbca0580a109b213842b1800914723b1a004c1bf09e23a4c2b1858b00123bcc7d99151228e053c02684b12e6609d419d833d1d2a01647b14717951218d642c8cae801313dc2788b93037e13640d68008874711a49fe849e80133a4c2b18009029e3aa47ba8d6f1d2e3eac7d68cab071a11a41d188231f1a22dcb464009850e158c75880e30b16496c75890251dda44ec1c6887f1046012c00483a7116e434474a968d051642da1b7c0a106de12860d68ecc86df02842708563037e154c38b81c11e4227ec0a780371d120dbc3f184e921fa2cac87b85db009a0854a5088570c6a12823f1d15722a22c742ed848f042a119c42b88bf2b3913a679084e88e2f13640e0836f9e4227ec0a7803714263a2438b84e921fa2cac2ed836e8e2f455c8a885db11ad13a614386d924b64532270c1ad014206fc2c586d50aa613a40c18fdb09c2157651c92ea89c31b540c1940b0aba3aec7ff8f79123a2114544871709c254ea2aed00d1d8a037c1838ec51f0e424448e8147050e2114424926122e62a2425e90892a765dcc84144e981421b542ae84e90fc6071c0e78a391e391f8e36a8fc5039228e478644e98daa1574274871781a614c2274c1bf0daa1574a0584e88c77215c42c884315124f64097455d878e038c8f244e98aa613a475283671d6913a6274855306ce05241098857108624747ba44e98daa3f147618d1109c3136429543c78306154c7668aed179a0d9e0a48105068d02860dc80a1028206b40508ec908c2081a17fc91d185e54ea0f3c1050e2d028676487c103ce070474481ad037e1e643d287d90b161dcc3c180a10c76157c2b1898b26a23bd4ac093cd27522b2422290bd0b5a0b0426c82ff06ce3a1c7c28e8f208e05440f284e886cf1e0c270889e85ff42f474482ff078e4f8443940a19d921f040d687990ee602844c58b2c81431dcc05085750a763c02050cec90fb21e640d68b2d0aba116c3f18367014102fe2ae805512e502862238abd01421a2c21e9655017d2cb65648f00913f42f45968d99113e323c42d95829b331b64260901123a2013402590c0991f225c2c483e70966442a4b9d7231c9121ce75981cb1dcd0f1e0ec8ec085ff411c64741e783723b2479781ad0daa14ac9ff8a3909ee13ac27885a705fe0f1c77a81e6878f4c1c2d381ad0f4a1f641e3844506fe489c4b943c78f321f04aa181e70abe158c23c8ef685ff1b54a0581bf0a5613c43cc84f722ee14c4069806d09d628e476487c11e5e06b43d287731d7a1f9434283c7087a0bfa1e3c4130f4a1e6475e84471d261f643c1844508de550c15682af1aee116c1e38eff152a0e6c50f88731ef63c0a6c6cd991b1a07946da4f2f9d921b5451c820a9d931f6492c4d8f9d92363a795c98b13e93ca604293ca935728e4a0589ab0a553c8e2da8f1f8b7e302275ec7790f82262a31dc63b0a320e6c74786d91d79196606b8658946b039451a4e6583f23992569c14f15a53c167828f2291fb053c47e4eaf82de3aba78dc7bb2d4520fe0a8883e971717045c544e18f06138238bc1490e2d3c6634597488c2f011c30b42178396085a78bc277273104c60a381309e23053c7b64f0b84ee57da266c4cd2e49166e39c859a952f320454b49f98ca227e217dc28b05f525a65f1896890f71a4c43d4121806e0482062c45d018921fe06e887e95a703745694ca58d663292700c6831c01370e6e181cd1b4936660e681d91b313c261dc8caa83cf079c7804ca995b624966548acf12492b6e5598acf15b53c065558ab3068b16c455841a9868a06a42248bca9def01442af8cac9deb157c5424ee98eae19443d54ecf8ee63b3c3d586511dc71244a53853d0ae93b6e97a85610ae93b6607c85309daf1c7cb694ecf8ee61c948b285749d8f50347684a3981de14c2237ca3908dd1f5e3eb879910013b068978fa72212)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30422e9cc4118d64b742e08ab88abb0004274c4e9188113be5e2844b169913a627485b30b9232ca274cd010b623302272cbb30f9a2da2268c2250eae1a740a18d3b1dd1124634a85d288a32b1c2888ad6828701043ab860902864bda17fc2ff17322cc451d8cf085ff14dc2a588e1128e16c493b8cb885c72fac57b844916d1000622887d9000101ce048847b135e36fc7348d2d1b4256446c24001800201cc33d866b05fe024423d8c97233e0b8a228c07305fe19ec335809108f6325c0d683a7a40216b2171ce6d012211ec2f585ed0daa48344838c7881434a5c189407380e61f6436a800100e6110c17187730eaa45640508341809e0d02050c3a70daa0004039844305c61dcc3aa83a306ba4ac40d685a915b602846c743a78daa0004039844306ba06b48bf43a3a2b203dc568977a8693013c95a9183069a11141bc8838861b18844c4417b863e460a039c6d5061a14ec03987d70ffa116c640972306ce134c279407385fe05ec039830d069214ec0009723247a06b40cc8e9c8693000411d9317211a14ec2cb972306ce48f4b1a91411ebe154c0d681bf20523ec404593b902063fe40bb856310a6453464188b0861b01cc2d6423b82d6492a039c17b00021b540dc81ad0b4e01cc3fe877904761b4418692450fdd0c3636a87fd0da21de43eb830d0fde3af419e430d82f63c0211dc6d500e6169c0d6800103720d7421e84390daa00040bd87fd066a109411d930716be3c041a483a321562d1c1868611177d0e8e28b8b3f215630543088bb6869308c4186423b8daa00040bd91830ffa1f5c75e833d1e0101ce11d92ad035a08ec2d38001037205ec36a8349009e4914076831f252e3c041258d8d0aca4cec03982e28693169c0bd81b915b627d400081b9035a06fc11d85a702f62b6c6c780511b860c74188831509d21c9c1a482db267608d429f8d4c869305c4228844485c745642ca423b8b4e07040df81ad000206e40bd86d506ba460c21c82e32d920bfc0bd84d90002460c17187c10daa0d7416093690b2a3e6c272823b074e1f0474084d925e64824a15861b19063a8c6c78f09287a0f345eb8f21201e09f41a4900d03c63cb21a4cea91042482c45a423b9d023d7c7788fb1211a40a411d9045029e040ca6d85b1278908ee7b8823b1e120f347bb8fdc85c711941a4417b89220bfc1d1817b000206e40d6814122f105ee00080ed0daa0d7406682e3005605ec04b848f240209ca248c2ff00021b541d184912d661ff426840738b1601ca248d3690921134617f83a309de06b40dc965a80e701cc1a6872702e24cb2248c0ed06ba03341b1859505c627e401584d10922325a277c00101da1b54100831b1c5e4da406694e3053216542688ecf192d0e8e0dc83a1835a050410243678a765bb21a4c9f515b50c1e188831d0d090bfe36a8f33000108c634595c5144100260f18f268003000433587370cf652ec00487d904620ba6b768272846306b436a80010e6e1ce40df82e9023208c2174c6d51472000436a940b00a206fc29f8d6484e7325c2d642318cfa14c44d5846a801300040dc8009035a00442a98da31b82361c0e38366801300041188ccd03721b54a058091007652ec2a98643037e14ac26c8e0d1cf637046b68e6301c609ac758814f001108c60d686d5000217b497892ab175617ac33987ff27f606fc0e08e231be6376c6d18d6d26ca0d22000c1b90001060e8ba8aca815f43747f092151f2900060d680010daa02bc5d7400183820ba400080af2a3616540a2816105fe060c13982311eca0c1c28d8e2a860f3d94183946d189d0c1e28b8bee8463154c4ca82310a360e8a139c6d50b2a05840b68145120654d4a8d84d90d4e4a5c1838501074209cc50043a18aa60e8a0c1c1450aa60e644ca83990462146c28b818285ff1b540578cf884e713bc1d08eb9019e0c9c13942e983821b54057859502da0504a8d82ff2616071436a855305d208c428d85131f1e0c3c64c44fda402135406642ff815e16540b681412a360bfa1e3c08b146902be0578141078d138623484b1093d13362599236878f06b41e342ff89b20ba617481c50aa6133482c8ec501be0bfa266c4cd1fc23b5480a80dd06cd133607184e1099a084a270c0e31ede3f1475287172a75133642b8843123a04bc31d81051d190f1e05780010f421b541e3852b0aa607140e0819904610f1e26c8001015e07040df81c50f4e1e8436a8553040a28e417483a39d1208c417f821310ae21644218a8907463dbc31d8e96874724747e28a0b1d4902be0d6877300021e843ce83a30abe02bc3d387830daa07041e385ad0f7e262c2958e89099a06648469029039644d2266c4cd262e42346a29110899b4c5c87e43c780a21dcc4b9865e874702bc36a852b015e00043d083a303323d921d1c1c10aa64c5c118ce891ff242341b39028815f02bc000879d0f42162c3b981ad0b4e0f1c74a86d3015e0f1c1d180010daa169c0d681bf281613643d382e90b163a5464687a10daa13342ae84fd046113363d087a705d21b5432b818325e624a21e3c0af0daa4ffa19eceaf143e074c7df40af874600043ce87a10b161dcc36a81c1035a16ac2d384cd0cae0f1c028833d00fe03f427085630abe1dcc9a8873d0efe457422293eb015e034217fcf871d8a403417f8fda8fc746d421e91c8899b) (ReplayFast.packedGroup 6 0x437a574c98b200607ac7da4ae781aa540a56fcf111ae23e0a56bc03726122ce2569c27b050a431251bc035050a0b2451b4ad1833230442888bfc959f024423d924684b7322c1ca825a8dc7316462b86e318cd2b1e7b490c305d92b06142828722092a9e14a8252953f1ce438a83b08537589c4bf829b0f5d2a7661b8bbb08522dca203c407184d10b65488abd085a2a72228cac108a126564ca8a9e946f039c51b851b23a926568b88994953f45c48474a738e461cac3d74a6ba22642a49488edc947f193c03f46f7a5361bdc37795ca947719bc33b870484db023ca96826d006528de07382851041287e07c918e9427192c45e4a018eea1f124fdc7751d0a1eb24fcc37107590c1e183846493af075c56949cd8ce219e438249ab9ffa40e4afd8fc6932b175c846498b83be07947e749898f221e6c0af954e82175994085948c92d71bfc3fe455d83921572344c689187216dc60b495b953a2af42148aa286ef0ddc1d649318aaa12d42c341918322339c57985d1196d24a667593a28cc31d341b4866092070e1c44142cb859642b457390e491eb0e1c47148b181ca04ea453c14904252286af4933890e7133c295478d8f2e1e3439e47d7896e4522044c089010e24023e2c17127d90b2e3e28ed30596426a3e2c2c9058a3b2a05ec0d701791ee60ac92888f13312460e848317ed16065878b1709062c2a2bec57d1832160461a477da52614ca38bc37107de4d043ba971c8afb15f42bc8c248de720349704407961e10ac5dc43f79142203420343f587ee0fd2360c7250e5a1ea235dc52900fd191614186448d1316f42dc8c068c430abc01945d3850e47322aec0d726c514fe3ba929489df31445df842916ed0d56375835489d3144428544e58cde19dc38344d185ee5c7a22bc09108f6376c6f9935f120e3542224c389058e2bea209c6730cd6366c38043a388ba0f4a1d0c0ef12b50dfe0b6923886ab1bcc342434996b24dc408790ee85ff1aec36096d722ba32c2171c091097a12c473042d388921f3211cca3714e6120c50d40bf9846315c2418bfc8083010433d8367017e08e43fa945c847301043ff8078817f010433d83670002313400087b909d1010617185a905a6574c17f84390472307411c82e305a6574c3b9853b05fe2a7c05f85a70f8601046288143962a2ddc5fb8a3f18910106020829302850bfe2c580bf04720b4c17f842506a20b6c1a68991008229fc4dc8a83250629ca17fc2e312c21112171c2d304721e0c4e6971285a700046268239847210ec169423984720b4c0c4853b05c61f143b989b706ce250c33786770cbe50d43cc875e84730b8cae982d306aa08e43cc82ff017e08ec21b858b035a0d2419e8ada85ff157c9a8423985a60de417180bf0ee627549ae81ad0d420e8417f8e3108460dfc712879f04710bfe1aa8acf05a6104c3e281bf035a14fc0e089d5017e10dc2c5835506920de411d843905c6109461487730aee2b6c19e80510abe0f344ff86a1242e2ba417f847b046a353453543a18b161dcc34486c70efa342ca3d435583160b4a17fc2ff0e2e330a171c2d308760b8a1a0c7f111e90b8e16982e300020fec51542e385a610e416980bf0ee60b8c99a835c85c70b8c16980bf068210e41aa434185a610e405f87fd05a60e8422b858b0ee605f4b0c872707460d021d0c35d017d0d061a0820885a70b4cae982d30f820e8429d8c8106ce5c8c33b84d324121f5c65643a191620b4c00087890f710d56b59835c85a7134422184d10b520d541698ace86ab13441698425088230a42d58355157e2c7c5c08c4718060a941b48173114d0d5655385b517c10b4e05f82d309a206e42c587730eaa1fdc1a083a086a70d4c1aa807e89a30b4c2c580bf1d221dcc4db8873069b0d5c1ac807e85c700042e942d38c42000405f82d30b16174c17184d10b8225ac4b0834d08890b8e05f87fd05a608ec000846518d20b8c277855c85c702fc1ae800117d60b8c21e84e48abb3ccc48142d3817e15744db858b0ee621cc1a682d290e714ec439844485a726dc29d8f9b06ba0b4c0bf83672e4606fc3c3853f09a6583c0194903a0f6176c89a44d1800231aa05fc4d12ba602fc0008c4c90731fc4b6240bf907213443b9853b2ba60d9c33b92092dce1f5c32f8ebd035a02fc2ba48b180022ae42da8c40913f05fc54b4873954a0d9a3c4c53b02fe1e2241cc4d100021ee6ae9875998821b4e2d88c1089a3134460e84d12efa30a2268c7590b521b4c268972118a51b4e36984d113ad1b4e3ac86d3084a31c43a585a71806305c34b85110f9625244678be92e9611ec81f475989a232a238ecacf0e3a30ea268c18b09a11c5e2d88cf28d2349dc348819512910fd61fa807e89a31b4c3b984250e2e20e434f844108861d543fb85a923ae16ac2688759180a306c5dc8b71161e30845f88c1f06d20a94653869b2d991d663dc91bb0b662ef45898c3f17ea30f460482a50d761d6241cc7170da61ffc3b9853b0b4e05fc4db96ed038258d45528609088a42bc3f191ed1262477a3ffd1bb0b661dfe2de8c088e2f1b4c3b9857718521c5c22084430fee16a45c08b1f0b56311c3a98c0309a214dc5ca8c5c8e2f314c61486d3084a31c49a58949119e2d24623853b0b4e5bb46019635182e5d7c81f46d380021842310c5a90ab918466358c4d0b7a)) (q (ReplayFast.packedGroup 6 0x8e608c87d90b52570c1f54119802604640e184f91a8d04660098433012211ec39585eb0bda1c8c0e0811919ea467c72f929912f61bfc14d82c10a5613649148123129a1fe45618cca8247005c048803b08f639cc69d8813104249cc5078d0f2a32344a08cc1c1047210cc04881190f4611ac6a384d9024636f46c5894d1b7e345425d953b04d63862091c4d90f46024423d87c7150e09ac2ec8d9f1a5621fc9148e728153024401d8e731a76204c5448123015221fc3174123812211ec68b8a0f1a1e349c0918d2c88d7005c6d580df1a29108e036852c8233004c39587230f520a7408c85a71cb600f4a6383eb8ce6325a08cc5eb0e561c8c3d485ed00264b547318e0d1ada0704219867b0cfa48a4aeb8e731a7602746468119012200ec02883c1084635946d281bb01fe204c1c194a282331ce439b811908d6361211cc9c303861e0c11c87d907d508e64e181c300261cac33982391a8e292407d829912d61bfc3f7845f06c529262d387830e563524ae9824d149210e499a8b32849b09340484d49ab860c2a6a3c72b0e6e1ce43918cd7953616b211cc9c30386004c39586730e461ea414e82390b4e396c01e94c7192f4abc18542398e561c8c3d48cf501221cc42f582392bae32542118a489387004c27c8e068f1317ac3c44013a9e2004c048847b0cf617ac33581ab0a021e22009d4f10025108e33e8739077a108a4d6c9ad1a29004e4e182990f0619f439c85eb0be2004c64b842119ae070c9c883b109de04f43fb976a938753c44e14d399a72351c2ee8d4894930fbc0dd49c394921e8c6b989c31cc2391c1e08a7129ea3562723ca490f461e0c33e8739192e108466b81c31cce391c740c09108f619ac2f882952651399e048867d0bd623e405582390c01391e6e285ab1c0f17ac3c48090992f024423d867b0bd619ac64b87889ae7005c6dd80e71b552926a5980138f0619f439c866b0026108466b8eab07de13ba009d4b3002506ee33e866b19f606ea50bc0910bd6285c5198483149134ee69d80909a9b06ac096c50129bd00361f7872b0e461ea4a7c81651cc2474c0948db5004e03fc00640c9812200ec4099253151236ec6c5957d1a29003614e867d0e72108486c800d07764ed46a680c8801b1ce439583dd1c0e0032064c09108f636c44c98d2129b6365a006cd7500224364339866b025a0714496938b0e0e4aac06482f9001a37ca096c091007600448e68849294204b46b94e079bb609dc6f94dc99b62055c71c45519bb615446f94dc58e720ec433e866b05de4ed26e1c9b9133610a450443eb81220fac73b4cd7812238e46af8cd71b2d35662198783012200ec8e6925311da36f44a69270849b381c1268d58922f0eec48b43439b860d0c13f8dc89b6b391c6da4cc99b8a33246de4d43809a011c6a14e638bd617c4a61843d0ecd398604884b90976399a72fc72b0e62014c44383c1192910ce93e8432801b012c048803b10262054544886d04c22bac0068dd52ac6345a009c1c1012239dc25d8783012239dc7368d6d002634ba4a6c09108f62532694cd291cd237545e78e349ca7369c6d88d15179e36fa273c4f909cd37160ac81571b59370e1a18df69b6b36f40a68d729aeb012c0248d749b4b09fc13c8dc49b3701b42994cc7989e0c3c6634d998d3e51a2315c9f1140618ac4fb4d89920e4d9458b4d858ce619ac9194d718ce619aca6a870298c301c44ab4aef9576552c556445188a22bba491c04d0092318449185dd1fe92b4e56990c89adf4ba455c425788060bb464391f504ad35366a68d6f206e3f32319c6ed0c6535be0e881cb1f7135368338fe5038e406269dc4b10976397a129d1f7256e094c018848e9a633d247f281db2031344626084bf229d2bbe98b8aee8003000400a4c5d8f020f62182c30518b901d68c580749a030394aca4cf9ae3e4d7c5d64cf180f614b2675d5351329339e3388d3099c351ac900852d09c933063d2837e99730a2414190a0917b187445e430586020c1265bd0cb21be0c0c7a444978f02125a656c4c30976446a633cc6727592b7e7888ade85fb052c17e4ca78e3e1c942b74c998bae415256fcd7115be05347b34c8f9932323c8a984bd2279289e0808a2699370b1c1204c99897e326247ec8fd214e326a651c61b08e6140263ac78118e9326e830815102aa3e0a64cc4b90982450a647c4bb098644fa2c3c4bf0a4249942c34c8b8b1601fa642c649172531e6246942a960f3a44b894aff960e2c042d98afe98eb05049cb91f2860b0c1479a4ad195a206646264587897e161a633c5d90bae41a262ed0bf1e791a9ea2b82970d4e3a2a62cd405130620025f1c07100de0fe45f14c39987231d428d8ca29873145c6424c35867208c2617c18f1881064e2298192984b15542ad8fea98430ce45a045c9993617242e28c0697d70f746a083d696171a5c5854be986722d0a5f0c5e32efd2f5e3b196da979b44842ab8fe697671d2c3a68b708d23178c3484baf888e064e0c994891ca52e8e89585571fd92e663e68ba2972b18c47b94b698ee21d5ca2a4b598d960d44b0b4b33a51a3132598c76b19c12cb610483bd0409275e4eb8ee4831b1cdc3958739031a2a6a595c04726892c7e5df8c5308962d1a58ec66f0cee1c024efc9df224d2bde0b883ad15e71cbc3d54aed8e4a1cb43d54a6b94d6) (q (ReplayFast.packedGroup 6 0x18be39c85eb07560d0c68d91d3084634cc36c80728b0302442f585808b9304f404887390bd617c41d682590a29009639587370e721c8c01281a719ad00960968739001a0db43d283ad0e561cdc2f585f10bde1c8c2d685c9004a36e454d45c9801a0db409687a501221ce4218c3ad082b17ac28a436d86da1cac39184150f5653e40de81b0882b0db4096866b0e461f7400687a7082910362f58b7718a231242068b14882b024433e87390bd619ac2f881a7084206f4179876707564ed46e68dfb1a420b1c2c0436d88621cac39187ab06da19ac3398703025a19f4943841489170b141648d1688b317c42f785ad1b72070a218c12d001a024439c85eb0f4e0eb4a618514882b0bcc1c8ce8103610db61b68ccd0ce619ac383843086db04b400680910e7217ac3d383ad07221452139d1d329ee4fd2096c1bf0e561c8c096827306da33d49a787aa86db17b42f7800d04e60104257812d0f06024401d848b0f420b8c0d681c108d6116400a87f50a5613648b584090b1e0db4273814502c237f4a6686010ea2020441180a50829139e048847b0e561cdc39885eb0be21c8c6bf8eee891719cc9578459801a010403c867b0e6e5bb42e44431812217ac05f44159a2e191469642738e561c8c09682730f560fa63ec82e9812211ec33d87370cd60ba21f1ce1d1bee1b647104393829e05546ad4273825a00343d08391035a09ca1c8c6730bd619ac2f692d9052e1c1c32b4273825a00343d082730bda17bc02084af070b007c153436d8e561cc42c7840902c23252153c0911b8239b46ed8d6d1b46388c140829ba4ea4ef2139c00d0f4219cc335870725e20916020858e836319f433582f1012211ec2f58d88825b00340208de0802737046b688191b45003600681a700250036006812d14e61ce41d694c319761c8c39587ad0bd617b41228e57036233d427380710efa08ac2d5824d8cfa19ac1778dc507c62be2122c00d025a29cc39c83ad298632ec009809108f619ec2f5866b1a9904b60d68013801a29cc391872b0f5a19f439c85eb0cd617b409684210026395c0d88cf509ce0a4414b877d05e608e41d5811d8b564ed2009c00d14e61c8c39587ad1bd2004a00fcd43110e37aa009ce610cfa1ce40968013001a332453985eb0cd617c41229389049a0bcc4d6876707560d0c00f8dbb1b5a10546d383911b5625d451b401f9cc210c400f91d3023909360de8012848b00340968d731cc2004c6648a73012211ec33e87390bd619ac2f88af1037a0bcc3b383ab068603244c08a19134e0db41c98385132504b60df8012823b36042ee8d828027003453987230e561eb4126801309ce070a009c00d14e61ce41d694c31976024423d867b0bd619ac08e8013025904760068a730e461cac3d68dd10e461cac00687ad14e61bec19a8739075a530c65d862719921e0c160813d04e604746a9894d1b5a0fa46d3411d9cc2024401d801729da10c41228103023a20f4939886905360a045d4429b8c7a204a139c5eb0bda2e6c5ce8b89173e2e843a78e7c802739840068a730e720eb4a618cbb0cfa19ac6b982ef068609cc00989a71ab109ce6de8d531b16253422c40139ae6003400994ed08621364081888320e2072469c424d801a29cc391872b0f5a024433e87390cd61f641398e57036233d42738275052e4264178846b049a0a6c6de8d531b16253415384bb08b32684090429b94e6395c14b85d91ad2367c70f8dd71a56073432e424d801a1c8c39587ad14e61ce484c8783049a11143fe8459166509ce391872b001a1eb43ec809108f619ec39b87390cd62a6c1394013868639843c1809129da10c412288b90a92387c9de9425107d003600981a7001905966d387f907222c5a006c00d002606fc0b28a590b5614aa0b2c3ef002600340de94f9037e43640b287a30bd60fac68d84230cfa1ce421093b482cb004c00681bd29f206fc86c867d0e7210840b2872b0cd61c8c3d487dd19ea00642358e0d047237cc6d2848b053604949da448b8096024401d8051009e01546da892d1a7648dc6c58d151ac623aa216cbbf162a10ac62843eb85321bfcb13429b914603bc6b24239812200ec71c8d971b9234846e68dfb1bca12ec163804b11d5003600981a70472004ca7c80910bd600343d1829b135a06fc9c490d9073a53245e78244873b436404885eb1ca50a6e11c809108f619ec33585010f11003611c94b3053619ac39187dd001a004a14dc1bf002509166eb85dd1ba908e60de80128233024423d872b0e6e1cc42f58723052a0e74777401384720fac08c801303561cac39186ff053606b4122423987d61e8c11c81190356024423d867d0bd619ac0d682f31d02178211cc119002606ac04887390bd617b41f587a3047204f43ec87f71d0225fc1d88d1b0b56366c73a8423017e537c9c6904f084e1602211c0910bd634846e6929d1c7908e61f58119002606ac3958723035a08e437f829b048b091486c4239802604641f581ad0f4606ac33e866b05e63a040d585eb1a3619f433582f3002e108c26c82390859108e2f885ef0b5a108c6dc442d812238e46af8d211b9a38f42a4848a87d704643358dc70bd61cac39187a9002633d408c81ab0cfa19ac2f881ad05e61d9c72182398e720ec46e2818902fa08ac4f0842d0b96274a08cc1190472004c52c940b0385) (ReplayFast.packedGroup 6 0x6ec17885e1070602a413a83ed00fd0aee0068739075e33e2153c66b0ce61c1433e82f3001a17ac2f68d1b0032160437182c91a59063600694d4825b0a6439587370e721cc439183bd2716359a088ce81075902fe006841306b901166df8e69146a352a00ccacf001a024423d85eb0bda264c0118e3d02223222006c00d008a0064395873716b604aa022c00d037204b42d5818d0cfa1ce40d08421036e06cc02280bf269e3da2096c18d0cfa00340dc8739034210840db81b3008a00643358d9b0dfe1fdc096418d80320154028800d0ae206dc56789b5142d011639587230f52003433e87390cd606e40d081b3036e1f74210804519ea04b617980bf8e72006403885f10bd609541d88051001a024415d93b5038a38e46af82e71af50066006812d01f21cac39182a702d6006499980428033063400681b3003217c439c83ad0bd606dc1d9825904560a9c09680bf0f42346c21193b514b216acaed40bf831a00340d980190e720eb40db83b3045619ac39187dd017d0a9e0c6800d025a03e439587230f5a4654539418d801a04b407c80190cfa19ac3918169031a1e9403f83f510ca1f7414a822b054d0636006812d0ce61c8c50f81b3036e3994ae19777031a0c2a153c2ef017d04b600c822b001a04b40b5872b0ce61cdc33e87390bde1c8c0d981b7159e0a9c5218353075a0ecc9258e65031a16b452c977b06ba0a348b5833303ea0c321a9c00d003219ac39187a527761f740c685ac854f00340db8acf036619f439c85eb0cd617c417982a7075a096414d85c927690a9e33e866b05e61e943d38e8107c504b600c8739025a00340d983ad036e2b3c0488a732986105214dc739075a0ecc567809108f637ec6af8dcd1a42264c2248e14825b00340b480190e4606dc567812d0532492c0c685ad027a2964bbd412d801a01140db801904561cdc0d981a10f461cac33e87390bd619ac1798e811a360ec421193b523fa16a403c812d22f62e3431b842717b504b6395873112da359464a813f0b9901163958723001a006433587dd0e6e1ce40d081b7004b2b3c66b40198372003600c89a30019008e0488dcd0bea38f2006c00d00460064012812d0e72069c0de804507562a341498d65110e03b46458273004a0064a4940458046009400c91d32925008e0118025008a2ec42d58019004a003401187a1025a01145d884f90dfe08ac96c90d919761ce41d7862e808b01142d5804500320094096800d00461e8400fc09108f619ec335850125b21ce41d7867d0456244405681ab276a190c6cb8db11abe38546e68e3d1c6a32e400f829a808b009439c812d0122006496c8430804704b401285eb0be2006439c802307564e4439587230f5633d456783ad06a619ac3ee800d0cf6069c1d3840880470d4c00680232c660094a8e872b0e4600643d58cf506a604b465d899f13520e144ce809108f619ec3358501008a0a9a1c2c0250e561c8c00c87ab19ea14447364353804a00640068e4f025a0d4c39c83ad0756059c2fe4353804a1cac39180190f5633d4727812d0cd61f74006809108f619ec1a9948f0a023be42cc8161015b02b40d5860086a70094a8e872b0e4600643d58cf5025a19ac3ee800d0bda17c42f783530b16059c2d684af1b720e121a9c0250e561c8c00c87ab001a393c096866b0fba1ce41a98a1d23e211642c791d318b90db611593b480330064006812d0f4a1e9ca7c81bd06cb43641f1401987de009414c800d02da1e94048847b0e5619ec2f5866b0e460db4a47840b09ba00640218e9505320e441b244dd801a009414c809108f619ec335948f0f4e1e94339870106c9102e012836d2a3a04b405990d887c702442f58e431cf634bc5e78dda87230a641ef833506b627c44cd8979102e2f544dc436d804a0034a8e812d0f4a02442f594df023b390c6b6838b1bb50096012812d001a1e0c33e866b07c613e423582f307220db43d0811d07065bcca7a922905c637ac26e8deb05c653d42358091007617b432291b91bee388468e840b0c7919162f68dab1a2a2b0c31ec2c916311376048803b1b6246e470a411d801a0db43d0812d0cfa19ac01283e309f20bcc39c85eb0be2096468d842309ba069c210811c89bb00942d5802507c613e40968391001a0db43d085f10cfa19ac17985eb04b232ec68d8423276a266c115436d825a0e4433e866b004a0f8c27c82f30e561ce42f585f10e461f743d58767075613740d3836c89bb1ce41d5866b0cfa0bcc65d87b515f10e46096867d0cd600941f184f905e600343d287a707210f8e012812d012211ec39c83e309ba2bc41d644dd87c60094567800d0f4e13740598e8089bb04b4048847b0e722bc41d843e3804a2b3c2f585f107c602cc12c43e387c619ac09680250cfa0bbc31e8cbb0b56137231ec09108f62bc226ec00d09ba1e8433586730e0a04b40128acf0cfa1ce40d584210c5f17ac2f68b7d276a2dec71e44dd825a0f8c0128acf012211ec39587230f56530c5788cbb13320a9e0d582a687c719f4335812d19f60bbc00687a50e461f740128acf0e7206ac1b6c421017f4ed47214025817e04b40128a590a5502fe006836d025a1e943d08783012200ec23d86730bd619ac2f88d730e0a26bc012813d0b92069c05f81bd09ba16043178259236a0e0ca7a83e3237227644f784831391)))) (q (q (ReplayFast.packedGroup 6 0x4400f81b9034208ac01192d9002e004a011d3bb1cbe399441288aa803f004400380030e561cdc39c872319ea2b3c0d08cd6800f000c00687390bd617b4003801f027a06dc01181111a360ec4211848b162e16ac2d4804519762c145818b0115f629f457e4045827a003439586730e7205a41648cd31cca2fac0a096bd0c6d008e0018007003e06dc33587230fba04f400680910e7217ac2f88767031a08fc1d88cbb159e537a00fc0070cfa1ce42f5866b00220bcc00f81111a360ec41b68422803f001c33e866b00220bcc001800d0e7217ac2f887670762007c11f941d06da0a6a00fc007049900460db8002800f06e4001c00306a60044003813d0e2a2a7c1c8813d153e1c5433587230fba00342f585ed06863304a788cc70a8e385a00bcdf1159e008a003c003000e00442f885ef038636e40bc8017001a37c45678458802f0d4c00986730e561f9c1a98091007637046b68e7b1a5e173400b814f097a154c1b2951d0e2a0e0c16093e5108a4d6c6768df30782361a009d2d906c900460018353012211ec39586730cf61cdc39c85eb233e004c1d796ed00221f643f38079120e4d7c5cd85b3172d0046001919f0e72004c1d7801106a6003433985ed0be211142cd891b003e52043fd401f812200ec6e08e7b1be6115c00b8393097a464c9ad40138022000c8cf800706a600343958739035a04b472f897b00261104b4f83dc80271cac33987ef001a02443fd80bf1b8239ec6f98073002e12f4025810900250046001919f000e0244160801106a6007c1d982bb14f6370473d935f002e0e4c25e8550803f04f41744011827a0b04001919f000e0034395867b0e6e1ce439885ed0e460634b7681ad087a397c1bf969f12f610cc00897111aea16b425584d905c620840918d14800f000c39587370e7219ac39181c103562a6c00380a9003e1bfc27c87dd0b59007e00185eb0be24e440e0804519761ce41d88091003e16aca6f401f800617ac2f8939103820d4c0d5804519761ce439187370e562a6c1d8800d0b5a385c00f94f0808b1ce439187370e5606ac54d81c10006011427c83430b59011600181c10356001c2f585f127220d4c39c83b1001a17b4b4f9239015a18040a2816d20e20204a788cc7008902a62f585f127220d4c39c83b1001a02a465d8bad1b7e35ac6d08017039a238a054c5eb0be24e4439c83b1001a48ea003c7390e461cdc39581ab1536000c2f585f12722070433e813d122216b2001c091007619f42f5866b07c602a408c82f308d604440b28d1b0846122c58b8007097a09ac18685f50daa345c6aa834b029e221400194ca800f122c0488dd91ad634b49c6827f000e053c816848126d5046605483e30e561cdc33e87390e460464088813d035623e466b411987c6046439c80a9075a19cc3358cbb0356047438284f9012217aca6f411d997619f433582ef0e720eb4006809108f632445d68e091c7a37641c282c512e90466335867307c60464aba87048233502c08e800d100216ac96b94f11c0d02a60d885f1023217ac12c838307c61f8ca7a84e70152070423581ad0cf61cdcb76811d0fb200342d6931309b2332491482e31bd60a646c58d531b7a25340904299801a024423d8299057a283c2ec887f1b3d0a669818b90836304743ec800d0ff6046405486730e720ebc0d84119815207040d6867b0e6e5bb433583e3023a1f64048847b0e5619f439885eb0e460b0421e82f11dde4724237846b001a024423d85ad26261364664922905c637ac4108a0f053102a608e87d9001a1cac3fd96e5077a1cac39b866b0ce60f8c08e87d905ce1c140d681c10e623254914857501de19f408c82f1001a1fec1f484370cf65bb42d6858d09b202a21f4c67303610f8e08e800d012219f439c85eb0cd617c411f83e307d20bcc567876707620faa1f4c3e30e561cdc33e87390bd617c439181ab15360fa43b3813d11f216b21f4c3e30bd6024439c83b107d216ac1f5c18d0a290fa61f18739076219f433582ef0456003408e823f276a10346d885db1c690f8e006811d047e0fa20d8d48108890476339866b07c606c41f58703023a0444a058f6887d719ac391800d0e561cdc33e873929aa255c1d6829705de376c9808e43205e388a0d8c3eb038206b42358091007617ac6e08e7b1ada06c46d184bd04d61f8c0e68df300963df21f5c00d0cf61cdc39c94d512ae426414b96ed038219f433582f10ce61cac3f3935f26ca2bfa1f1c6730cd61c1c00684d11cda176c6e043b3801a0e9e37f8df10b5649021a1c66b0e460d0a1c8c5eb0b5617ea1c2ce3d1b7e38846ec8d6b1b42005c1c9828115ad008e048847b0e7217ac1d590d9276a008c4c98bf8823b39ec006809108f61ce42f585ed120e0ec408e8ba486a700343a142999a2a344c6878017103102fe14c86730cfa19ac3809623017d0d0e09e83eb0fb901ce07d8dec803319ac33987050e7217ac68d801907560d0c24591d3061a01ca153d4f9054d0c3600685eb0bda2c5c8028b37166908e69da823882cb19f433582ef012211ec2f5816482231ce42f585f102220962173c00d10010b260068739031a261c74083b0849b08ac00685ed0bd619546b886730cd61c1c4ab829719761ce41d687230fba024412684f929bd06ee0068e2a815311ac219809108f619f42f5866b0232) (q (ReplayFast.packedGroup 6 0x17c2317c5071e8107869378f41034243a480a81e10c6618bc1bc81b9083918ce80a90e907fe17c2317caa3177e05044b88bbb0b722f2a315c0d712521962310c0050429180659c838b877a4372060d0150206439c76a8601107659b459c8383071643744ad909f052a50a406046019046214ca8f89971f3117f606e80d71daa41c47a043c7829e0f1a2fdc1a7202917d60db8ed48be306e487345ef83363e522f6c2030bd7497c42b439381ca035c87e8e951e81001600281d31fc1095e9f880312b6908763d385948183439c1c1838b04ae2a9c84f4005838a0e4c0e681d9202a43a40d383bd21ba43fc2ec85c90bd606b48738005001706ac76a40059f2a00dc87f80dd043a41d442c80c12eda2a24939909f19a2001400587b9014a440426c93b68bd73e5486e8387035a439a2f0c0d301950e4e0ec90e90bc205840e28e11039a405408792e326b250b41e6839303563b5406e8f9515a6437476a803721ee01340e285c90bd608749298859018212dc258909f2202579c87845eb839a40540eb8f41038a176c1f590fc8bc307641de90e88b9338440ab81550292053c87f90dd1fc23e541e2c1072c260f141dc87210abe0492246c1c50fc10e060de8f94868b06ac80a4181aa5a4a6c14d907082fb060421c942902fa169cb5d8adb02fa24920c2c345155506060c0818486c70e1c9be418187020604968418589d202cc21c82b1278238048fa8911243e0a4c357818506c600ccb5f848d1e6614021b1c181030a0d8c01986ef18f10d8e700936906c604a407b948f038612349a4459baeba36622ccc69f0fe65ca22b7c3b90add162e37482d48b030ffc72a43e18106037405e91c11b26216442d86c51512225cad380a307c2131c151869b04f622022b8d1290bb641ba2a8d28b0729153625984db1a9e2c9a2a3c051251d14565598c1d061e20e462744e986f24b42273d2bb28824d0a26fc44314b113763b982e8875f06fc1d744d18e9224ca245c6470cfe527cad6448182820864b7c87870e4e25f4590446f8d662e52235c53b154a480222dc5b917ed102e97e840b01a10726847902b03923d8222ccd371595115e1a686a3056210e4b0682f3052e4202159c2b30c41112634c8b0a886f4b6c78240c9a7ea1f6c9a040478192011a219c2b108724b440d59718827b1a8c09e4431ae1e081a204cbc7178a2f0c5da84091949108e97a89fe8843189ca274415ac4a06b49aa4413a6561d2c60d440d8d7230d2205c097025910265db851317890fd62f286bf0ccd0fb66128bcc870b0a1498683e6864f49fc193838487d703bc9594003800618ca1f4c0030d4d096e001825a860f000c18343e380061bda1eec00313110efe00190c28767000c50043ad800615321d0c0030f190b5600182d486ab000c1aa439d80061f121cbc0032919042e001810a8693000c1a443958006553a175c00305d50b5e00182d68727000c863439180064b4a1c2c00322c50db60018cde86cb000c7c9435380063c4a1a5c00312d10d0e001972c864b000c1d0426f800609ba189c00327bd0c36001845a85ef000c4b042ef8006572a174c0030cbd0b9e0018caa85c7000cb2642c980065c1a162c00323450aee00195dc854f000c8d0429b8006582a14cc00306490a3e0018d0684db000c189411580060452135c0030729096600183be849b000c1cb423f80064f3211cc003150908ae00193508377000ca1e41b1800650d20c6c003270505e60018944821b000c08641658006472a09ec003235104b60018684824b000c39e4123805600c42698938824325cc54d411d86e20f62050c00301da028208cc3cd2e5e1192088cbe91621011e0238ae903a63eea084d1fb289d03260ec8ae8801300240f281d903da3c3a004c0c90012400a064c1cd03ae3c5205fc0032a9102b61938464815310a43304091809e09b203cc4c709d1015e39d8972802705240094047839a262a022c03b00ad0096023922480471d3c43d401f851e245a00cc1571309005e337875e8027074464f40118e9e137a006c28d1a19001e0718d448007000c00689b3000615c40068c6100aa01442f585ed13ba18ac4d84003801a17ac33585ed0e46000c00381bd037e06cc008813d0fba1c54a99839d076604f404885eb0376176c69440118e721c8c39b872b0006069c54d8007001a0044a8d8df10e5619cc3f38d488023000c0de801e800f000c0d98007027a000c006809108f619ac2f880110b5606f40df81a7002e546c0098cf12651005e235800d012211ec33985eb0cd617c438289af054e006499491b504ea4c4ca788cc914e20322008c0070006003433587232a3606fc3ee823f29e238aa003c0030366005c008800d0006001c33e866b037e0bcca8d872b012211ec33985eb0be21fec3f7801329f24ca412c91b500fa0494ae1943b0e31004e33e866b05e617ac0b28d1b0846122c58b80131629005e003801f001a08fc00b401f8e721c8c39b872b0006069c0124017800e19f43358003037e0bcc2f885eb0ece00342f686550456069c39c8d710756408ca8d8238802702443e385d912750046001800d0ce619ac3818dc12a3639ec73b85d905ed001e0de80038e5619cc39c8003000e004409e8715036e16a40dc81a1153e008c65d80131cca1fbc8f98b8c8027008c925815d292500460038003001a) (ReplayFast.packedGroup 6 0x1140f0819e808b02bc80a807d20b206941308f95006e43fc0ac804504ea01ec0e285d913ce099c0fd8f4101ae086c42d885d0b1255fc67784bf220243c487e846d09e21214249426780fa43fc82c85d904ce06941ef8fe10aae31d4616426784c23e540d2807d21fe05640579015038a07cc0fe81ff20b23f847a085570bb2035c93d8cec84c302bc2fd407d815e4054005804500fa158c130819f9fc202bc80a81a5038a066c0cf8f9506c6439a130c04500fa158c2a9905901ba0cc203ec09f015e405403e81c5281e1e0c1308fe10342069c82c8f950bd632ba130c0af202a069413a81c503c207ec82c8e7f1fe502be0d281c504c202bc82c81e11fc206cc1c040af815e13640d281c502aa099c1b58ed484cf09840d281c504ce3f840de838180fa3e542ca916b0aa601043008d7c84cf0984022856322d5098605784d9034a09d487f815904c23f840f090590702099c76a438183c241640e2836babd20e32133c4d909f213fc0de90fd21e25db47ca80e521da22e2130c1a521fe056405784d904ea0124133905904c22a241c68ed506d6052c424436b834a04142174261834a04140e2826084cf04140e281b504c3211467441b5951221440db8ed52b4e3d040fc8260829713e427f90fd1a0243c2057c045034a01ec0e2814b20b205540578ed5036a575c87e85db29b6136c2b090f0836b41640428f41146a14b487e40af829641640d283df04ea07140de838103823e548738387015d052e0d281c503c218bc7f0814b1e8207e4674884524e621441308ed5036a06bc8738b391f29098687481e11fc20214299414b834a07847f0814b0c5e09d403d81c5036e3b546748ae7108a2124544836b0a5a569c28790fc808b099c82c85f504c240540428035034a43dc133905903c23f84082846910922114428814b008a133406a8f4103f243a4299c5810be11336026827500f645cc8e69101096212cc87890fd092a1216327853288d307847f0842f838a33a2133d0f7009a069413a81c502aa099c76a803501ba10bc26690fc885f0714038807b00fa09d40d290f7008a099c76a80dd006a0134299842f220228fc23484b1092a43c2234c0dd006a055491b442f834a05540268275038a3a9a133c2671fc206941309015008a0e060aa81c5038206f48738f95070e238c06b85fd1e820b04100842f21d1099e87b81a5038a07040de90e71f2a0e1c1c08d7c84c3099c02290f700fa06ac76a846920b2098425a84b1096e43fc87891010b2a194424a44699daa3f8406e83310703154c2ac916b21fd0cc67f081c52579099e87b81a5038a07840fd90591e82055428481ab10563b52113c04d007612c4a504045a1ee01340d28275038a011476a8035044e41640f08fe10296099c87e8545096647341308849202a04146744267834a089c82c81e11fc2011476a84d921ee0f7c0e284f121e212c42348261202a0414674884510c23b64242826703665db2133c07d22d6165476b86530ee61eaa130c1a503c23f840a58275038a07c47a080d50c2e14241984227808a3b5401a84d921ee01340d28275038a055406e822721fa13c487884b110fe40540d38f7d1f29089e06e803521ee01342598b290bb622d2022c4d921ee01340d2827509f213fc87e90f1097200ec130905902aa039411380451016427c901881d052e0a2ca0990c5170a0be41334261a1ee11a40d281c503c23f840a58b29008a3a0c0f8875d2029089e87b8469007612e402681a504ea01f403d815501ca19d44058861103a5a348808bab218a089c022920328260be41304045809a12e401d8275101622fc525807d2b3e22d402291b684c309d413041a580fa01ec86e8d41052a0a74862909f2202089c3199059034a18dc32190fd0c8a43dc1c084d909fe43c431c8469090e22ec459886d117e508ca7d82f92826480a1c0d0fd053a18dc14a909f00f601f46a090c504ea06ac80a8655029e0e0232ac0e50072012c409880b232633744448f4120e206f40e082c11f2a54e48734645a1ba0a740d28637052a427c01c807b00fa3504862804b0c66416432190fd01ca09d432281c51151191603d80710292055c7f090ff1aae181a321d597034918f60d190148c6f440426084bd0be743f4a5590f0834b437414e9101034a130425e84b721fa43c49f990f6834b071413a90dd00f601f46a090c500960a5484f80390c66416476a80dd034a48dc82c8149077a3f820d2c63320b23b5406e8295213e00e403d807d1a824314113804b053a440413a81c51c2243a431b8f41034a3f840fd90150c8a43fc32b8655029e3e542f990f10c86208c433863d2bf1195e25e84b721e243dc2368563094d195606e90c5009648da322c15709861764a5041a5838a0a7414a909f0c66416476a80dd220205240d290ff236621242ab8132834b052476a80dd053a440403d807d1a82431414a8275034a3e542f58212834b427c01c804b1c2217cc87884bd239a204c4249193274e57e480a81a50f69190e76a95210c7b06fc3da463781ba43140419513105e21c4a194633837207847f08295213e01ec03e8d41218a439c0d98f95145a06dc3da462f83c23f8408281010bde4052300c38721cd07860f081a1202907869378f4103c6057493781e103ee3494a2590fd0c5e06cc7ca80d31e824e8c417883b0c02))) (q (ReplayFast.packedGroup 6 0x28c7ca801921fe001482c81e11fc2002c2ab891d108a49cc0d081b9202a439c59c807d21ba287c87e40a3800a06cc82c4019800a41640d98f950372439c00c90dd03c22bd200cc00520b205ac2ca800520b206dc0dc81a103c23f8400581b31f2a051c0b587a7231e512c06990fd0e1203042d58450802703c4aac4005802643f4005800506dd004e0058019202a004c87f81811fc2058405e81a71f2a028c76a80dd0b920014101885910b62a2444b95a71e82052c0528e950f06437413a83e68303006480a81a71f2a028c76a80dd000a05d6bb88202817b002c00c9015017a0fac7a040bd81463b5400c9015002643fc00585c9000a020c0ba8fe1021e50b487b8509017905d60518ed509b2004c87f8019202a069c7ca80dd0016172400281012ef2154c1a340a3868a006600990ff02ea05b42ca8175014a3f840828049002643fc0b680a30032002c2e480050f4e440431b8de10aa604bc42482bf213e0a5479f93b91e81029600990ff00163844052814a82eb028c0de8f950382437400c800511ea439a0a5c01321fe04ee0b08594814b1e543cf85510abe0c4a051c16f002643fc107800b1c22028c7f08161008a16542c780410385028e00c813a808b059cb09810723a646f42af839c807f13e40c0940a8033037476a800b01ae3d0404785e0802717640028ab30017071401f905900163d040518fe1002643fc0228ed501ba029487e85d90aae575c27890f109760062052c01321fe12fc01f90590bba011476a80dd01463f840e2855700310116022801321fe028c2ab8fe0808b004c87f803f20b2028c7f08149038a02944218857008a002c7a0814b02c703a4296414b814a21344648849002643fc01f905901463f840a480490296176403482ce814b028c7f0803f20b2071448e81e70c7a3e52022d0fd01ca55aa009c03f20b2004c9fc803f20b2028c7f0800b1e8201140e28e9502ce05b47ca90dd02022e9c422884324e6215c6688caf02c6439a009c0a31fc2002c7a08045038a029487e8e9502ce05b47ca8ba701463f847ca810121ba00fc82c8845108649cc42b8cd121ce004c06e816383823b52009c0a31fc204040058f41007e41640098bdd21d207fc80a40a581463f840528f95020200fc82c80e500163d040b181ff21d2004c86e816d029207142f5862082c7028c7f0803f20b203947269014814b17ec0b3803f20b2028c7f080a51daa18b405bc553288102960058f41008a3cfa051c00b1e8200fc82c804503f608040518f9502b63a5487e85db21d240540df90e723a60ffc98d8bbe8147002c7a0820121d207ec80a803f20b2028c05280b721fe176410b40b7807e4164022816107250296051803f033e4162051c03f20b2053c08d800b1e8207ec80a81c510b2216c9398de72a32028c87f976d0bb2552c49890f70ac2136427f94db1da9028e0058f4103f6405401f905924e6546402281611d2a43f42ed830f189e091401f905900163d0410081fb202a01140b08e9521fa176c87490e707fe488c5df400b816e40540d6803f20b202dc80a80a303fa3f8400580d7038a069c7ca8101014a05b42f640a5a1ce00fc82c80d7038a240c86e40a3816e40540d380b7202a43a40bf803f20b2035c0e28f95034a215c42c8cdd151206b40d58ed501062b2c051951305f21ed48628b0725e61f6a005c03f20b243fc0ab80b7202a176432c885719ba0294820800a814b00fc82c90ff02ae176432c885b1bce2164544885719ba02dc80a80d7038a383c70581ab1daa020c05280a313c6554434d82a30d8a14248c390f709760b3c2a984ad02fe4bcc18540b7807e058c0b780b70409058e0ba803f20b2058c0aa838a82c705d41de8163037a3b548e9838302ea111c01f9059038a383c70583e121b905d601f816f016e08220b1c03f20b2035c0e28f9502c649cc42c820282c73e5401f9059029e157401f90591f2a035c0e282031f2a00fc82c814f02de59b405b8163088e08220b1c03f038a022c7ca810310ae213c0bb84cb02c605d4154885915121b1482c8e0f1c160f1c87e95751daa0e34a90869b23ce51420d2c03f20b2035c0cfc1c50405058e0e2803f20b22b8c0b18fe10292337442b80d70425058e0b1803f20b22b8c66e885701ae07141e090dd02aa084a0b1d0c5007e41645718cdd10ae035c0e28213038a00fc82c8ae3105e211c0ac8fe110e22bac84f814f02aa3e5486e839f23a505660a493a6807f011401f90ff02d605647a0804f01d601fa0acc1e11fc201140ac855b21ee015472e4159808a39740ac81e11fc240540e2805521ee14240b18849123a50020b1c83111865544a878b270be63b520acc5ef03e23d040ac90fd0a0e3a0c01f90ff03c23f8402281c5028e040490390f700aa530476a939f2aa105660f990e903e23d0401f90ff02d607847f0804501f234f4756807f21ee4314194855b061247bc4c7403f838a07847f0803f202a01f487e80f90aae041405c8845036a02be26c852c80fb155c2eb8df4807f07847f0857703e207cc7a0807d00c201a401f816302d23e5486e8ad30c060a2487b91010c3a31d4256407d83c23f842ab807d21ba05a401fc19b03e643a40f88f4103c23f842ab8577008a3e5401f90fd01f201fc7568547218a0ca4184898e80fb07847f081c505fa552c0cd893c808b) (q (ReplayFast.packedGroup 6 0x1d42e8409f80ea0d2404f4075887e110c03d8359016201d21a4c44326a61c9c38f918b087e137c356895109d210cc22b91c9034257fc1ec82ad82c2265204fc6ad0f7e0ab422185a90b56462c9a9843f0c4e14b4383834d0692027c1eb85e10b6a2fd461e8bff18110f5e5548ab515622d4c55643498e4e1c7c17a83491ca10ab622193530e4e1c7c2d486ad0f7e1a0c15882ad0ba2162c1a6834907ae166c23245e18b7e30121a4c15d0692002a2e8c5ab0a5a585a2e4c781073915762a285470aba16262c485c38b52311a2c4c5a90efd16062d48c088abb15142a385518b2e2c1a2a3c7f30e69151636993768a671fc4597453182ba512a287c17f0f0d13ce0a0923087270ab41c944cd8fe240c2255c45322d10e861d087970c3a159c25544af897e130c8a541798cf219c407781788927058422841ff855202a2086c10d2d4d006e00d81fe82fb006c0be448180361202235c01b08d50ace00d82b288af006c22b412180360482091c01b02450dde00d837680e7006c03944858036476a23fc01b0d750d2600d8348869b006c1a640578036015a236c01b1cb1026600d809888d3006c4e344518036342a217c01b1a69108600d8a428087006c0214419803636da204c01b19410ffe00d8aa487cf006c72e4219803608621f0c01b08310f1e00d8e4a875f006c27943ab803629521d1c01b1c910e6600d8e24818b006c06243938036380a1c5c01b1bfd0e1e00d8dec8703006ca6043738036374a1b7c01b1b9d0dae00d8db886c7006c6d44347803636721a2c01b12850cc600d926284a3006c6bb41978036065a119c01b1ac1080600d8d56823b006c48c407f80362192038c01b127100ce00d803280df006c03f406d8bb643e202ac5d90465014e100905280a3074c793404f8d9204b200dc01b068a01b42d5852c8037282400d804f0eea0dbc4f489b900a217044af405188a60d8a00dc345009e01444fb836f023a266c1fd8dc300de01b403887691502006c4c6405180da01545298530809f0d141b5836f0fbe1fec027811d12be266c038806f07f2014c0288be30746111c229898d0f9a26e208ec36f06d61f7c1a28373023a1fec1c08347009e0e1c4dc895f140611743b18741131a5b6c562895312f22034988932b25fe272c4fe89f106622f7c128918d0c290e1e1b78a7f070e0bdc2d98a68870f29fc1c38a56809f01bc0278051038a512c1cc43878b720dba1a3c371068d0e061b88447068f38c43c0834686e70dac1b7805500a60dcc96892cf266219e42238a0912f2276c34c874b24364e6c4fb436b87020dac23f836e8703257c0bf836f070227821b7ca1106de0d14036853086df31fc2a38347868e0dae1a2806d0b4e14b208ec77502390d164e98345009e0154641411d80a6014408e436386f238c21a3c9e913c216bc4ee434593a60d1c1a2805500a20dbc1c3838b0b6e0d8c2f2836b0ada290452b85a702fe17dc5198bf3291226f43a58697250a118c4a08c93131d0dae1c385b718fe0dac00a8c8113c10e2e2df8965190216dc4b1438794be320452283870ba22aca1c3cc7314ee179453f85a702fe17dc60e8a1b291226fc3a58697250a118c4a08c9313210dbe2d889e8868f274c1a385c306dd0e062d989e886df0d1c4e9836f0b622a0a1b7c9d306de16f4522436f80de014c0288547070216521a3c347183a274c2de8a3c868f274c1a3836f0b7a29b21c0c7730f4a2d6c39d8c5c86df01bc1b78547136e16521b7c5bd0b6e296a1a3c9d3057a2a0c52f89b710110d161a2834686d729446408a6686c731cc5268c8114c90d1e027805500de01b403889e913a6284463987f10fe6196c4fb8a0313fa18c428b914b0a123d721a2c9d30b7a27a208ec3ef02390cc602a80530d8e4e6a15fc6972e9e50fa133c6b72e7509863b787f1268d09263b787f126c1091683d81cd2041086e1ae8cff0009085e32396568427440c2ed905a8403176c64c41ff82e237bc09241f3a1ca176482841f18bb6438a0f0c3af075506d602a8123095d067e27785a7033e30540f8819f036a309c0f981e118d2305435b8c010d1a428c50487bd02fe31640918b5105522f8462d848f2dfe4ed435481f3033e30540da8c6918021a3485187bd03fe108493441ff898e1a34490891f119a56fcae48c6308f632120f9c1e10d925af40cf8c1503e316fc4ad41e1833e2a3c2de8c14836b2f240cfc19f085206d454581e1178a13bc5db86c903e107860f0819f08522edc34586d5036a2a2c0cf874d08524ed421284d909de4a144a488cf11ee45f4523944f2456027c23d8627066a0bb420181f303fe1ddca4d86a9172623020ffc6270daa413c934840883e7189c11682492cae413a0dac19f085206d45db41e18b4e3d1a0cfc4ef033e07845c086c916de07c62df96bd12b507865b781b58b7a13ba0d2ca070249067e2778b6f16fe2dac0cf85bd2ec5067e2778b7d16fe1a2c0c08b75276a10945b8943f1292233c47b8b6f0b4e42ac35b85b71e323d1c3708b730c4e47fc523917d066a2de423d809f0d522e4c2018801241106065b785b109dd052e2128b2f09dd03060f281df1fc902f60788222814b19b45ef87a128b5028e3028a29077d01f6a9a8041231100661cf949e801725dc0e14005800a41640f08fe1001600640ef9014803300140d090588017) (ReplayFast.packedGroup 6 0xd8c909806f1c6634fc07b80f30a0a36bc68f85dd09b6236201fcd0902c2017c01f81cb1bc60f0470989f9034a0a2414082850e4a044c2af8e3b1b9637e45d591c9293e08b41a98591069e17fc6429210839700fc684827b04ee09f40e58e131b9638ec3c0855f0ac60ee4173826e839709ec13e8e132aca38ea01fc03f24cd06c60728538807f06c42f485e5007e378c1328877115a017c2f385530282158c716959d094638cc2848d3f0fc20fac0e141b18bd2179401f8de304ca21dc4568d090bce06c42a981410ac638b4ace84a31c6614241928d3e836317a42f2803f1bc60994437804b00be357401b85e7127e36540818805010a06dc68f403f807e36bc095803f1b5e0f0470983cb00be35742af8d09039638ec0d8930e839700dc0b0822f0396231c069889b00de024c1458dca8397158c716804d00b608bc25b958c807f0f34713805f078227e47098d5d02c20c7c01f8e2903960764101885710b622fc44b80931b9608bc17041cb82c2072c18d8590807f058418f83c11c260f34713805f1aba00dc01f81cb1fe60c743c1804d0c0e38b20e5c1c503964d646ca431d863e016c18e9237097a38ea18fc0e501c638cc6fc828d08a100fe02f8d5d006e016c68481410ac638b40ec804d096248dc07280dd01ae38cc68f803f1a7d0c765d5859101a60c6e3c18ff285c35ce471d41a59a1209ec14482811bc638ec6e583cb07a2069216ad3dd1b2908be2f385e50aa6158c71684b7093d052621095b519b60a5c018822f07022feca8b406584f209f46fc84211c75017e032805f1c260584684827504f60a046f18dcb07a2474c1df806f0abe4622032d1d302c234242f485e500ca20741328de307a20e742af858e80cb017c1c18e1300b6224a02fcd09078a0ef41e0814123a64fd42c6405b8bd21794032805b1b5e053c0aa81491aba384c6bc83c123a6378c9e9805d8bd2178c02f405b80b638dc0a9805c80bf0e0c1cf805e80b7016c6bc814700b9043e0d78d1e80cf066c6ca405f8486372a02dc05f00ca17a42f2805b038a07bc0fb81f51b2a389c69f808b00ce378c1328d372a25019e1e08e1302a201760d98d5c80b7017402d80650bd2179c2f282d51a7e019c07f810f020e36546ae808b02a22014709886f078205161328de280cf019c03281451a1217a42f385e528f250b48de85530abe38b41ce849f118e21b4132831a85ab019c03281451a12179c2f280eb05c251e4a1691bd0aa6157c716839d093e231c43682d50637378c1e08e1323a605446ae42e1804e032a16ac5e90bca099215bc147006e012425a8a7481430f8c295927f09ee0282155c2ab03c6077c78342ab9e2a07a47dd422998a6113c2268b4726ce2efa043c0970b4901661a8852b00ea0f5cb2a87fd00b20d4460883510b7a31aa02cc075066a0164043894911ee3004345826717dd021e02c807518021c6c5f84059856e0c6c490831d05aa2edc40688cd0a3639ac7388e6f0d1a0adc03a81c505f20b042639167010e08a47af805922f908a615b8075063e16f45f68a8b25c228bc1c98bd8810f146c17c82c122520b6c17090bb06663bc41148317010e435c15585bd10c62fb42688f0a85ab01d418d8921101a0c7428d8e6b1cde1a3416a91350866131c8b383fd080a44a40d690288867305c2dc8c15180e4c44adb8141182651145b7431d8d6a1adc60b431b866a10fa16ac51b1ce2071417c82c1066a0c6c18e8f5f0666016416a84c50866248421fd22b27561ad460b44338a361a3446684e2885f16dc61543d7866a0d441eb807518a10f5e6268bf7181648ac60e86f312410cce77880591ebd09c6154946682131a3408492e0818f1b3c138915d09e60ccc25280c7075d0d5e5d791f8869b1acca3143498ffa086a011c23d119623cc482816f11a22394011426b841a081c07580cc84a3094413543478daa0d740028c21161d0b6629d972300350abe28d8a78831b050463a9313092d02ae15791be805700ac01380ab068d04f603f81c280eb04f403a85c300ea04f45a48c5280eb01d42d484430a6638ac60d85b1180901d622180750a66063416c868d1c56146c53c85a90d560bd661f86cd2d7a3c7c55842d98b5216ac715829f97ea08fe2d88bee831b16a422185331886110c2998e2b0b62110c2998c12827b16a43ff409f8b662fda03ac075189a137c71540758a8a157403a86c905e901d62a2855d013e01d409e8357027e110c35687bf069a063497d842f0b910636b9587d50272137c2ca85a90b5614c409f84430d5a1efc8e9818d01560d241288313047e327421982d9053e0f5a219c7bf025a11cc2b9434980620d220c6c4430d5a5c64157818c87af0bb4058806e869b01d42a2813d02720d321abcf5505e906a60d48523157d097e0ae924a827b15742a284430b360f5a04dd3c9289501d604f855d0a8a110c356843326a616ac380807501364f2421f409b8886166cb9583570d5a110c9a987270b52097c2d5846509d204f44a88ccf0062026a1e9cf8905da0a2c1e9443f8e3e1c9c5f544338a8a15743f982f58b5232a2171d1b10fb60bd20c6c7810f7e070c2d487d505760b8c128818c885f14f412880ab085d0f5e2d485cc86930abc26b812c813f16a42a2809f0fe61574654409f8aba1514221918b087e137c04f898725ae0d24aff89948693))))) (q (q (q (ReplayFast.packedGroup 6 0x3d468f80211af2016c30e95f3095a00c42a988bd05f2060c0994019807600846bc88bb116621844368cdd10b200646d7803f00d2018c25d84b9097a12c471b8e331c7638b40488df9014e357404980ef01ea34fc68f81cf15960be41818de32be600c445e40a7804235e402485e90bce04041018803038a073c04095851a7d024e2f485e502ce2eac0a24091807e12f471d84b91e7638ca01fc0191b5e22cc42188af007600846bc81130336357401f80a701e500fe0cd8d5d007622bc01f8e37004235e4024805b00d609d40488df9050a0a1c13f8e131c76372c3d3839f23b902460108d790092016c457803b00d609d401f8e37033635740b388b3117e114471980911a7e03b469e809281e705646ca4091807e38dc0cd8d5d02ce22dc41188b3117e00ec09f8e2d012203cc50a8d1e827f179c2f2813e833700ec45780191b5e044c459884300422e9c6bc413f8a0a1272089c0211af2012402d81c7039e07446ca8d3f1c4e23fc6fc80e300d60a1413c8e130776378a01fc0191b5e22bc42080211af200fc6ae81010a925802053c0dd00cb068c68f403f916600646d7803f00bf069c6ca403f908600846bc805b038e4e9a01ec1bd1a3d0066459803b007e006471b8549007a357200cc8bb10da018445b8823115e22cc01d80211af2012402d85e90bce017c719811301a603dc07580f100d637e469f8d1f00ca0a1413f80a70106378c7098dcb0582200c00c81011ab9044e02f8e3302d622ec4368061116622fc01d80211af20244049d53d1c59024645788bb004235e4024805b0bca34f413a806b01ce37e499182931bc648746e5405f82d622ec4368061116622fc44585e50bc603e40378595025609d43c185530c82138471d805f1c5901862f284bb097212f42588e371c6638ec716816b01f2017e5d58b610097378c78b8dca807f22bc42080211af200fc9f78d5c807f22cc01d803d804235e402485e90bce06bc0cd8d1f1b2a021408288028043016c01f8e3700be378c048815f077a389c0308e29004209d413e82791c7637e4198836301ee03b40798e331b5e34fc68f85dd03aa0c244f140218126357401b809100be378c025803f1c6e016c2f485e504ca20744368021052a044c6fc803d1c6612fca0f88151a3e039406d8daf1a7e07d43f0403d81f600f2089c09100420a542f485e500be378c132881d10ae024c6ae8037077a389c025803f1c6e016cafe8e3314de00f46d780f501de347c69f81d5195d00862f485e500be378c132886f23260184714809102be00fc71b85e31b963c2c1608113097e130c7198e3b06c60a746fc8021058e347a089c5e90bca017c6f1826510de464c2f18dcb1e1602441dc8093076221dc46e886d1aba00dc0308e2902be012c02d881501a611b471d86410c7e1e0c19f969f1bf1024e048805f1bc617a42f285e3020e474ca0d83831b9609dc9eb40618122017c6f180611aba041c04982772836372a030c03f1c6e12ec04883bd1c4e017c6f1805b0bd217942a48061117622bc436884104ca09a413c82f9061237e469f80ed28ca0b52048c05f1bc600fc71b85e90bca384c13d826510de21840898d5d012238a409ac4bb00c10246709805f1bc609ec2f485e504ca21bc8c981131aba04946e589f9007e38dc43b88dd0122095c71d41258bd2178c1c48242822700fc71b8e130bd2179402f8de304f6099443b88dd012238ec68480931c52474c051c9f301460a5c30287752ad9024e2f485e500be378c132881d009600fc71b805b007612ec40581b3037a36bc06e8d1e812317942f187850512130c320405f8782384c01f8e3700b617942f1805f1c761e1414484c3113901862f385e30a92122202fc3c11c260f441e58d090bd2178c02f813507a20f2c68487250126072c0488df900be0a441e08e13007e38dc02d804d096a044c71980e700c238a423893f113e6372c8e980391aba0e2499e4113807e38dc25a804d00b629bc6d780e300c238a497a847127e2136427a8dcb18ca347a049c0911bf2017c14883c11c2600fc71b805b0bce17942a985671c5a013425a849f118e22fc44d91a50706474c6ae803713d657f46d78a6f1c650246089813f028204e41b18e330126159c29e8e2d034a036c0708d3f0122347a049c11300be0f0470983d1079634242f485e30b92024c092411380be0f0470983d1079634242f485e3022604d6092839d0127281c8e98dcb1aba0e241219193112a024a089c3d1079634243928113026a06940e5ca0d1c5904d61e88d09026a38cc07280db1b5e34fc0fa836c826b034c1488a6f175636bc09a80dd01ae347c69f83172a59069601f8e37096a013402f83c11c26016c68485e90bc60184714835313e6372c8e980391aba204c1c4933e80c300fc71b84b5009a016c2f385e50bc600ec677806b113222b4457849f091215ec2a483e51bba357202fc2910782384c1e883cb007e38dc6848061034a0a0414281131b9637e41168353063238a41178233144a072c02f8e2c846700fc71b813906c638cc2eb8e2a845f0f0470982811b9606940898d09050a37e41a98e29045a0c643928061079a389c1e883cb007e38dc3d683a11c5a08bc16f82d10686072c1a582330aa6365437e836503ca38cc41a8d3e845f0a4402fc93702b6017a0e5c343075611da02fc5e70bc6) (ReplayFast.packedGroup 6 0x19a039c0610342407c0a081e300cf556c7a840658a0603847228ab30a9a235c0f2911d09b244642ca8495079227fa031d44d225100be0fa802f036e407c0818f5101165b140e28ee50442470c18581770b4e048c42a852d094e20c4641955080c305742c7405980b2584a02fc1b71dc900ee8838281007642c202ec7571c55016e85883bf23a501662e491d280970c947a8403f81c6035c8738f51007e41c43f08059282500fe07284f9225100f68379107006e16343c1916c8077441c722827b050a0a2486690e7225a55bc1a9402f83663e92010c1a1203d0066149811c801b00ec00c8d3f001a38a427895d68033179c2f480211af200646ae8101007a01240178d1f010620144228ba7007600846bc803d00323574080802f1a3e01242f385e90106201c41180771b5e00c67f8952e805f003471494ab007500660068e29007617a42f1801902ce00fc0188d1f09ea03d403095a9092a01bc6e5802f2a0a58cc1608bdf04824f4404940318032059c01d80211af2016c2f180311bf203ec22893230526012c6f18dcb10de21b48c9884b1aa2163c1c185532b3604a2018c05f001a38a401d80311c7612dc9f98e2c806300fc00c81670bd2178c02e8833006201bc049829710de372c8c98c9a80bb017c031803f003200ec0108d7910da024c07c8daf00ee017442b88a68063006401f803b01f236bc0188e2d00ee03bc69f85092aa1017601d800d1c5200fc00c886d012603bc69f808310d600f40108d79009234242f485e7100603fcb19805d0145017e01f8019007a00ec0108d790092016c2f385e500be22fc40e804b1bf2037c40a888b00ca38ec04980f91b5e00c471680b7093d019601f801902ce17942f180f2809700640b3803b0bca03ec22893230526012a02fc03f003200f40108d790092016c2f285e3121a202c06e80df1b5e37e4210951b1c761e0c320403f801a38a400c8167007609d42288df9050a0a1c13f8e131c76372c3028686803300ec0068e29004235e471b803f27e638b425a8019036622b46d7884d03ce017a030c0f502ce32fc037403d806e00d401e8d5c807738cc01d8daf01ca003471480211af2016c2f380670bb601846ae8101042a215c45f8843134a0194a674061834e0182033c0211af200ec0e98dae80c3365401d8daf004235e44588e3280770034714803b1c6e38cc0108d790092016c2f485e702d606846ca8105036e347c01a80e1010a2014401881f00c234fc075806f04ea204c259953b2ee638b2030c0211af204140ed8060807700846bc803b1b5e01cc080810500ce3572039c03b1b5e00fc03981b31aba02440108d79009217a42f381b71a3e021440288450261024601b8035021e3572039c1a11b29018606d800d1c5200846bc804900b617a42f3880500c22114282812f00cb38b42a992e680c317a42f38b56807738cc25f80e50bba00ec6ae803700ca00fc030406580b6217c089821480c3016c46482ce807700846bc803b038e017a01fc00d1c5200846bc85530ab24b9c716403b9c66177407284bf001a38a40108d7900b6085442b88bf003238b42b084d925ce154caaf863b00ca365200cc5e70bca156424f400d8bce178c00c800d1c6e12ec09a84871aba024400c800d1c6e04d46ae85e70bc612ec24384d9036636bc03b80211af2069c6ca81050076012402d85e92bae55d469f852d1a3e39e404580fb100a200c6fc882d1026207c43a83371595003600c85e70bc6003471980731b5e03e401f80af090d00fe0068e3300e636bc0b580f900de09d401f8d5d097a12c40308e3b1c5a21bc2428b612326384c0928dca80e701cc03bc02103a635e2039c0731c2605b42ca87a51c8101ce2f385e3003201dc68f807309b2121c25e8e3b001a38cc27580dd007e35740108d790202016c6848caf1106228442c838307120b04abb8dcb07d234fc3738a3880e703740068e33004235e401f8d5d020200ec03995d71a7e55dc31a4077801a55d47194073804235e4024805b12ce029c6fc400d803200ec0108d790092016c2f385e50bc612e424384db1a3e003470981b71b5e039403987831c821e8471d8289022d01ce00c85e70bc612e424384db1a3e01cc0d58d9480e700642f385e30972121c26d8d1f036e36bc2c680211af203942a985db2abd00362f385e3003212e424384db1a3e00340db8dae801b05b4006821d1c75003607285e70bc6006425c848709b6347c01d847b004235e4024805b0bca189c96b8783022e09f414382831bc637e40068dca807f006401d85e70bc6059c01f8e3b097a121c0d98daf00ee384c04880211af2012402d85e50bc601cc6fc828701c601ac46e80f38c821e0c2ca4077836636bc2f385e3003200fc71d84bd090e136401d81331bf201dc71980a797623902034c58f0ee6165201fc167003200ec2f385e3007e121c26c80a71c660d8c6fc80f31c2604cc6d780f900d2576a099c285004235e4071953100bd03ce3d3951a814f178c2f38019007e01dc24340919c6601de26d803c80d310242ca403f82ce17a42f18069097212c47198e2d06c637e40188daf00c203e44378b612326372c12082c7021d00c60108d7903a600c469f80ef232a3902018c16706c637e40108d79006210645d58e1300ee378a018c5e90bca03d468f80311bc60c0c22c82628063)) (q (ReplayFast.packedGroup 6 0x3c7f68147006e216c010906f2abe085480f86bd03a2446447f80050062289a010c0192256013489184b5004a3e9401f8043001e3fb408080212252552c0d08add0096407a010c021009a448c00c912b004a3e9401f80432daa003c7f6954b1bea0adc0ed81dd00763d440469118809b00fc0078fed004a3e9400c912b009a010cb6a856109e244a425f84ff1dca13640a382cf034223a4ad7901e809b009400c80432daa44ac2b084f1225213648378e2b009a01a49734043801e3fb40128fa50202051c82e403f801e00645d1403184f20a1486683bb220d006600c8031008500f60a38037144d00c600c800f1fda06840ef901e803300c4894800f1fda00947d28101028e00f40b5812b0b2a154c0978849007e00646be403f801e3fb40128fa5028e00dc024807f0f4e001489680e70982174a00cc383001e3fb40128fa5028e00dc024910724aa006400280e7050a4734aca84c1223a0524896403d806244a483780e5007d00c6012803d0062083cac44031807a407c025800f1fda00947d28101028e41bc0b581b71dca16540958553025e2114544806100b644640fc80311ea10186a26906e809707140078fed1c8a076c025405b8f0603e40b5806f040209d40078fed004a3e940a391072aae412a01ec1a1007a154c0078fed004a3e940808147008604bc421885720de06ac6578ee4808741bc00781d31fd900fe0078fed004a05d47d2403d83563b940d0803f22464fcc88e81ab1dca41bc06e858f0b1a378401e9439225900f688380251f4a003c7f68049097a0a2401e403fa0de003c7f681d3004a3e94080855b2a46210c42b8cae804b06cc0124039833a407a012d06f001e3fb401285db0bb244a489581a702ce163c80f85532772079c0de8f51108a3b940778a89015e0e32012d06f001e3fb40d3901f037a3b9406e8e4c802700fc837400f801e004c60e400f801e0242009c00f002641bc045800f010a004c83781570aee003c030830f1c560094b6a92e7224612d42aa893111ce23b445f88c50936119c9ed8043225100969a191d2801f004c8378e45007244ac2ec800f224615a42b3802500b60c3cb6a91d3189e041c0b8824d0f59016e009906f007244ac2ec8c1c804b004c8378039225617642a98061004a136402684f1225101360ab80e50b0a0c3c2c34025804a003e009906f007244ac0ab85d90aa6018425a82cf11ce23a445f8a89164e126c88e8467001e0134894848f20de136427a8e3f1dc901362a98061007244ac25a801320de055c2ec82cf11ce22fc24d8467164e447447688c500870394abd85208073050401c403f81ba00fc77240399c8a157c0b0801320de019402d85db225216540339107008a1e0c2b280390ac6448c02685c900861e7489684b70512084400390e7092603ec991949d0526433492a86131541010e3c18161002641bc7228043017e001488c81d9000d0196009906f1c8a05540a791071f4a05041e2405b802641bc02d912900ca016c894816100c2004c83780730ac6448c2b2855f00723074187806b038a407c3158f511d2a09d40778c4f009a528411384b7223a44b427884090a5d01ce2b191230aca157c01c8c1d061e01ac030801320de07ec7a881a70356275c7d2406b989e0134009906f1c8a2accb6c81d9039a446480f81bb11fe0ef48968005220e12dc071922e80b730741878c4f0aca157c01c8563224605842a98061002641bc72280e500d609d402d8ab32db207645709119000a06ec1de8ac080b7154c2b18077224500e672280370072016c7d2406b8966013445a806b09b222b40394077838a12cc030801320de06c4293885709b222fc039d59f2ac24474233848e80c301847d2801320de01cc03b81c50126028c80f81c3020655d489480e50a06141c68291231ea24b9c07496d522d621e2051c07300ee05fcb62830a812701cc048c01320de022e2ec8085a4ce44aa03bc07300c2004c83780770bb61764894912b2aea534c0e1407780262acc0c8878f2db101ce009906f028201cc89585d915665b640ec81cd0baa446480f9381255a314a039c1411c8a158c89185030a12012c89440698ee65b5403494a70c36459497c4069a24615ac281853d27b644a2032ce4501c6037406b90e71dca3d440b1941309da13ec136406180c2474c03293431c5501968e980611c8a01a4891850300ca44a2034c5630c0e129c23a83b280cb06f48e9817102b6546c2c780690086157c56383bf0f6a2c52030c15b002641bc72285db0bb216c4894912b034e25dc0de951b00d2163c8e980430abe11ac1df8ac70f6a2c4a009c1b30025017e1818b2a805f4d9c10d40138026017c017802122563e940a98553225212fc2eb82cf11d22a240818db3036e5b5415e8ee50ee6282c26c945a80bf004c89580f900ca407c29881b31f4a018c0a98103183a047c41d805f038a07d40308f5080cb07bc298402f805e24fc80f80132256019489485d71566078c9378f5080cb14c4017c93f005d018eac996d480c3022c41788532aa216c40bb40258ac2448a009c0610282004c030814100c6068480f8ee5010a01842b191230aa6140c012911d164e20a4ab1402580e6057403085530aca157c2b1912302823b940d0901f03663e9403284b3010a39142ca802500cf1e7c1894025806a441c01d8151004a) (q (ReplayFast.packedGroup 6 0x4fc2d48c3b0b8e145209fc5af0b5216dc604413180ea2be2097c01116ed04ae5c5819082531fc43b787e881b70d7446f8004815f04141594065adc61fea011d6fb03120d12008c02300ca004409985ab00ea16a45898bf518362e3c604401180ca008c00885b11819004600883690f7a008c0948755024a1fc42d5876f00ea178c65e8135054a109c34a823d092222342239475122900460118075015e004409a40af825204942d487f1015e001403a8bbd0682297461740af80ea16a45de834114ba0d72008c129024a1fc42d58011015e2ed2008c065004604a409287f1002202be21d935680232f040088bb880cb008c09481250fe216ac3b78075070604bc098918b0b5210ec0578bc5177a2c245da8bc30d1e146c00087bb0992036c359824905460ce431395bf00c902be011812b0b5216ac011829f025204943f8918b070601d43b785ab026204bc011813f0b6a029c26680af025204942d585b5014e14ac56884cd09921d4c3698425025204943f8800116be098412483df0c4e39ac0a3413f825204943f8918b084a16a41c180750ede16ac098812f004630fc60d8c410bca1acc3a9851b0002098412483df0c4e04fc0a3c69b054a0da43de973722ce199c448892111a20e3c36f82c709c5008e09481250fe216ac3b780750706145458a8bf7183a1a6c2d48c3b00463124097813123163134625843b0bca1acc5df82a523d1008e2d48c3b025204942d58bf700ea2c548fe823d004623cc21d8173177d05162e08c3a827f131c60441318d4a04c42b08c84826b16c458641338b5230f2097c5ab025d04c63248623293e47da08bc075022d04be03a8a590fee193429f804122d6094a094c10f189e16a44aa8c42823b16d42e08c46821f047408796dd025216a45de4129976e16c45df410f824a04742a387831c5604bc08781290d1e04c409983690f7a16dc60785e50c62457c6024133985a301c618851714f23062098c11d081e0492094cc4d1822043c2db8c32821f049408e8783081e38ac08783df0f065acc230818c821f0474092812f28fe103cb59810f169a2cfc5a5868f0a2e29e45a0410f823a0494097947f081e0da4230915b0cd2043c62f85a90bca1d9447d8c4118ae1d6c0948c22821f1d1c0978427024a0474a3f840f22b619a415283690f061a3c2fc833924d6043c62a82370eb647dc305871123dd04be0958075162904ae03a85a9161a16c458941298f76206a092c5a9160d04763c1811d1c55047e0c785b11f95047608e80a70b523c7a08ec5b5014d043e3b2810e822f16a4589411580ea2c42089c35d185e0012087c631069904160168027022a01c2081c51927022f42048c09102ca0d2c15c803281ff1edc263920f0fa503ce16e835e803b1b44997801c81cb03acadd888e81c708148bc828e81c3010c00240dd8f020ba206dd655167503661828cb681af19e417d8cf705e103562af85c8818f074c74c4011847a0042060cf05156502e606c8fd6816f05c49a186f90b9d02be1a38c22807700ec279915d056a0ae41be8e1a814f012c05395d30171012e55989ed155a02bc55e8ab315721c6c2508aa9129223dc46780a70ede02dc3668aab057e16c4baf85b71e3211ec5588ab5155e189c3ab963924d24b14307949f094a012a05bcab915562acc2508aa9155a02bc55e871b129223dc55b86b3275641cc8e78627119e029c34b87b7057e131c8be966108f60b0c9348a90814f2acc55680af157a12845548abb2622251c47780b9016e2ae44008729014d02de2508aa9156602bc55e8abb262225244678aad0d2e2aac8be894b101e2bbc28885df01ba02dc23e894711de1d2c4ae89590182478c3c589c12629030605c80af156612845548aad15562aec2db8aaf0ef25b9422385b1156214ec05b8483156a1d9455b8647276208e44f28a9481732acc4e78abe816f12845548ab3015e2af455682bf155502be55985a90309029e9798ab681473a842eb8e9e81430a1417e409385720e4414c832e81230dec89b408b855607ac0f681e51df5021639d856e80ff15b41f68f492eb2445203bc3ed004215b454c40739872338a035cfcd1d363f447ec8bcf1f8d013e3e0804e80ab015456c907680d32bb42d24065923e1b7a031c445276a003a030c4a70c49016e0b8825913f101363938af280971f0c16c40498f7a42ca021c111186500fe3b98eda804b106c012403b88ba031a015c43d005500463498010807312d425740378d0205e2018c2ed14d5007e1e1801e804b504c65140178cee005a010c0c1203207ac7dc40138ee601043d6400f8042004c00c800f174600840078fed004a00c47a880d503b600e47724031804a07140db80211c8a3b9407080df2252028487340258042034c00c800f1fda00947d2925d2daa06dc77280e12b2644a2010c019225600c489485d7004100c601b8021003244ac0078fed004a3e945d196c30bb241bc07c8030806f00dc00c912b0042175c8948e45064900de00c912b0042175c89480ef0bb241bc0078ba31fda00947d28101028e00dc02481c5017221144249273007e473401d96d5023d00fe00c912b001e3fb40128fa50202051c2bf811e807709d401d816900dd00c6031925c80430064895800f1fda00947d2804d2246008442391ae80430064895804d224612d40128fa5007e) (ReplayFast.packedGroup 6 0xc0456890490bb2434a001c0110f22007c01984450b3e01cc2a08543056614ec21287c30f461ff41aa86a300061c1435886c70d12010a03bcb3f0b6e2d0a021cc1d163e010c03b8b66808704949a5894122c2010a03bc01117ce2e64681407380221f0cb55829b0ff9010e90c8b3123f100ce019801f008610443cd80a70f220ba422a812a808711a4019c0a7003e00cc3e187910f3606e40d68121008e14ec1ee40338f361f0c12c85a100220eec1f8801f077a1e6c3c883b505d21e8c3e182590a82029c22287a5021a080425389bb0162150c15983f30582169c97a8e930372167c56f833d073600b457080ef0a32323c1438027010200cc11a82d70fca02b2018c5bf0b76301a016c6d7039a031a013c0df24d90086b7697230b460e8a00fc0110b4e00b4013819f003e1f0c3c8879b0f4a59540108313024214ac0bf81a118ce4b1c0604021802200b4b2a83f107e600843cd85a70f221f0c0868027033e007c3d2853b0b4200c40db83e70f86165c9258a1f12da0db40218ad11525010e1768ab31ade023c7ef40318b4214ec016879b0f221f0c08681c3214a2cb41ee833d014d00b6008801f0ff90086008801f0ffa1f0c3cd8021004e168418996550022067c0bf81870342034478280a68043004414a8027003e1f0c3c8879b0f4a1e8c3fe803125de527c1cb82e92cae00b41ee802100222a9c014819f1a320fb422f8011033e0d7406880431646029a010c011033e0084053402d852a2a9c016941b08c20f9c1048fc9038500c6008801f0ffa009c3c8879b0f4a1e8c01887e52d7a00440cf87fd077a1f9403b82950f8601cc0468e2f190e0414a0d81c280e700441de88370246067c3e18091020a16941a195b3056600cc5fd91c7045a14aca5696571a320fb45f989df014e2c8c54986d900e502463e1859f04b101de3e182eb10e606dc7e48f0518ce081455940318022007c3fe8295004e067c3e187910f361e9456493072eee06d433486790cee1b4417d8105283600c47e480f301b202441ee8076812306dc5964031827a0bca013c01f002258943fe401f8062007c26985412c0d007e018801f0dea1bb43e18027075e0e5c048859f0259024600f8031004e1f0c1d783970a8600cc15982b5082e590c04c80ed1659009e37a86ed0f86009c26a80db025a0acc15c8095082e2cb2018c0a70022007c37a86ed0fea1e6c0e293bb006202440cf81270dda1bd40e287c301b602641dc83af01d2134c17740e9838a4eec78240998f8616841cb409186f208aca2f841d0a820262018c7c304b2167c2d0812d06de0c1a00fc01107e6007c3fa87c30f361e8c4e68a3b2922067c07a803101d203f41dd825908ca1b2c1d6829b065a41c4046809081fb1e6c3fa94910f2203f44b6812681fb1f0c004924f035234c41b683b909b903a605380318062039e1f883e6811f023c7d090e5224a0b2c770901d0202039c9e2408f8bae05342ab901b1e523b7a018c0f50f36007c3d189cd14760fcc3c88121165a024404780e90062033207ac17f0022007c3d189cd2922067c0d087a50f361fd43d189cd29221f0c2d08313072e096463383b706562acc0d4906703a63f9203fc4c109861f5a018c7c3075a0a6c05a401f80221bfc3fa87c30f221e6c3d287a307e2080407a80ef003e1374b7c94710a760b241db83b5033e47b4194861b035218247778030803f004410080f901de03d41f986eb0dfe1f0c3cd809104560c4c12c801f033e47b419484ad0fea1f0c3d2810b038605fc78281a900fd02462a185a12d09002e008812901fa04c43fe81c5008e070c0058d8d0ff60044022815b020e46f4b09805923a6159c29e853b27ea4d041f7969114a616b43ed86f10dca0242098c24503b20794806412f80221ff2094c48d001103f60089307024e00240e2897122b65954b1286c901fa4ed400880c91001049e09381d903ca4002093d067039a4062043c91301a214ec04340fd8fc205ec20140b787de02dc21e89f8816f04a41d2824707de1dd41b8817109ce049c0d981bd19aa04bc05b87af0df6102450980fd04e60f62097c129074a049c2c7412987de10f44f941258022314208bc0111889045600896fe821f004463640e188c2029a06dc6ed0dea0aea03ac011080d018e0088062802730dc008c01100ea004c098407581b6049407087f11c56004c03a813481c304940708d232e510386009813f0229036e08b80138026301460e85a90b62306a009c5ab01b60af400980e10b522fd434d85a918862fd42c4859918820abc17a40db8026036c34f87f72e5203862d4801116e9036e00985a91882004c03a85a901b630bcb2a87ff188d036e00980db0b52043c0708bf4821f16a435b8c0881c314ac2d48075021e0d742c08011177a2dd4152844101c2049409987f12315043eb2a812481c31a6c2898e0517c1036e00980db2dba16a461d811d1561036e3aa85a908aa2754094406d8eca1d12009c125027e004c6168e2b0fe204bc03a87bf0b920fbcb948441028d004e09f80750f7e01b43aa87f1124e0384087801101b617241f797290026051e49786a50e2d036e03a80da821f1dec7ab40e18ef63d5c3f8892700ea0d74070406d80da1a6c4e28955055e1b4c08785990b622dba036c23f17ed014e02985d900d904fe2d4813f1876051c2e28c52828f)))) (q (q (ReplayFast.packedGroup 6 0x11c0e380ef01d6071caac812f0396054409f814301ca1ccc04940e581ca58fc2e64093819e024cab341cb81d6463caac96810e15071e05381c72042077c7f741c783ca071a0acc77b02b1071e8c29020820f4a6c0c34051820e014478381d71f9d071609c806e812f025caf0408f9e863cf47a6808f1e9d047615884392bb2047401184ab0e3904761588c5306f25884b7d811d014d07060908f0482230484007401d88ca0f3400e410780a207640f68efc800b029c0708005020e117494685b902220bdc75b410788ba4a9a002c0e1014e04bc002845d020d06a63458267124220342d8841282f306a40bc952e837b1d2c38d92ed169d06d63688392803b5cc400e402f8daa00ba058c6d50161028636a80a080231b5400840af815e00720a4c149003902de05b801c809f013c00e41b1842e00720d7c48b003906a65ac801c834b339c00e41a399c200720cfd7190039067658e801c833728c400e4191942600720c6ca3b0039061e272801c830b0d5400e418388fe00720c0d4b90039005e00b801c82fb331400e417b881200720bcc2c5003905de20f801c82eb0a9c00e4173aba600720b6d47b003905a68ec801c82cf182400e4165a3ae00720b1d1ed0039057e112801c82b7494400e4159a45a00720abc64d003903a636a80e8825f1b5409741558c9600720a9c7f50039054637d801c82971be400e41438de2007209fc6e5003904ae365801c824f1b2400e41138d460072087c6a10039043634e801c820f1b541ae410586a20072080c529003903fe383801c81f31c1400e40f78e120072079c0ff001d03c60dc83c681af16c404c4087a58e021a064c45d090102f6090810c80a307ac02840858e5e0212025c143024900be1bc96fb031200ba00ecad50096313400e875881631184b628141288a03a203bc679260e01dc05e91ad036e0b8a03bd3070372070406b8208803b1844058801d00ee041c5a6817f0b4e227c5648bfd16fa111cb6f40b1989a30cc2db8c10803b28ac00e8c40814310540978112803b1b4c62640118ef21fbc36880bd01ee00743bc87ef0da25b2406480b118ce07142a9801106ba03cc3c190e3042602840a08fe881630324058851715a216c42d38c40819302c400e87790fde1b44334930706ba2ccc87185070a063cf4870802515a102c600e87790fde1b4405e816f260e03dc07880b119622d746598b2506c21a6419c8bd308de07fc62780c9170d03de96380ed014d03c6b6487790fde1b4400e8c6700220d7460887a106ea3f2c0f8401d8ef21fbc00e80f101da082c02540f18ef21fbc00e80f10416029a078d6c900221de43f780bd01ee03c407e817d028d03de3689307019103c6b1281211e4503b6078906703da3c9200ecfc9003a03b420140bd817a082498381152eee1dbc3688fc9019210c2078c1d92e29009e13f802681cf2c6c08740bd8016029a047c7850709008639d8020811b03ec675407382562b3200cc01901f2080400c80f902d64c4c0374019803201cc292401982d601cc00c822307de54d200cc07302d602f40a8924b011a261c3cf8041011e018c00c84030fd9023e1cc945e8033006409380fd0b820402039c0e702a2041404696c902d601cc1bf83f90b26062c031813f084a06dc1e9407384420544082808d2d9203c403983870e1101ce04683df0aee0bdc1b8881104ba38ac0a58073011e1d0446d932b128e23bc3c587630d56311a047cc430b6631ba039ce2b01ee01cc2d8808e829738acba08c6a820b16340dc922302a2054c0dc8019020a0fbc093410582a206e400c9223020a16e408583ef029504161f7810482a70544046858d0f2a1faa0a8c08d0f4a03ccb7080ee81e305ac10e408d82a202340788cd2811b02340b5822308c204fa0a8c7a5011a06e400c413f8372027207bc5b3022d023604680f187de4c3a046c0f1011a054407b800481e31e9409f955908c203ba046c335084a02340a880f119a61e7c1da83bb0442054c9ab852501ba32a20a9c42501fe100cb9792af08c9054610092d6829f1c94b76414d83422b220a4c35914c1051e0c48042804f0b1c013410d821a2dd209fc7a52a6904f63469694815f1a8c3e080af009d04a65119284822704a4089835d000a16cc59941358ef64cd203fc237129d007600e84028073344403f803922a502de17b80b682671e6410c412d8f5e000c3d4409d81de003a032cf4701b501460f48050808f011c10380a680670ae404e400387de000c019806508a60dca032c79b0456000a008c01100c904a60088348824f004454741218022067a086c0110301042e008842c820f004462c410580222a72080c01112b503fe00893b481fb004427740f58022428a079c011253d03be00887fa81d3004440040db8022300206cc01119f9031e0088be48183004467240b1802232d2056c01116c902660088c1481230044638408f8022330a03bc01118d101ce0088cf280ab00442224043802216b200fc0110ec1000e01980030f860e5c0bf8056800700443c8801f006611142cf807300061fd42078043002230742d384252d7a1ac45a38c4d17ee312c6288c0b177e0aa434680538bca03fa021c011003e00cc2d380030fea14ac3c884450b3e01cc0dc853b0f4a010c23080548087169c295817f088e082410383c102be0fc4570805300ee) (q (ReplayFast.packedGroup 6 0x179473580e90f061904486890f117e337454484e100f216fc04184350172103405d4049898e1adc009868b0f6e30746148415177201b40948f190e1e1d245d9891f122a012460f82a5168206d4587406d9772004c345862700de252447b806d245501be9428a2f0f9e2ecc60f8bdf00e901b61438513098e004c34588cf148e138c25e806b0bc617942f38e6b091203a445d87832d1d01ae26386b70d161edcb9b8a63011209c201cc03b0fbe04bc01c85132b0e39ac03585bd183901ae28984c700261ad434592e123fe04244a48627119e23dc5318a4709c648ac161847b0b7a38ac6249269162900e6602806b002600ec970894911ee1ad434582f70332302c5b786db0c4e01b459f870d0b8200e45db406da762170428780a680d7301c2dc8c0a802701ac009811701ae0492009c7df082a169c009406b824a02442de809880cb169c01d403d9442252447b868b2e92019436d851d0a3e143436e894711c213642cb8b3f180a047c2da833906761d2c29b80b3014e00f423d942b2d7901a62d78c06807b274429a854b0a9e301c2bb8583007a050441080a280cb1ae459f40138122049400980a70b7e0262009c03b00ca03d4230915b2caa1ac404c930700d216dc0094069898e1a3406380c1015a03643de82a90bca12641fa965d22ce235448f89090a1648ac181861880cb019405380990b7e0492032c46122b619dc57280428077036c03480a700762fdc5f780652d6616dc5f94065807601a4053806d17de1a2c5fb806b082a01945b6874d0f96252447b8267128246045da8369167a24ac48585b12e12111c5fa816f0ef60454b62924300ae5af4001807707a901b65f7803b00362fd42d88bf680d701a4053803b00d62fcc44f8042807700ec601406980d22fdc2da8bf505ee16ec5f9406996da00ec6018069176a0b4cb2a8b3c80d72fbc2db8bf680d300ec20a8c02807700ec05385c117ed00ee01d806903262fd2034c03b0b8a062c5f9403b976a01a422680a708962fdc59e85b917e600ec287809f17e901a60348e2b00d2116c5f985b30b7a1704053806b0a1e2fd2035cbb501b600ec63e8c7716aa0bdc5eb8663170501a622d8bf3176a036c5fb85b30b7a17040538141007e2fc40348c7b007631dc5aa82f70f9a2e0a034c0db0e961cfc413903480c303fc07b810d28ad017e0ce806880ab0354a69404f8b4e066400d40398316029a01bc12b020a04640ad4035806e00d42da8e2a806b00d401bc115014d00d660485bf1c5500c621480bc805b05ec3d840278afa072200dc055024e05cc01b812300360164053915b00ae009c19e83cd005a14ecb57830d003e06c4254402d80b2029c0b980311c55009e02a803700b2595402f952d02b2049c00d915b0b4e029c09181731c561f0402780cf2306021c068840b00f6034c081802901025c8c0868113028649342478255004e15f47e081d32011009e4918039039a0e6c143802d004e2b7c0df81df00d5009e01a8027101640f442189aa80bf021c41b4059824e5af2027c0972bc202540c2401b806e03c40dc8093088e00dc09181731c56049c00d87250e5a14ec2cf80af0366013c09080e700ea0ddc1ef83bb08c2029c03085bb18622eec036893500260fdc588404f8a8614ec0498d91012600dc02a85a702e638ac2309655014e026c502804f203a077c7f5401b812600dc09181731c5601543e085a509aa133c3bd801b02421184053809b2ace013c80e81e31e99013e05385d72036078c7a54037824e456c0d0805502e638ac01b81890b421f040bf80a7034e06b4b2a805b038204841ed8c66806f07f401b9359024e52041e78055127e05cc71587c10b42168c1ce80bf029e048463385a7279100de0b98e2b00aa049c3e092092dce14ec41b96af03fa01641de80a700de01ec0698239079a5954a4080bf0242007c2d3810d0ac2168c0d081ab035a013c47e8c67074e052c01b81f3217a18348cb82c1011e41ac8218f251d7e16fc656805e811f075c047406f824e5b9c02a8837241214ecb5781731c561f0469280b501ca168c0c482f7017e048409c801f029e319cb9185a7021a06142b0806f0c1a093c66c40e5824e117cb7340b5824e5b9c02a88370a76482469281731c56052c0c485a32dda319c17b812080ab03940a9858d2a6a1de402a859502c205ac05a96ab02fe13f410240b5814e02d49009297067902d60d680a7028614ec09396e70ef202d4027819702a20c84a7940b5814e0ffc94b81890381015602a85a30f8203940a9858d0ef2049cb7380f9027e015405a930f014e14ec9899535009e06240d3810d0226007c12d90eb0242595405f8436816b16342d1836680ab03940a9813f261e029c09380f902ea163429d96e7262654d43e08a97240214b494b9635031a0cf48e980b500aa04d408e835a80ab015416d80bf2ce6007a05ad723038602d45b1801f017d04fe0728153022903e607281530b1a1a0c98783670ce2049c07281530b1a14ec34185a52dce0f849899535027e03e4037816102fe049cb7387c1014e0c9c0a8c2f7038104fe07281530b1a14ec34185a5034e049cb7383e1262654d4188835b05a223fc8759607014e07140e040eb82aa058c0b680f702265d5a072c127241205cc2c64093824e456a045c0a70126022a012d6b322b64c1c33480248127) (ReplayFast.packedGroup 6 0xd9c2d28147022100ee00f80150002040401c8139005b08040164039994e066c3d940058eea057c0b381570eae001401f83b90f5500de57680190d81007e0078031003e03bc00080372a6a009c3e185a702fe48040d1852d0cde19dc0ce8595084204dc0714037801e00c400f96f9160d00c600786890021009e0078b06803f003c017801f034200540dc82f7013a0f1c090401f801e00bc3e180a701de000401889f51b1e007c0c485a108ca00dc05f817100c5007e00780ef014e00c46c7802f0022169c00f93c90559007e007802f01de004400f808d0b4e16542968994803f003c07780a70062363c09d800f005e048c2d380ef014e00c46c789f50f8600040088995279200d41e780bf004e15ac00f8177095100d63e187250e5a14ec1ca4031801e00bc0778001006a491408380310b4a14ec03940318062004201ac0a7002204c4018d2b307d633aa017c00f195100ae2d38ca8804b00442e085bf001e305a011c1ad03720cf200dc3e7018900460078b07001e314c01280a7002211341148189177d0046007812500362ddc3a68c53002238ac60e802f0056008c2d38449009656f490d8c4a805f003c629801100021da40b48c4a8057003c00d8b77177e0da407e81250e9a1674629402580362ddc00880012c3a2efc1b4817f0b4e00ec07e8e2b024a05a460e80c918961f4cb498c2c8037003c3e18c53024a004400096a5177e38ac2d3803b0d2e0ecc05b8169183a2c54085924d1896302c15282ff00a5005600780728023003c6299721002a064c0084015801e04946298b47177e006c0078b47177e0aa462980151896179436181250022302c0128b77149e22945318064804b000400880b71c55005600780011c5600445a38c53024a005458f8bbf055200942d3803b18161a5c38980b7024100960078015177e2d1c629812500372b1458a4015800238ac092801100462c5400a8c490bc61d2400781250d322d1c151801102fe314c36187b7003625244a0890122c213141ab92010ed630b200dd321024900563b895c100ba06ba009c1ad034203b2008cc3b2e02003e000800f02e638aa007c00f0002049c2da96bd014d003e007800100363022007c00f0b7e029a007c00100b100360dc916e800f088400c817b00990016211816680070c549dd823b04be27ea000c0030b4e000400380052c3a0282002c0030b4e029c0008415000a05146234007823a000600185a7160e003400080051812001c05385bf1875001e00296b3085e30ea000c013000a0034000818f187606a46044001800a00345a2801318361f0400380030d1602cc00780a71876302401a871b0b6e06a43b78949128230ac19a88f723023c643138001002200c45ba970b2c0a05bc22396bd0282011c0dc840280231abc0598171087a00ac30a80ab04a25ae2000c0030166000420196bc801f00140068f1f187500362d38002800f000c30f8005800e00140068bbe800f001c006c4150aa1001e2d88bb7000b001c2d880070b6a029c2a8800f0aa2001c009800d0b6a029c0028b6f00221a2c001803d167e0aa4054816f0b5e301c98381412486303c135820d0c5200a40128c0d1dae48448f740118026111c231890b167d001e60580070b96029a003c5510026165c01a876f000a2ecc006868b0f962524b558b47032a17944e24005800e004458a80130aa20034003801118161a2c15285cb000a28844a48f1b260e312a008c0110b6a029c2a88597130600d2008c007001a004c51089490b622c3443e85970aa200d459f82cd046e0dc41f781e0800f15440098597006a1dbc00680030716001c2da80a70b62003c01e85b1181a18a4355400fad6601a2003cc0b1892172c3488007014d003600983fb0062000c345800d00ea0e2c60f8749001e25243e4400f87f6004c018800d000601d41c58c1f084a301426586b70b2e1edc3e882a111f20cd40d48c1c801b0fec00980310856000c345943f001e1adc26585b1001a2c541c58c48801f004c21283fb0062165c2a88035181616d405380b12576301c08d81bc801b1edc4a489410fa223c42009628800f5aac5a34003808600e4017800d0072305c0068c05001e0484027800300920bdc00a4003801a003c0908013176e10ac5868c0b2b0e10940278003264a111c17b806a80070034605958700261a2ca1f804f0076000c00380030ede00ec54b80a5034e303403f83a8801f013c00880e9001e0004024c0e9001a561c609954b22a900460068bb72b0e003401d80130fa6013c0248447264a000c60580070a762b240a680110b465bb2003c7831296203c4a388e1129223dc6038015257e15e42dd8c0d0bbe44340038b692caa2d7c9d54049801a00ec009804f181601ac024816f12de0bdc5b7406b980e00542bc85bb01c244c2024c0130fa625048c0894911ee233c3458a9724022dbc262896f0eda5814a2884e30cca08c436d82871bbd003601c803b2b0e0034017c415025e00ba006c7c30092004c084868b287e252447b922b050e233c523847b0a26131c271862723fe01b47158c5318922efc3b7875724d201ac096810b00020032036c01302121a2ca1f894911ee48ac14388cf148e11ec28984c709c604f4469862723fe1adc2db806d14c601ac1618bbb17822c2493480e9179616fcb7a80a680db037c14385130d6e))) (q (ReplayFast.packedGroup 4 0x7c001821f044205ec021810f0eea07dc01b81b7033a03ac280861b0aea0c2a001c00f0016068400f8005037206cc0db8009011632a40078001078e11943ba92bb025605e40018061030e58442d280710e4a00cc06192048017003c0048005014e007c0008011132a00bc0058051011611a495a81ad034e4acc07b81a5030215c403d81490f4e0b94090400b805e169c0048005014e007c000815f0022002c011833d0ae2069c0a385a100b60482005c02f0b4e004400289950012029c00f8001248a03dc3c987a70016051c125400b801e119419183d900420dc400a4009801e00ac00280010012068412f815d030e010c01a85a48013010c0088005132a0584053801f0002057c01a9723002611a400e8009001601f4065401d932a06b402a8015824215c2009c011132a00040af8161006a019c0dd805f035a534c971803d0ae1001600780a7003e00040af8015007651340209575064a00fc022855f0ac603540e180470a5a010c0a3800501f6168c090849508f2004c1b58465056a0072023c00f005500fe007801f0002057c01d8325002a0104a268773014e0cf4782802b007b010c0a3853b073a048201dc03b003e005401f852d01f600f201fc7730f5a021406e8042807b007c3b980010e4a05c42b5803d0cde0594239403d8086) (q (ReplayFast.packedGroup 3 0x600f80010006001401881410071001e00780ee800b0014001801f00021dd401385a702fe048c02b80090a5a001c8b58de100be05ec00d81612e860f6406680290321001e00f8001000d002600f80012312001e57291e10a1e005caf98162800b007c0008003043e08840bd8009000a000400f8003043e006400383e723e645aa002c01f0002000c10f822102f606dc0d981b9000a05f40cf800b0032001c57b800d01e5002e000801f0006087c110802c801308043d84005803e0004001821f044205ec01b8005002e581a002c00303ee000400f821f044205ec3ba8043000a060c1f8828d009a0f62002c00f0002) (ReplayFast.packedGroup 0 0x4a029c00080070062009cb7c817f0265)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37755 : (runProg 6 (evenMask 217) (s37755,get4 s37755 0) p37755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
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
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h32 h47 h64 h78 h91 h96 h100 h103 h106 h110 h112
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37755 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3316 u96 96) u112 112),Z7297,(R u1 Z4 1)⟩,⟨Z748,(R (R Z4458 u32 32) u96 96),Z748,Z748⟩,⟨Z1455,(R (R Z5596 u32 32) u96 96),Z1455,Z1455⟩,⟨Z2600,Z6469,Z2600,Z2600⟩⟩,⟨⟨Z175,Z3538,Z7466,Z175⟩,⟨(R u4 Z984 4),(R Z4670 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1726,(R (R Z5665 u106 106) u112 112),Z1726,Z1726⟩,⟨(R u117 Z2750 117),Z6716,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3778,(R Z7687 u64 64),(R u1 Z389 1)⟩,⟨Z1134,(R Z5081 u112 112),Z1134,Z1134⟩,⟨Z1973,(R Z5849 u112 112),Z1973,Z1973⟩,⟨Z2906,Z6905,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z631 78),(R Z4163 u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u121 Z1280 121),(R (R Z5351 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,Z6210,Z2254,Z2254⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7076,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3373,(R Z7369 u64 64),(R u65 Z24 65)⟩,⟨(R u78 Z786 78),(R Z4518 u103 103),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1498,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1498,Z1498⟩,⟨Z2661,Z6526,Z2661,Z2661⟩⟩,⟨⟨Z244,Z3591,Z7512,Z244⟩,⟨Z1023,Z4947,Z1023,Z1023⟩,⟨Z1790,(R Z5720 u103 103),Z1790,Z1790⟩,⟨(R u117 Z2782 117),Z6759,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z464,Z3827,Z7749,Z464⟩,⟨Z1169,Z5132,Z1169,Z1169⟩,⟨Z2052,Z5990,Z2052,Z2052⟩,⟨(R u121 Z2931 121),Z6934,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4275 u106 106),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1329,(R Z5401 u112 112),Z1329,Z1329⟩,⟨(R u110 Z2328 110),Z6286,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3095,Z7132,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3420,Z7412,(R u68 (R u65 Z64 65) 68)⟩,⟨Z887,Z4592,Z887,Z887⟩,⟨(R u78 Z1545 78),(R (R Z5628 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2690,(R Z6565 u64 64),Z2690,Z2690⟩⟩,⟨⟨Z306,Z3644,Z7571,Z306⟩,⟨Z1076,(R Z4991 u103 103),Z1076,Z1076⟩,⟨(R u4 Z1837 4),(R Z5749 u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2820 53),Z6784,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u91 Z538 91),Z3873,(R Z7807 u64 64),(R u91 Z538 91)⟩,⟨(R Z1203 u32 32),(R (R (R Z5237 u32 32) u96 96) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2126 121),Z6070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2947 57),(R Z6981 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),Z4406,(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u91 Z1375 91),(R (R Z5515 u32 32) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u47 Z2411 47),(R Z6346 u64 64),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7183,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3486,Z7439,(R u4 Z153 4)⟩,⟨(R Z938 u27 27),Z4626,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u91 Z1598 91),(R (R Z5644 u32 32) u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u53 Z2724 53),Z6646,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3710,Z7645,(R u4 Z347 4)⟩,⟨Z1116,Z5021,Z1116,Z1116⟩,⟨(R Z1946 u46 46),(R Z5797 u112 112),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2883 u64 64),Z6843,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4080 u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1232 u96 96),(R (R Z5270 u106 106) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2223,Z6138,Z2223,Z2223⟩,⟨(R Z2998 u106 106),(R Z7030 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z719,(R (R Z4440 u32 32) u96 96),Z719,Z719⟩,⟨(R (R Z1415 u27 27) u32 32),Z5565,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2507,Z6406,Z2507,Z2507⟩,⟨(R Z3233 u64 64),(R Z7237 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,Z7302,(R u1 Z11 1)⟩,⟨(R Z755 u111 111),(R (R Z4464 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1470,(R (R (R Z5600 u32 32) u96 96) u103 103),Z1470,Z1470⟩,⟨Z2607,Z6486,Z2607,Z2607⟩⟩,⟨⟨(R u1 Z182 1),Z3548,(R Z7473 u64 64),(R u1 Z182 1)⟩,⟨(R u4 Z990 4),Z4704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1736,Z5694,Z1736,Z1736⟩,⟨(R u53 Z2754 53),Z6725,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3786,Z7699,(R u65 Z418 65)⟩,⟨Z1146,(R (R Z5102 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u47 Z1995 47),Z5914,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2910,Z6909,Z2910,Z2910⟩⟩,⟨⟨(R u78 Z635 78),Z4186,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1302,(R (R Z5375 u106 106) u112 112),Z1302,Z1302⟩,⟨Z2268,(R Z6232 u64 64),Z2268,Z2268⟩,⟨(R Z3074 u64 64),Z7087,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3380,(R Z7387 u64 64),(R u65 Z29 65)⟩,⟨(R u1 Z817 1),(R (R Z4526 u103 103) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1507,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1507,Z1507⟩,⟨Z2667,Z6537,Z2667,Z2667⟩⟩,⟨⟨(R Z254 u14 14),Z3601,Z7522,(R Z254 u14 14)⟩,⟨(R u53 Z1038 53),(R (R Z4979 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5725 u103 103) u112 112),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u117 Z2786 117),Z6765,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z490 u106 106),Z3833,(R Z7758 u64 64),(R Z490 u106 106)⟩,⟨Z1176,Z5157,Z1176,Z1176⟩,⟨Z2072,Z6006,Z2072,Z2072⟩,⟨(R u121 Z2935 121),Z6938,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4288 u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1335,Z5405,Z1335,Z1335⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6298,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3099,Z7146,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3427,Z7417,(R u4 (R u1 Z90 1) 4)⟩,⟨Z897,Z4600,Z897,Z897⟩,⟨Z1567,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1567,Z1567⟩,⟨Z2694,Z6577,Z2694,Z2694⟩⟩,⟨⟨Z328,Z3651,(R Z7587 u64 64),Z328⟩,⟨Z1090,Z5000,Z1090,Z1090⟩,⟨(R u53 Z1879 53),(R (R Z5769 u106 106) u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2834 117),Z6800,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3877,Z7818,(R u4 Z551 4)⟩,⟨(R Z1207 u32 32),(R (R Z5241 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2151,Z6082,Z2151,Z2151⟩,⟨(R u57 Z2951 57),Z6992,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z707,(R (R Z4423 u32 32) u96 96),Z707,Z707⟩,⟨(R u91 Z1379 91),(R (R Z5519 u32 32) u96 96),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u47 Z2415 47),Z6358,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7190,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3493,Z7447,(R u4 Z157 4)⟩,⟨(R Z943 u27 27),Z4644,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5648 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2737 117),Z6666,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R Z7659 u64 64),(R u68 Z361 68)⟩,⟨Z1120,(R Z5029 u112 112),Z1120,Z1120⟩,⟨Z1951,(R Z5817 u112 112),Z1951,Z1951⟩,⟨Z2892,Z6857,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z589 68),Z4106,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u57 Z1242 57),Z5309,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,Z6150,Z2235,Z2235⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R Z1420 u32 32),Z5575,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6418,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3259,Z7251,Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7332,(R u1 Z15 1)⟩,⟨Z767,(R (R Z4468 u32 32) u96 96),Z767,Z767⟩,⟨Z1474,(R (R (R Z5604 u32 32) u96 96) u103 103),Z1474,Z1474⟩,⟨Z2611,(R Z6492 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u65 Z206 65),Z3568,(R Z7488 u64 64),(R u65 Z206 65)⟩,⟨(R u68 Z1006 68),(R (R Z4908 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5699,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u53 Z2758 53),Z6734,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3799,(R Z7722 u64 64),(R u65 Z427 65)⟩,⟨Z1157,(R (R Z5118 u32 32) u96 96),Z1157,Z1157⟩,⟨Z2032,Z5962,Z2032,Z2032⟩,⟨(R u57 Z2918 57),Z6918,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z640,(R Z4228 u112 112),Z640,Z640⟩,⟨Z1311,Z5384,Z1311,Z1311⟩,⟨(R (R Z2292 u100 100) u106 106),Z6242,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3085,Z7108,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3386,Z7400,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),(R Z4552 u103 103),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1525 u14 14),(R (R Z5620 u32 32) u96 96),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2671,Z6544,Z2671,Z2671⟩⟩,⟨⟨(R u78 Z268 78),Z3620,(R Z7530 u64 64),(R u78 Z268 78)⟩,⟨(R u117 Z1058 117),(R (R Z4983 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1822 4),(R (R Z5733 u103 103) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2806,Z6772,Z2806,Z2806⟩⟩,⟨⟨(R Z517 u27 27),Z3854,Z7782,(R Z517 u27 27)⟩,⟨Z1180,Z5171,Z1180,Z1180⟩,⟨(R (R (R Z2081 u100 100) u103 103) u112 112),(R Z6028 u64 64),(R (R (R Z2081 u100 100) u103 103) u112 112),(R (R (R Z2081 u100 100) u103 103) u112 112)⟩,⟨(R u121 Z2939 121),Z6957,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4300,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1339,Z5412,Z1339,Z1339⟩,⟨(R u47 Z2403 47),Z6310,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3103,(R Z7162 u64 64),Z3103,Z3103⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3443,Z7424,(R u68 (R u65 Z116 65) 68)⟩,⟨Z908,Z4608,Z908,Z908⟩,⟨(R u91 Z1590 91),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2707,(R Z6600 u64 64),Z2707,Z2707⟩⟩,⟨⟨(R Z333 u103 103),Z3677,(R Z7617 u64 64),(R Z333 u103 103)⟩,⟨Z1103,(R (R Z5005 u103 103) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1907 117),(R Z5779 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2847 117),Z6823,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3881,(R Z7832 u64 64),(R u4 Z560 4)⟩,⟨Z1212,(R (R Z5245 u32 32) u96 96),Z1212,Z1212⟩,⟨(R Z2162 u46 46),Z6106,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2955 57),(R Z7000 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z711,(R (R (R Z4427 u32 32) u96 96) u103 103),Z711,Z711⟩,⟨(R u91 Z1387 91),Z5528,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 Z2419 47),Z6374,(R u47 Z2419 47),(R u47 Z2419 47)⟩,⟨(R Z3183 u46 46),Z7194,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3501,Z7453,(R u68 Z162 68)⟩,⟨(R u91 Z961 91),(R Z4651 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u65 Z1694 65),(R (R Z5652 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2741 117),(R Z6672 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3733,(R Z7666 u64 64),(R u68 Z371 68)⟩,⟨Z1125,(R Z5040 u112 112),Z1125,Z1125⟩,⟨(R u110 Z1961 110),Z5827,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2896,(R Z6873 u64 64),Z2896,Z2896⟩⟩,⟨⟨Z611,Z4120,Z611,Z611⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2239,Z6170,Z2239,Z2239⟩,⟨(R u121 Z3027 121),Z7053,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z733,(R (R Z4448 u32 32) u96 96),Z733,Z733⟩,⟨(R u91 Z1429 91),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3291,(R Z7271 u64 64),Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z7353,(R u65 Z20 65)⟩,⟨(R (R Z782 u14 14) u32 32),(R Z4487 u112 112),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1487,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1487,Z1487⟩,⟨Z2639,Z6506,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z218 65),Z3585,Z7506,(R u65 Z218 65)⟩,⟨(R u68 Z1013 68),Z4928,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1782,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1782,Z1782⟩,⟨(R u53 Z2762 53),Z6748,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z436,Z3806,(R Z7740 u64 64),Z436⟩,⟨Z1162,(R (R Z5122 u32 32) u96 96),Z1162,Z1162⟩,⟨Z2042,Z5978,Z2042,Z2042⟩,⟨(R u57 Z2927 57),Z6926,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z651,(R (R Z4263 u32 32) u96 96),Z651,Z651⟩,⟨Z1319,Z5396,Z1319,Z1319⟩,⟨(R u47 Z2306 47),Z6260,(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3090,Z7123,Z3090,Z3090⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3413,Z7404,(R u4 (R u1 Z38 1) 4)⟩,⟨Z873,(R Z4579 u106 106),Z873,Z873⟩,⟨(R u78 Z1534 78),(R (R Z5624 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2678,Z6550,Z2678,Z2678⟩⟩,⟨⟨Z301,Z3637,Z7555,Z301⟩,⟨(R u117 Z1065 117),(R (R Z4987 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1831 4),(R Z5742 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2810 53),Z6780,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u91 Z529 91),Z3861,Z7801,(R u91 Z529 91)⟩,⟨Z1186,(R (R Z5195 u32 32) u96 96),Z1186,Z1186⟩,⟨(R u57 Z2095 57),Z6042,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2943 121),Z6965,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4372 u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u91 Z1370 91),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u47 Z2407 47),Z6322,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7178,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3470,(R Z7433 u64 64),(R u4 Z144 4)⟩,⟨Z915,Z4618,Z915,Z915⟩,⟨Z1594,(R (R Z5640 u32 32) u96 96),Z1594,Z1594⟩,⟨(R Z2716 u100 100),Z6622,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u4 Z340 4),Z3691,Z7633,(R u4 Z340 4)⟩,⟨Z1108,(R Z5010 u103 103),Z1108,Z1108⟩,⟨Z1924,(R Z5785 u106 106),Z1924,Z1924⟩,⟨Z2878,Z6833,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4069 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1224,(R Z5251 u112 112),Z1224,Z1224⟩,⟨Z2198,Z6122,Z2198,Z2198⟩,⟨(R u121 Z2976 121),Z7016,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u47 Z715 47),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R u91 Z1391 91),(R Z5545 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u47 Z2461 47),Z6394,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R u110 Z3200 110),Z7200,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3517,Z7459,(R u68 Z168 68)⟩,⟨(R u4 Z976 4),(R Z4658 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1706,(R Z5657 u103 103),Z1706,Z1706⟩,⟨(R u117 Z2745 117),(R Z6688 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3762,Z7673,(R u68 Z378 68)⟩,⟨Z1129,(R (R Z5075 u32 32) u96 96),Z1129,Z1129⟩,⟨(R u110 Z1965 110),(R Z5842 u112 112),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2902,(R Z6900 u64 64),Z2902,Z2902⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4140 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5346 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2243,Z6193,Z2243,Z2243⟩,⟨(R u121 Z3037 121),Z7070,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z739,(R (R Z4453 u32 32) u96 96),Z739,Z739⟩,⟨(R Z1446 u96 96),(R (R Z5592 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2582,Z6453,Z2582,Z2582⟩,⟨(R Z3312 u96 96),(R Z7282 u64 64),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,Z7298,(R u1 Z8 1)⟩,⟨Z752,(R (R Z4460 u32 32) u96 96),Z752,Z752⟩,⟨Z1459,(R (R Z5597 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2601,Z6470,Z2601,Z2601⟩⟩,⟨⟨(R u1 Z176 1),Z3540,(R Z7467 u64 64),(R u1 Z176 1)⟩,⟨(R u4 Z986 4),(R Z4672 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1729,(R Z5667 u106 106),Z1729,Z1729⟩,⟨(R u117 Z2751 117),Z6718,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3780,Z7691,(R u1 Z392 1)⟩,⟨Z1135,Z5083,Z1135,Z1135⟩,⟨(R u47 Z1982 47),(R Z5852 u112 112),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2907,Z6906,Z2907,Z2907⟩⟩,⟨⟨(R u78 Z632 78),Z4166,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1288,(R Z5352 u103 103),Z1288,Z1288⟩,⟨Z2255,Z6214,Z2255,Z2255⟩,⟨Z3052,Z7077,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3375,(R Z7376 u64 64),(R u65 Z25 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4520 u103 103),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1499,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1499,Z1499⟩,⟨Z2663,(R Z6530 u64 64),Z2663,Z2663⟩⟩,⟨⟨(R Z249 u14 14),Z3593,Z7516,(R Z249 u14 14)⟩,⟨(R u53 Z1027 53),(R (R Z4966 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1791,(R Z5721 u103 103),Z1791,Z1791⟩,⟨(R u117 Z2783 117),Z6762,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3828,(R Z7753 u64 64),(R Z466 u14 14)⟩,⟨Z1172,Z5136,Z1172,Z1172⟩,⟨Z2053,Z5994,Z2053,Z2053⟩,⟨(R u121 Z2932 121),Z6935,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4276 u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1330,(R Z5402 u112 112),Z1330,Z1330⟩,⟨(R u110 Z2330 110),(R Z6290 u64 64),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3096,Z7135,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3422,Z7413,(R u68 (R u65 Z65 65) 68)⟩,⟨Z888,(R Z4594 u112 112),Z888,Z888⟩,⟨(R u78 Z1546 78),(R (R Z5629 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2691,(R Z6566 u64 64),Z2691,Z2691⟩⟩,⟨⟨Z310,Z3645,Z7576,Z310⟩,⟨Z1079,(R Z4992 u106 106),Z1079,Z1079⟩,⟨(R u4 Z1838 4),(R Z5752 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2821 53),Z6787,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z541,Z3874,Z7810,Z541⟩,⟨(R Z1204 u32 32),(R (R Z5238 u32 32) u96 96),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2948 57),Z6982,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4418,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u91 Z1376 91),(R (R Z5516 u32 32) u96 96),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u47 Z2412 47),(R Z6348 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7186,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3488,Z7442,(R u4 Z154 4)⟩,⟨Z940,Z4628,Z940,Z940⟩,⟨Z1599,(R (R Z5645 u32 32) u96 96),Z1599,Z1599⟩,⟨(R u53 Z2725 53),(R Z6650 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3712,Z7646,(R u4 Z351 4)⟩,⟨Z1117,(R Z5022 u112 112),Z1117,Z1117⟩,⟨(R Z1948 u46 46),(R Z5798 u112 112),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2885 u64 64),Z6846,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4088,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1233 u96 96),(R Z5294 u112 112),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2224,Z6142,Z2224,Z2224⟩,⟨(R u57 Z3000 57),(R Z7036 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u47 Z720 47),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨(R (R Z1416 u27 27) u32 32),(R Z5568 u112 112),(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6409,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3244,Z7242,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3327,Z7305,(R u1 Z12 1)⟩,⟨(R Z756 u111 111),(R (R Z4465 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1471,(R (R (R (R Z5601 u32 32) u96 96) u103 103) u112 112),Z1471,Z1471⟩,⟨Z2608,(R Z6489 u64 64),Z2608,Z2608⟩⟩,⟨⟨(R u1 Z186 1),Z3550,Z7477,(R u1 Z186 1)⟩,⟨(R u68 Z999 68),Z4706,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1738,Z5695,Z1738,Z1738⟩,⟨(R u53 Z2755 53),(R Z6730 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3789,Z7716,(R u65 Z421 65)⟩,⟨Z1151,(R (R Z5115 u32 32) u96 96),Z1151,Z1151⟩,⟨Z2000,(R Z5950 u64 64),Z2000,Z2000⟩,⟨Z2911,Z6911,Z2911,Z2911⟩⟩,⟨⟨Z637,(R (R Z4202 u32 32) u96 96),Z637,Z637⟩,⟨Z1305,(R Z5376 u106 106),Z1305,Z1305⟩,⟨Z2278,Z6234,Z2278,Z2278⟩,⟨(R Z3075 u64 64),Z7089,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R Z7391 u64 64),(R u65 Z30 65)⟩,⟨Z833,(R Z4538 u103 103),Z833,Z833⟩,⟨Z1509,(R (R Z5617 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2668,Z6538,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z262 78),Z3602,Z7525,(R u78 Z262 78)⟩,⟨Z1044,(R (R (R Z4980 u32 32) u96 96) u103 103),Z1044,Z1044⟩,⟨(R Z1815 u100 100),(R Z5730 u103 103),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2787 117),Z6766,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z493,Z3835,(R Z7762 u64 64),Z493⟩,⟨Z1177,(R Z5158 u112 112),Z1177,Z1177⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z6010,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,⟨(R u121 Z2936 121),Z6940,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4291,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1336,Z5407,Z1336,Z1336⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6302,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3100,(R Z7151 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3428,Z7421,(R u4 (R u1 Z91 1) 4)⟩,⟨Z899,Z4602,Z899,Z899⟩,⟨Z1568,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1568,Z1568⟩,⟨Z2697,Z6578,Z2697,Z2697⟩⟩,⟨⟨(R Z329 u103 103),Z3671,Z7588,(R Z329 u103 103)⟩,⟨Z1093,(R (R Z5002 u103 103) u106 106),Z1093,Z1093⟩,⟨(R u53 Z1885 53),(R Z5774 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2836 117),Z6801,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3878,Z7821,(R u4 Z554 4)⟩,⟨(R Z1208 u32 32),(R (R Z5242 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R Z2157 u46 46),Z6094,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2952 57),Z6995,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z708,(R (R Z4424 u32 32) u96 96),Z708,Z708⟩,⟨(R u91 Z1381 91),(R (R Z5520 u32 32) u96 96),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u47 Z2416 47),Z6361,(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨(R Z3180 u64 64),Z7191,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3495,Z7448,(R u4 Z158 4)⟩,⟨(R u91 Z948 91),Z4646,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u1 Z1677 1),(R (R Z5649 u32 32) u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u117 Z2738 117),(R Z6669 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3727,Z7661,(R u68 Z365 68)⟩,⟨Z1121,Z5034,Z1121,Z1121⟩,⟨(R u110 Z1952 110),(R Z5821 u112 112),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2893,(R Z6862 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u68 Z590 68),Z4108,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u57 Z1244 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2236 u111 111),Z6162,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3011 57),Z7047,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4445 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u91 Z1422 91),Z5583,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6422,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R Z3260 u111 111),Z7252,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7333,(R u1 Z16 1)⟩,⟨(R (R Z779 u14 14) u32 32),(R Z4470 u103 103),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1475,(R (R (R Z5605 u32 32) u96 96) u103 103),Z1475,Z1475⟩,⟨Z2623,Z6493,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z212 65),Z3581,Z7495,(R u65 Z212 65)⟩,⟨(R u68 Z1008 68),(R Z4914 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1763 u106 106),Z5701,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2759 53),Z6740,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3800,Z7733,(R u65 Z428 65)⟩,⟨Z1158,(R (R Z5119 u32 32) u96 96),Z1158,Z1158⟩,⟨Z2033,Z5966,Z2033,Z2033⟩,⟨(R u57 Z2920 57),Z6920,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z641,Z4250,Z641,Z641⟩,⟨Z1314,Z5389,Z1314,Z1314⟩,⟨(R (R Z2293 u100 100) u112 112),Z6246,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3086,Z7112,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3388,Z7401,(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4556 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5621 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2672,Z6545,Z2672,Z2672⟩⟩,⟨⟨(R u78 Z274 78),Z3632,Z7533,(R u78 Z274 78)⟩,⟨(R u117 Z1059 117),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1825 4),(R (R Z5734 u103 103) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2807 53),Z6773,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3858,Z7785,(R Z518 u27 27)⟩,⟨Z1181,(R Z5177 u112 112),Z1181,Z1181⟩,⟨(R (R Z2082 u100 100) u112 112),Z6030,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨(R u121 Z2940 121),(R Z6958 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),Z4303,(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1340,Z5414,Z1340,Z1340⟩,⟨(R u47 Z2404 47),Z6314,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3104,(R Z7172 u64 64),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3445,Z7428,(R u68 (R u65 Z117 65) 68)⟩,⟨Z911,Z4610,Z911,Z911⟩,⟨(R u91 Z1591 91),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2710,Z6602,Z2710,Z2710⟩⟩,⟨⟨Z334,Z3684,Z7618,Z334⟩,⟨Z1104,(R Z5006 u103 103),Z1104,Z1104⟩,⟨(R u117 Z1914 117),(R Z5780 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R Z2857 u103 103),Z6824,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u4 Z561 4),Z3882,Z7835,(R u4 Z561 4)⟩,⟨Z1215,(R (R Z5246 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2189,Z6110,Z2189,Z2189⟩,⟨(R u57 Z2956 57),Z7003,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u47 Z712 47),(R (R (R Z4428 u32 32) u96 96) u103 103),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨(R u91 Z1388 91),(R (R Z5535 u103 103) u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 Z2420 47),Z6377,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7195,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3503,Z7454,(R u68 Z164 68)⟩,⟨Z966,(R Z4652 u112 112),Z966,Z966⟩,⟨(R u65 Z1698 65),(R (R Z5653 u103 103) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2742 117),Z6682,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3738,Z7667,(R u68 Z372 68)⟩,⟨Z1126,(R Z5041 u112 112),Z1126,Z1126⟩,⟨Z1962,Z5837,Z1962,Z1962⟩,⟨Z2899,(R Z6883 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z615,Z4122,Z615,Z615⟩,⟨(R u121 Z1268 121),(R (R Z5343 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2240 u111 111),Z6174,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3028 121),Z7062,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z734,(R (R Z4449 u32 32) u96 96),Z734,Z734⟩,⟨(R u91 Z1430 91),(R (R Z5589 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2560,(R Z6446 u64 64),Z2560,Z2560⟩,⟨Z3292,Z7272,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7356,(R u65 Z21 65)⟩,⟨(R Z783 u32 32),(R Z4488 u112 112),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1495,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1495,Z1495⟩,⟨Z2646,Z6509,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z219 65),Z3586,Z7507,(R u65 Z219 65)⟩,⟨(R u68 Z1015 68),Z4935,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1787,(R Z5717 u103 103),Z1787,Z1787⟩,⟨(R u53 Z2763 53),Z6749,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z440,Z3808,Z7746,Z440⟩,⟨Z1163,(R (R Z5124 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2044,Z5982,Z2044,Z2044⟩,⟨(R u57 Z2928 57),Z6930,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4264 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1322,(R Z5397 u112 112),Z1322,Z1322⟩,⟨Z2313,Z6262,Z2313,Z2313⟩,⟨Z3091,Z7126,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3415,Z7405,(R u4 (R u1 Z39 1) 4)⟩,⟨Z879,(R Z4586 u106 106),Z879,Z879⟩,⟨(R u78 Z1536 78),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2679,Z6561,Z2679,Z2679⟩⟩,⟨⟨Z302,Z3639,(R Z7556 u64 64),Z302⟩,⟨(R u117 Z1067 117),(R (R Z4988 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1833 4),(R Z5743 u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3862,(R Z7802 u64 64),(R u91 Z531 91)⟩,⟨Z1189,(R (R Z5222 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2121 121),Z6050,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2944 121),(R Z6970 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4386,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u91 Z1372 91),(R (R Z5512 u32 32) u96 96),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u47 Z2408 47),Z6326,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7179,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3471,Z7434,(R u4 Z145 4)⟩,⟨Z916,Z4620,Z916,Z916⟩,⟨Z1595,(R (R Z5641 u32 32) u96 96),Z1595,Z1595⟩,⟨(R Z2717 u100 100),(R Z6626 u64 64),(R Z2717 u100 100),(R Z2717 u100 100)⟩⟩,⟨⟨(R u4 Z341 4),Z3692,Z7641,(R u4 Z341 4)⟩,⟨Z1113,(R Z5011 u103 103),Z1113,Z1113⟩,⟨Z1937,(R Z5789 u112 112),Z1937,Z1937⟩,⟨(R Z2880 u64 64),Z6837,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4070 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1229 u96 96),(R (R Z5258 u103 103) u106 106),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u47 Z2207 47),Z6126,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u121 Z2977 121),(R Z7021 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z716,(R (R (R Z4432 u32 32) u96 96) u106 106),Z716,Z716⟩,⟨(R u91 Z1392 91),Z5551,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2463 47),(R Z6398 u64 64),(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨(R u110 Z3204 110),(R Z7201 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3530,(R Z7460 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z978 4),(R Z4659 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1712,(R Z5658 u103 103),Z1712,Z1712⟩,⟨(R u117 Z2747 117),(R Z6710 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3763,Z7676,(R u68 Z379 68)⟩,⟨Z1130,Z5076,Z1130,Z1130⟩,⟨Z1966,(R Z5843 u112 112),Z1966,Z1966⟩,⟨Z2903,Z6901,Z2903,Z2903⟩⟩,⟨⟨(R u78 Z627 78),(R Z4146 u103 103),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5347 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2245,Z6194,Z2245,Z2245⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7071,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z742,(R (R Z4454 u32 32) u96 96),Z742,Z742⟩,⟨Z1447,(R (R Z5593 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2583,Z6454,Z2583,Z2583⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7292 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3319,Z7299,(R u1 Z9 1)⟩,⟨(R Z753 u111 111),(R (R Z4461 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1461,(R (R (R (R Z5598 u32 32) u96 96) u103 103) u106 106),Z1461,Z1461⟩,⟨Z2602,Z6471,Z2602,Z2602⟩⟩,⟨⟨(R u1 Z180 1),Z3546,Z7468,(R u1 Z180 1)⟩,⟨(R u4 Z987 4),Z4674,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1734,Z5676,Z1734,Z1734⟩,⟨(R u117 Z2752 117),Z6719,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3782,Z7695,(R u1 Z398 1)⟩,⟨Z1137,Z5085,Z1137,Z1137⟩,⟨Z1984,Z5854,Z1984,Z1984⟩,⟨Z2908,Z6907,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z633 78),Z4174,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1299,(R Z5356 u112 112),Z1299,Z1299⟩,⟨Z2264,Z6226,Z2264,Z2264⟩,⟨Z3072,Z7080,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3376,(R Z7382 u64 64),(R u65 Z26 65)⟩,⟨Z811,(R Z4522 u103 103),Z811,Z811⟩,⟨Z1500,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨Z2665,(R Z6532 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R Z250 u14 14),Z3594,Z7520,(R Z250 u14 14)⟩,⟨(R u53 Z1032 53),Z4977,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1805,(R Z5723 u103 103),Z1805,Z1805⟩,⟨(R u117 Z2784 117),(R Z6763 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3829,Z7754,(R u78 Z472 78)⟩,⟨Z1174,(R (R Z5141 u103 103) u112 112),Z1174,Z1174⟩,⟨Z2055,Z5998,Z2055,Z2055⟩,⟨(R u121 Z2933 121),Z6936,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4278,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1331,Z5403,Z1331,Z1331⟩,⟨(R Z2347 u111 111),(R Z6292 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3097,(R Z7136 u64 64),Z3097,Z3097⟩⟩⟩,⟨⟨⟨Z88,Z3424,Z7414,Z88⟩,⟨Z890,(R Z4596 u112 112),Z890,Z890⟩,⟨(R Z1548 u96 96),(R (R Z5630 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2692,(R Z6568 u64 64),Z2692,Z2692⟩⟩,⟨⟨Z315,Z3647,(R Z7577 u64 64),Z315⟩,⟨Z1087,Z4997,Z1087,Z1087⟩,⟨Z1871,(R (R Z5761 u106 106) u112 112),Z1871,Z1871⟩,⟨(R u53 Z2822 53),(R Z6792 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,Z3875,(R Z7811 u64 64),Z546⟩,⟨Z1205,(R (R Z5239 u32 32) u96 96),Z1205,Z1205⟩,⟨(R Z2131 u106 106),Z6077,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2949 57),Z6986,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z705,(R (R Z4421 u32 32) u96 96),Z705,Z705⟩,⟨(R u91 Z1377 91),(R (R Z5517 u32 32) u96 96),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u47 Z2413 47),Z6350,(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7187 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3489,(R Z7443 u64 64),(R u4 Z155 4)⟩,⟨(R Z941 u27 27),Z4632,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1603 u96 96),(R (R Z5646 u32 32) u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2729 53),(R Z6652 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3713,Z7647,(R u4 Z352 4)⟩,⟨Z1118,Z5025,Z1118,Z1118⟩,⟨(R Z1949 u46 46),(R Z5800 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2890,(R Z6847 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u68 Z586 68),Z4092,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1234 u96 96),(R Z5296 u112 112),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2225,Z6145,Z2225,Z2225⟩,⟨(R u57 Z3001 57),Z7037,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨(R Z1418 u27 27),(R Z5570 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6410,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3246,Z7248,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3331,(R Z7306 u64 64),(R u1 Z13 1)⟩,⟨(R Z757 u111 111),(R (R Z4466 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1472,(R (R (R Z5602 u32 32) u96 96) u103 103),Z1472,Z1472⟩,⟨Z2609,(R Z6490 u64 64),Z2609,Z2609⟩⟩,⟨⟨(R u1 Z193 1),Z3563,(R Z7478 u64 64),(R u1 Z193 1)⟩,⟨(R u68 Z1002 68),Z4714,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1744,Z5696,Z1744,Z1744⟩,⟨(R u53 Z2756 53),Z6732,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3793,Z7718,(R u65 Z422 65)⟩,⟨Z1153,(R (R (R Z5116 u32 32) u96 96) u103 103),Z1153,Z1153⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨(R u57 Z2914 57),(R Z6916 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z638,(R (R Z4204 u32 32) u96 96),Z638,Z638⟩,⟨Z1308,Z5382,Z1308,Z1308⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6236,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3083,(R Z7094 u64 64),Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3384,(R Z7397 u64 64),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),(R Z4542 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1518,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1518,Z1518⟩,⟨Z2669,Z6541,Z2669,Z2669⟩⟩,⟨⟨(R u78 Z263 78),Z3603,Z7526,(R u78 Z263 78)⟩,⟨(R u117 Z1053 117),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5731 u103 103),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u117 Z2788 117),Z6768,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3837,(R Z7768 u64 64),(R Z514 u27 27)⟩,⟨Z1178,Z5164,Z1178,Z1178⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),Z6022,(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,⟨(R u121 Z2937 121),(R Z6945 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4292,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1337,Z5408,Z1337,Z1337⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6306,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨Z3101,(R Z7157 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3430,(R Z7422 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z901,Z4604,Z901,Z901⟩,⟨Z1569,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1569,Z1569⟩,⟨Z2703,Z6582,Z2703,Z2703⟩⟩,⟨⟨(R Z330 u103 103),Z3672,(R Z7596 u64 64),(R Z330 u103 103)⟩,⟨Z1098,(R Z5003 u103 103),Z1098,Z1098⟩,⟨(R u117 Z1903 117),(R Z5775 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2843 117),(R Z6805 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3879,(R Z7822 u64 64),(R u4 Z555 4)⟩,⟨Z1209,(R (R Z5243 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2159 u46 46),(R Z6098 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2953 57),Z6996,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u47 Z709 47),(R (R (R Z4425 u32 32) u96 96) u103 103),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R u91 Z1384 91),(R Z5521 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 Z2417 47),Z6362,(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7192,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3498,Z7451,(R u68 Z160 68)⟩,⟨(R u91 Z954 91),Z4648,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1689 65),(R (R Z5650 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2739 117),(R Z6670 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3729,Z7662,(R u68 Z366 68)⟩,⟨Z1123,Z5035,Z1123,Z1123⟩,⟨Z1954,(R Z5822 u112 112),Z1954,Z1954⟩,⟨Z2894,(R Z6868 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u68 Z592 68),Z4110,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u57 Z1245 57),(R (R Z5340 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2237 u111 111),(R Z6166 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),Z7048,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u47 Z725 47),(R (R Z4446 u32 32) u96 96),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u91 Z1423 91),Z5586,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6425,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R Z3261 u111 111),(R Z7256 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R Z7342 u64 64),(R u1 Z17 1)⟩,⟨(R Z780 u14 14),Z4478,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1476,(R (R (R Z5606 u32 32) u96 96) u103 103),Z1476,Z1476⟩,⟨Z2634,Z6494,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z213 65),Z3582,Z7501,(R u65 Z213 65)⟩,⟨(R u68 Z1010 68),(R (R Z4924 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R (R Z1764 u100 100) u106 106),Z5702,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R u53 Z2760 53),Z6742,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3801,Z7734,(R u65 Z430 65)⟩,⟨Z1160,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1160,Z1160⟩,⟨Z2036,Z5970,Z2036,Z2036⟩,⟨(R u57 Z2921 57),Z6923,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z644,(R (R Z4261 u32 32) u96 96),Z644,Z644⟩,⟨Z1316,(R Z5390 u112 112),Z1316,Z1316⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z6253,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3088,(R Z7117 u64 64),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3390,Z7402,(R u4 (R u1 Z36 1) 4)⟩,⟨Z859,(R (R Z4562 u106 106) u112 112),Z859,Z859⟩,⟨Z1531,(R (R Z5622 u32 32) u96 96),Z1531,Z1531⟩,⟨Z2673,Z6546,Z2673,Z2673⟩⟩,⟨⟨Z277,Z3633,(R Z7538 u64 64),Z277⟩,⟨(R u117 Z1062 117),(R (R Z4985 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1827 4),(R (R Z5736 u103 103) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2808 53),(R Z6778 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3859,(R Z7786 u64 64),(R u91 Z525 91)⟩,⟨Z1182,Z5183,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2941 121),Z6961,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4310,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u91 Z1368 91),(R (R Z5509 u32 32) u96 96),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u47 Z2405 47),Z6316,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3105,Z7173,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3446,Z7429,(R u68 (R u65 Z118 65) 68)⟩,⟨Z913,Z4614,Z913,Z913⟩,⟨(R u91 Z1592 91),(R (R Z5638 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2713 u100 100),Z6606,(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u4 Z335 4),Z3686,Z7621,(R u4 Z335 4)⟩,⟨Z1105,(R Z5007 u103 103),Z1105,Z1105⟩,⟨(R u117 Z1917 117),(R Z5782 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2859,(R Z6828 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u4 Z563 4),Z3884,(R Z7836 u64 64),(R u4 Z563 4)⟩,⟨Z1218,(R Z5247 u103 103),Z1218,Z1218⟩,⟨(R u47 Z2194 47),Z6114,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u121 Z2973 121),(R Z7008 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z713,(R (R (R Z4429 u32 32) u96 96) u106 106),Z713,Z713⟩,⟨(R u91 Z1389 91),(R Z5538 u103 103),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 Z2421 47),Z6378,(R u47 Z2421 47),(R u47 Z2421 47)⟩,⟨(R u110 Z3196 110),Z7196,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3505,Z7455,(R u68 Z165 68)⟩,⟨Z970,(R Z4655 u112 112),Z970,Z970⟩,⟨(R u65 Z1700 65),(R Z5654 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2743 117),(R Z6685 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3741,Z7671,(R u68 Z373 68)⟩,⟨Z1127,Z5042,Z1127,Z1127⟩,⟨Z1963,(R Z5838 u112 112),Z1963,Z1963⟩,⟨Z2900,Z6885,Z2900,Z2900⟩⟩,⟨⟨(R Z620 u14 14),Z4127,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u121 Z1270 121),(R (R Z5344 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2241 u111 111),Z6182,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7067 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z736,(R (R Z4450 u32 32) u96 96),Z736,Z736⟩,⟨Z1435,(R (R Z5590 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2576,(R Z6448 u64 64),Z2576,Z2576⟩,⟨Z3295,Z7273,Z3295,Z3295⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7357,(R u65 Z22 65)⟩,⟨(R (R Z784 u14 14) u32 32),Z4490,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1496,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1496,Z1496⟩,⟨Z2649,Z6510,Z2649,Z2649⟩⟩,⟨⟨Z225,Z3587,Z7510,Z225⟩,⟨(R u68 Z1016 68),(R (R Z4939 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1788,(R (R Z5718 u103 103) u112 112),Z1788,Z1788⟩,⟨(R u117 Z2780 117),Z6752,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3823,(R Z7747 u64 64),(R Z461 u14 14)⟩,⟨Z1164,(R (R Z5125 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2047,Z5986,Z2047,Z2047⟩,⟨(R u57 Z2929 57),(R Z6931 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4268,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1325,(R Z5398 u112 112),Z1325,Z1325⟩,⟨(R Z2320 u46 46),Z6270,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3092,(R Z7127 u64 64),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3417,Z7406,(R u68 (R u65 Z62 65) 68)⟩,⟨Z882,(R Z4588 u106 106),Z882,Z882⟩,⟨(R u78 Z1543 78),(R (R Z5626 u32 32) u96 96),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2681,Z6562,Z2681,Z2681⟩⟩,⟨⟨Z303,Z3641,Z7567,Z303⟩,⟨(R u117 Z1069 117),(R (R Z4989 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1834 4),(R Z5745 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2818 53),Z6782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z532,Z3866,Z7803,Z532⟩,⟨Z1195,(R (R Z5235 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2945 121),Z6972,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),Z4388,(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u91 Z1373 91),(R (R Z5513 u32 32) u96 96),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u47 Z2409 47),Z6330,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7180,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3472,Z7435,(R u4 Z149 4)⟩,⟨Z917,(R Z4622 u112 112),Z917,Z917⟩,⟨(R u91 Z1596 91),(R (R Z5642 u32 32) u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2718 u100 100),(R Z6628 u64 64),(R Z2718 u100 100),(R Z2718 u100 100)⟩⟩,⟨⟨(R u4 Z345 4),Z3696,(R Z7642 u64 64),(R u4 Z345 4)⟩,⟨Z1114,(R (R Z5014 u106 106) u112 112),Z1114,Z1114⟩,⟨Z1943,Z5790,Z1943,Z1943⟩,⟨(R Z2881 u64 64),Z6839,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4071 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1230 u96 96),(R (R Z5261 u103 103) u112 112),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2217,Z6129,Z2217,Z2217⟩,⟨(R u121 Z2979 121),Z7025,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z717,(R (R Z4436 u32 32) u96 96),Z717,Z717⟩,⟨(R u91 Z1393 91),(R Z5552 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2472,(R Z6400 u64 64),Z2472,Z2472⟩,⟨Z3206,Z7220,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3531,Z7461,(R u68 Z171 68)⟩,⟨(R u4 Z980 4),(R Z4660 u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1723,(R Z5660 u103 103),Z1723,Z1723⟩,⟨(R u117 Z2748 117),(R Z6712 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z384,Z3775,(R Z7677 u64 64),Z384⟩,⟨Z1131,(R Z5078 u106 106),Z1131,Z1131⟩,⟨(R u110 Z1967 110),(R Z5845 u112 112),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2904,Z6902,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z628 78),Z4154,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5348 u32 32) u96 96),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2248,Z6202,Z2248,Z2248⟩,⟨(R u121 Z3039 121),Z7072,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z743,(R (R Z4456 u32 32) u96 96),Z743,Z743⟩,⟨Z1449,(R (R Z5594 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2585,Z6462,Z2585,Z2585⟩,⟨(R (R Z3314 u96 96) u112 112),Z7293,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,Z7301,(R u1 Z10 1)⟩,⟨(R Z754 u111 111),(R (R Z4462 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1469,(R (R (R Z5599 u32 32) u96 96) u103 103),Z1469,Z1469⟩,⟨Z2606,Z6474,Z2606,Z2606⟩⟩,⟨⟨(R u1 Z181 1),Z3547,Z7472,(R u1 Z181 1)⟩,⟨(R u4 Z989 4),Z4683,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,Z5693,Z1735,Z1735⟩,⟨Z2753,Z6721,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z415 65),Z3784,(R Z7696 u64 64),(R u65 Z415 65)⟩,⟨Z1143,Z5087,Z1143,Z1143⟩,⟨(R u47 Z1986 47),Z5857,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2909,Z6908,Z2909,Z2909⟩⟩,⟨⟨(R u78 Z634 78),Z4182,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1300,(R (R Z5366 u103 103) u112 112),Z1300,Z1300⟩,⟨Z2267,(R Z6230 u64 64),Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R Z7081 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3378,Z7386,(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4524 u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1505,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1505,Z1505⟩,⟨Z2666,Z6533,Z2666,Z2666⟩⟩,⟨⟨Z251,Z3596,(R Z7521 u64 64),Z251⟩,⟨(R u53 Z1036 53),Z4978,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5724 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u117 Z2785 117),Z6764,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z478 78),Z3830,Z7757,(R u78 Z478 78)⟩,⟨Z1175,(R Z5148 u106 106),Z1175,Z1175⟩,⟨Z2056,Z6002,Z2056,Z2056⟩,⟨(R u121 Z2934 121),Z6937,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4287 u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨Z1334,Z5404,Z1334,Z1334⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6294,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3098,Z7139,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3425,Z7416,(R u4 (R u1 Z89 1) 4)⟩,⟨Z895,Z4598,Z895,Z895⟩,⟨Z1553,(R (R Z5631 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2693,Z6570,Z2693,Z2693⟩⟩,⟨⟨Z321,Z3649,Z7586,Z321⟩,⟨Z1088,Z4998,Z1088,Z1088⟩,⟨(R u53 Z1874 53),(R (R Z5768 u106 106) u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2833 117),Z6795,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3876,(R Z7817 u64 64),(R u4 Z548 4)⟩,⟨(R Z1206 u32 32),(R (R (R Z5240 u32 32) u96 96) u112 112),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2145,Z6078,Z2145,Z2145⟩,⟨(R u57 Z2950 57),(R Z6991 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z706,(R (R Z4422 u32 32) u96 96),Z706,Z706⟩,⟨(R u91 Z1378 91),(R (R Z5518 u32 32) u96 96),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u47 Z2414 47),Z6354,(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3158,Z7188,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3491,Z7444,(R u4 Z156 4)⟩,⟨(R Z942 u27 27),Z4636,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1659,(R (R Z5647 u32 32) u96 96),Z1659,Z1659⟩,⟨(R u53 Z2736 53),Z6654,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3725,(R Z7651 u64 64),(R u4 Z353 4)⟩,⟨Z1119,Z5028,Z1119,Z1119⟩,⟨(R Z1950 u46 46),(R Z5801 u112 112),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2891,Z6850,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z587 68),(R Z4095 u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1235,(R Z5297 u112 112),Z1235,Z1235⟩,⟨Z2230,Z6146,Z2230,Z2230⟩,⟨(R u57 Z3002 57),Z7038,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z722,(R (R (R Z4443 u32 32) u96 96) u112 112),Z722,Z722⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5571 u112 112),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6412,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3258 u111 111),Z7250,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3337,(R Z7331 u64 64),(R u1 Z14 1)⟩,⟨Z758,(R (R Z4467 u32 32) u96 96),Z758,Z758⟩,⟨Z1473,(R (R (R Z5603 u32 32) u96 96) u103 103),Z1473,Z1473⟩,⟨Z2610,(R Z6491 u64 64),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z202 65),Z3566,(R Z7482 u64 64),(R u65 Z202 65)⟩,⟨(R u68 Z1004 68),Z4730,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5698,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u53 Z2757 53),Z6733,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3794,Z7721,(R u65 Z424 65)⟩,⟨Z1155,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1155,Z1155⟩,⟨Z2031,Z5958,Z2031,Z2031⟩,⟨(R u57 Z2916 57),Z6917,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z639,Z4220,Z639,Z639⟩,⟨Z1310,(R Z5383 u112 112),Z1310,Z1310⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6238,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3084,Z7107,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,Z7399,(R u65 Z32 65)⟩,⟨(R u65 Z843 65),(R Z4550 u103 103),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5619 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2670,Z6542,Z2670,Z2670⟩⟩,⟨⟨Z264,Z3613,Z7529,Z264⟩,⟨(R u117 Z1056 117),(R (R Z4982 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1817 u103 103),(R (R Z5732 u103 103) u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2789 117),Z6771,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z515,Z3839,Z7776,Z515⟩,⟨Z1179,(R Z5165 u112 112),Z1179,Z1179⟩,⟨(R (R Z2079 u100 100) u103 103),(R Z6026 u64 64),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u121 Z2938 121),Z6953,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4295,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1338,Z5409,Z1338,Z1338⟩,⟨(R u47 Z2402 47),Z6309,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3102,Z7161,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3441,Z7423,(R u68 (R u65 Z115 65) 68)⟩,⟨Z903,Z4606,Z903,Z903⟩,⟨Z1573,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1573,Z1573⟩,⟨Z2705,Z6594,Z2705,Z2705⟩⟩,⟨⟨(R Z332 u103 103),Z3675,Z7616,(R Z332 u103 103)⟩,⟨Z1101,(R Z5004 u103 103),Z1101,Z1101⟩,⟨(R u117 Z1905 117),(R Z5776 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2845 117),Z6812,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3880,Z7825,(R u4 Z557 4)⟩,⟨Z1211,(R (R Z5244 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2161 u46 46),(R Z6100 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2954 57),Z6999,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z710,(R (R (R Z4426 u32 32) u96 96) u103 103),Z710,Z710⟩,⟨(R u91 Z1386 91),(R Z5525 u112 112),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u47 Z2418 47),Z6370,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7193,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3500,(R Z7452 u64 64),(R u68 Z161 68)⟩,⟨(R u91 Z958 91),(R Z4649 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u65 Z1692 65),(R (R Z5651 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2740 117),(R Z6671 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3732,Z7665,(R u68 Z367 68)⟩,⟨Z1124,(R Z5038 u112 112),Z1124,Z1124⟩,⟨(R u110 Z1955 110),Z5825,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2895,Z6872,Z2895,Z2895⟩⟩,⟨⟨Z599,Z4118,Z599,Z599⟩,⟨(R u57 Z1254 57),(R (R (R Z5341 u32 32) u96 96) u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2238 u111 111),(R Z6168 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3026 121),(R Z7052 u64 64),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z732,(R (R Z4447 u32 32) u96 96),Z732,Z732⟩,⟨(R u91 Z1424 91),(R (R (R Z5587 u32 32) u96 96) u103 103),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6426,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3263 u111 111),(R Z7264 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7347,(R u1 Z18 1)⟩,⟨(R (R Z781 u14 14) u32 32),Z4480,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1481,(R (R (R Z5607 u32 32) u96 96) u103 103),Z1481,Z1481⟩,⟨Z2635,Z6502,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z214 65),Z3583,Z7502,(R u65 Z214 65)⟩,⟨(R u68 Z1012 68),(R Z4927 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1765,Z5704,Z1765,Z1765⟩,⟨(R u53 Z2761 53),(R Z6747 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3803,Z7739,(R u65 Z431 65)⟩,⟨Z1161,(R (R Z5121 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2038,Z5974,Z2038,Z2038⟩,⟨(R u57 Z2922 57),Z6924,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z645,(R (R Z4262 u32 32) u96 96),Z645,Z645⟩,⟨Z1317,Z5391,Z1317,Z1317⟩,⟨Z2295,Z6254,Z2295,Z2295⟩,⟨Z3089,Z7122,Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3412,Z7403,(R u4 (R u1 Z37 1) 4)⟩,⟨Z864,(R (R Z4564 u106 106) u112 112),Z864,Z864⟩,⟨(R u78 Z1532 78),(R (R Z5623 u32 32) u96 96),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2677,Z6549,Z2677,Z2677⟩⟩,⟨⟨Z281,Z3635,(R Z7551 u64 64),Z281⟩,⟨(R u117 Z1064 117),(R (R Z4986 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1828 4),(R (R Z5737 u103 103) u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2809 53),Z6779,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z526,Z3860,(R Z7790 u64 64),Z526⟩,⟨Z1183,Z5184,Z1183,Z1183⟩,⟨(R u57 Z2089 57),Z6038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2942 121),Z6964,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4370 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨(R u91 Z1369 91),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u47 Z2406 47),Z6318,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7176,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3469,Z7432,(R u4 Z143 4)⟩,⟨Z914,Z4616,Z914,Z914⟩,⟨Z1593,(R (R Z5639 u32 32) u96 96),Z1593,Z1593⟩,⟨(R Z2715 u100 100),Z6610,(R Z2715 u100 100),(R Z2715 u100 100)⟩⟩,⟨⟨(R u4 Z339 4),Z3690,(R Z7622 u64 64),(R u4 Z339 4)⟩,⟨Z1107,(R Z5008 u103 103),Z1107,Z1107⟩,⟨(R Z1919 u103 103),(R Z5783 u106 106),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2875,Z6831,Z2875,Z2875⟩⟩,⟨⟨(R u4 Z564 4),Z3885,(R Z7842 u64 64),(R u4 Z564 4)⟩,⟨Z1221,(R Z5248 u106 106),Z1221,Z1221⟩,⟨(R u47 Z2196 47),Z6118,(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u121 Z2974 121),(R Z7015 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u47 Z714 47),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨(R u91 Z1390 91),(R (R Z5544 u106 106) u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u47 Z2459 47),Z6382,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3197,Z7197,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3506,Z7456,(R u68 Z166 68)⟩,⟨(R u4 Z973 4),(R Z4656 u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1703 65),(R Z5655 u103 103),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2744 117),(R Z6686 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3756,(R Z7672 u64 64),(R u68 Z377 68)⟩,⟨Z1128,Z5053,Z1128,Z1128⟩,⟨(R u110 Z1964 110),(R Z5839 u112 112),(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2901,Z6895,Z2901,Z2901⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z4138 u32 32) u96 96),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u121 Z1271 121),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2242,Z6186,Z2242,Z2242⟩,⟨(R u121 Z3036 121),Z7068,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z737,(R (R Z4452 u32 32) u96 96),Z737,Z737⟩,⟨Z1436,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1436,Z1436⟩,⟨Z2581,Z6450,Z2581,Z2581⟩,⟨Z3301,Z7281,Z3301,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R Z7361 u64 64),(R u65 Z23 65)⟩,⟨(R u78 Z785 78),Z4510,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1497,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1497,Z1497⟩,⟨Z2660,Z6514,Z2660,Z2660⟩⟩,⟨⟨Z228,Z3589,(R Z7511 u64 64),Z228⟩,⟨Z1018,Z4946,Z1018,Z1018⟩,⟨Z1789,(R Z5719 u103 103),Z1789,Z1789⟩,⟨(R u117 Z2781 117),Z6758,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3826,Z7748,(R Z462 u14 14)⟩,⟨Z1165,(R (R Z5126 u32 32) u96 96),Z1165,Z1165⟩,⟨Z2050,Z5989,Z2050,Z2050⟩,⟨(R u121 Z2930 121),Z6933,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4272 u103 103),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1328,(R Z5399 u112 112),Z1328,Z1328⟩,⟨(R u110 Z2326 110),Z6274,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3094,Z7131,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3418,(R Z7410 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z885,Z4590,Z885,Z885⟩,⟨Z1544,(R (R Z5627 u32 32) u96 96),Z1544,Z1544⟩,⟨Z2689,Z6564,Z2689,Z2689⟩⟩,⟨⟨Z304,Z3642,Z7568,Z304⟩,⟨Z1070,(R (R Z4990 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u4 Z1836 4),(R Z5746 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2819 53),Z6783,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3868,Z7806,(R u91 Z535 91)⟩,⟨Z1198,(R (R (R Z5236 u32 32) u96 96) u103 103),Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z6061,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2946,Z6976,Z2946,Z2946⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4396 u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R u91 Z1374 91),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u47 Z2410 47),Z6342,(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7182,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3475,Z7438,(R u4 Z152 4)⟩,⟨Z930,(R Z4624 u112 112),Z930,Z930⟩,⟨(R u91 Z1597 91),(R (R Z5643 u32 32) u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u53 Z2721 53),Z6634,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3707,Z7643,(R u4 Z346 4)⟩,⟨Z1115,(R Z5017 u106 106),Z1115,Z1115⟩,⟨(R Z1945 u46 46),Z5795,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2882,Z6842,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4072 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1231,(R Z5263 u103 103),Z1231,Z1231⟩,⟨Z2219,Z6130,Z2219,Z2219⟩,⟨(R u121 Z2981 121),(R Z7026 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u47 Z718 47),(R (R Z4437 u32 32) u96 96),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1394,(R Z5559 u112 112),Z1394,Z1394⟩,⟨(R (R Z2480 u46 46) u64 64),Z6402,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3211,Z7228,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3534,Z7462,(R (R u68 Z174 68) u100 100)⟩,⟨(R u4 Z982 4),(R Z4668 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1724,(R Z5661 u103 103),Z1724,Z1724⟩,⟨(R u117 Z2749 117),Z6715,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z387,Z3776,(R Z7681 u64 64),Z387⟩,⟨Z1132,Z5080,Z1132,Z1132⟩,⟨(R u110 Z1968 110),(R Z5846 u112 112),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2905,Z6904,Z2905,Z2905⟩⟩,⟨⟨(R u78 Z629 78),Z4158,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u121 Z1279 121),(R (R Z5350 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,Z6206,Z2253,Z2253⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7073,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z745,(R (R Z4457 u32 32) u96 96),Z745,Z745⟩,⟨Z1450,(R (R Z5595 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2599,Z6466,Z2599,Z2599⟩,⟨(R (R Z3315 u96 96) u112 112),Z7295,(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37755 ok37755)
