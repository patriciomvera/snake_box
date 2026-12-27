import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s40309 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1007707) (lf 6125039689778361270292) (lf 90117)) (node (lf 88255274414894044227608580) (lf 927843786880041018) (lf 8560145037491505184828) (lf 88255274414894044227608580)) (node (lf 68723570745373) (lf 981884782378696758) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218715) (lf 1022408385213284378) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 7379454317793767374980) (lf 3162391) (lf 7305757412386998288406) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 927837185984806940) (lf 11745452171) (lf 11745452171)) (node (lf 127008023109831) (lf 123159664394326) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132901) (lf 1022435874480783408) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 10403111059) (lf 3260741) (lf 8117360113933724549152) (lf 10403111059)) (node (lf 97318524526761) (lf 138546787581980) (lf 97318524526761) (lf 97318524526761)) (node (lf 43435743043599) (lf 9298167932724164952142) (lf 43435743043599) (lf 43435743043599)) (node (lf 1958059) (lf 8117206980551277395980) (lf 1958059) (lf 1958059))) (node (node (lf 18143888236557) (lf 3506547) (lf 855775194974240806) (lf 18143888236557)) (node (lf 101717107957911) (lf 8855401021365870575662) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 1022418279878557708) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 8117450174931155845132) (lf 974965) (lf 974965)))) (node (node (node (lf 1204359) (lf 2089087) (lf 8560036929110215540756) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 983047) (lf 891817185193279550) (lf 88858040197222780681601030)) (node (lf 105015911309487) (lf 123157785346106) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451407) (lf 1044959918455324698) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 42333143965709) (lf 3326241) (lf 8560280124589605617686) (lf 42333143965709)) (node (lf 95119232770189) (lf 14362001436) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047159881) (lf 138553498501216) (lf 7047159881) (lf 7047159881)) (node (lf 128108608413863) (lf 101161714303032) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 12147925139) (lf 3490127) (lf 8117423164328507850784) (lf 12147925139)) (node (lf 3557187603) (lf 125355869110316) (lf 3557187603) (lf 3557187603)) (node (lf 44535523155985) (lf 9371972927815693402198) (lf 44535523155985) (lf 44535523155985)) (node (lf 8389500973) (lf 7969669056758351577100) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129237020685) (lf 3473791) (lf 846773492338098224) (lf 51129237020685)) (node (lf 1515577) (lf 117659824472116) (lf 1515577) (lf 1515577)) (node (lf 1108004270019068054) (lf 1022405085873045518) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023651) (lf 8559964868217642598414) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1351813) (lf 8389599345) (lf 846758100114833428) (lf 1351813)) (node (lf 3288670247) (lf 1080977169192976462) (lf 8560262135479863541828) (lf 3288670247)) (node (lf 14161600707) (lf 963872582892437562) (lf 14161600707) (lf 14161600707)) (node (lf 6510338081) (lf 137999447474208) (lf 6510338081) (lf 6510338081))) (node (node (lf 9961593105863934074886) (lf 3408175) (lf 6936804518712649908250) (lf 9961593105863934074886)) (node (lf 8707709974640019669132) (lf 1135019264605519900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698537163) (lf 139654889193596) (lf 14698537163) (lf 14698537163)) (node (lf 66527500738601) (lf 124807321206846) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1677910037) (lf 3391835) (lf 6789149506826970382372) (lf 1677910037)) (node (lf 33538930286613) (lf 9371756733043346669614) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 1135026961187274842) (lf 6107586579) (lf 6107586579)) (node (lf 7584210991) (lf 7010483400919983849484) (lf 7584210991) (lf 7584210991))) (node (node (lf 12819030159) (lf 126452897726492) (lf 96763332132912) (lf 12819030159)) (node (lf 101716906541208) (lf 8486529193584326639668) (lf 101716906541208) (lf 101716906541208)) (node (lf 123709622509721) (lf 1022407285298987028) (lf 123709622509721) (lf 123709622509721)) (node (lf 7852564533) (lf 8117360104038119899150) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 598057) (lf 3326217) (lf 6936723451720333836310) (lf 598057)) (node (lf 12416589993) (lf 1035953267681312868) (lf 12416589993) (lf 12416589993)) (node (lf 8412634141899923931268) (lf 123158993305676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101296800) (lf 1022420480646676518) (lf 15101296800) (lf 15101296800))) (node (node (lf 5436219409) (lf 3227961) (lf 891797393983979546) (lf 5436219409)) (node (lf 105015105904783) (lf 119854821228572) (lf 105015105904783) (lf 105015105904783)) (node (lf 112713566560397) (lf 9372026965513663807564) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 15234482256) (lf 893003) (lf 893003))) (node (node (lf 14563877013) (lf 3424615) (lf 1044925280483409956) (lf 14563877013)) (node (lf 6936804533563976614036) (lf 126455514972206) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443482329) (lf 9298240003512342544486) (lf 16443482329) (lf 16443482329)) (node (lf 16040714415) (lf 8117360102938608271372) (lf 16040714415) (lf 16040714415))) (node (node (lf 2617548835) (lf 1080959577141149742) (lf 7969876246530466807864) (lf 2617548835)) (node (lf 102816351084699) (lf 131953610063926) (lf 102816351084699) (lf 102816351084699)) (node (lf 1126020317460381850) (lf 1022407285433204758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 7986798647) (lf 8560280120191559106574) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 155655) (lf 2056411) (lf 7010483405318030360596) (lf 155655)) (node (lf 125906229436579) (lf 14630469639) (lf 891816085681651772) (lf 125906229436579)) (node (lf 139100905971885) (lf 1026920778652483638) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980386013) (lf 1022420479841370138) (lf 16980386013) (lf 16980386013))) (node (node (lf 1812062219) (lf 3293463) (lf 846759199626461206) (lf 1812062219)) (node (lf 1417261) (lf 1035926877187244060) (lf 1417261) (lf 1417261)) (node (lf 8486466157489772093574) (lf 138552827412566) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9003074085041039229092) (lf 1044959919931719728) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14161240211) (lf 3227975) (lf 828750297735561248) (lf 14161240211)) (node (lf 132503030849681) (lf 9371729710346070769708) (lf 132503030849681) (lf 132503030849681)) (node (lf 100949364644899552838074382) (lf 9372026966613175435342) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056363) (lf 6051198665889813790732) (lf 2056363) (lf 2056363))) (node (node (lf 33537051025429) (lf 3187075) (lf 91265773994022) (lf 33537051025429)) (node (lf 101717107859607) (lf 9298140893534214635566) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151174) (lf 1022424876948422668) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974947) (lf 76972122832908) (lf 974947) (lf 974947)))) (node (node (node (lf 1335435) (lf 115457101795695841518534718) (lf 8560081965106489327636) (lf 1335435)) (node (lf 127005875314855) (lf 16912449543) (lf 990896377800818750) (lf 127005875314855)) (node (lf 140200551866543) (lf 12483231802) (lf 140200551866543) (lf 140200551866543)) (node (lf 12913288357932669026382) (lf 1022418281220735008) (lf 12913288357932669026382) (lf 12913288357932669026382))) (node (node (lf 81000834017446539126980612) (lf 3260709) (lf 6936696432321592819738) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 15435874332) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 15301804132) (lf 14564270277) (lf 14564270277)) (node (lf 8781695141208057757862) (lf 1022425979681292348) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 10256632912558071889926) (lf 3260753) (lf 8117450185926272122912) (lf 10256632912558071889926)) (node (lf 12550840499) (lf 138550008840236) (lf 12550840499) (lf 12550840499)) (node (lf 62127843418185) (lf 1080981566367072342) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 6493947545257412608012) (lf 16175177933) (lf 16175177933))) (node (node (lf 85837127663781805736280076) (lf 125353386082309) (lf 8560136023695180660784) (lf 85837127663781805736280076)) (node (lf 66524279119913) (lf 126455917625396) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777753) (lf 1022418280012775438) (lf 1777753) (lf 1777753)) (node (lf 2056403) (lf 6125039686479826386958) (lf 2056403) (lf 2056403)))) (node (node (node (lf 188423) (lf 3162371) (lf 8560145015501272629268) (lf 188423)) (node (lf 3825541157) (lf 1144027564110495822) (lf 1044943972181082182) (lf 3825541157)) (node (lf 55530505150531) (lf 9298140900131284402234) (lf 55530505150531) (lf 55530505150531)) (node (lf 6510321745) (lf 1022418281489170468) (lf 6510321745) (lf 6510321745))) (node (node (lf 13892968591) (lf 3211569) (lf 8117396139432208695322) (lf 13892968591)) (node (lf 26941189316623) (lf 1008919572671741980) (lf 26941189316623) (lf 26941189316623)) (node (lf 8043708269824413548682) (lf 927853681478058060) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132506789404873) (lf 1022435875822960708) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214797333) (lf 3539291) (lf 8560081973902582349860) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 819750797746552878) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 8855464099248444571744) (lf 1728659) (lf 1728659)) (node (lf 8523735119) (lf 8560009903114404757516) (lf 8523735119) (lf 8523735119))) (node (node (lf 104464343285902) (lf 11543814188) (lf 8560280138883256778800) (lf 104464343285902)) (node (lf 94905178124558541550665754) (lf 7896044233139708969014) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 1022420479438716948) (lf 1794139) (lf 1794139)) (node (lf 2007269) (lf 7969822180245194080270) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1384583) (lf 3326221) (lf 6789194535126662774806) (lf 1384583)) (node (lf 3154485291) (lf 1080990363466727526) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 13691191372) (lf 56630687948871) (lf 56630687948871)) (node (lf 827491) (lf 137999850012710) (lf 827491) (lf 827491))) (node (node (lf 10805715085) (lf 3391803) (lf 84668704227354) (lf 10805715085)) (node (lf 8781505959783715651750) (lf 1035951066443415580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629901) (lf 8412679181188222074958) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 1022438076188426328) (lf 811083) (lf 811083))) (node (node (lf 7969822190145161576596) (lf 3359083) (lf 792724799251415078) (lf 7969822190145161576596)) (node (lf 9002857884217955877012) (lf 139649654702126) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16443449493) (lf 1135039055815180400) (lf 16443449493) (lf 16443449493)) (node (lf 62129722695761) (lf 7010591487311040937996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11476983971) (lf 12080685108) (lf 990893079265935416) (lf 11476983971)) (node (lf 9224218816401005428890) (lf 918834387595395126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555816989) (lf 1022424877619511318) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114783927) (lf 8117243013746342936596) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 548875) (lf 114852565098911132447113276) (lf 720657310548230164) (lf 548875)) (node (lf 6641602578041397330052) (lf 15033491552) (lf 990895278289190972) (lf 6641602578041397330052)) (node (lf 138551150149804) (lf 9372026953419035902006) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690034775) (lf 1022425977399590938) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 13624254603) (lf 3391773) (lf 855766398881218582) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1008906378532012060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436416071) (lf 131956025983066) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 1022425979412856888) (lf 1892455) (lf 1892455))) (node (node (lf 29139004497941) (lf 3391821) (lf 8560118000500578123808) (lf 29139004497941)) (node (lf 1080961229026328744) (lf 9371765739143089799212) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 113813011087502) (lf 8412697199984778100822) (lf 113813011087502) (lf 113813011087502)) (node (lf 7584194661) (lf 6936642381429482881036) (lf 7584194661) (lf 7584194661))) (node (node (lf 51131384569883) (lf 3416479) (lf 6936804530807277813808) (lf 51131384569883)) (node (lf 135802505322663) (lf 9298194936729743179822) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748119) (lf 1022438071088152588) (lf 119311441748119) (lf 119311441748119)) (node (lf 679987) (lf 8560280119092047478796) (lf 679987) (lf 679987)))) (node (node (node (lf 1597603) (lf 140204511707326) (lf 7969822183543728963604) (lf 1597603)) (node (lf 127005875364007) (lf 17046683655) (lf 972881979425620030) (lf 127005875364007)) (node (lf 17114325175) (lf 7896134307331279798330) (lf 17114325175) (lf 17114325175)) (node (lf 53332690051153) (lf 1022424878290599968) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 918813498284261508) (lf 3260711) (lf 720660609083113498) (lf 918813498284261508)) (node (lf 103915460010125) (lf 17046683676) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 15436021862) (lf 5302231115) (lf 5302231115)) (node (lf 66527500755045) (lf 1130524465366270012) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10256777044238822162438) (lf 3490135) (lf 972865486348484640) (lf 10256777044238822162438)) (node (lf 12282388643) (lf 8265105209906579554348) (lf 12282388643) (lf 12282388643)) (node (lf 101553310987325458780586000) (lf 1144031961552978006) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906676909) (lf 693631313797922828) (lf 15906676909) (lf 15906676909))) (node (node (lf 10805797007) (lf 95666571690012) (lf 882802289357127728) (lf 10805797007)) (node (lf 11511308765289750265880) (lf 139650057355316) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12691900407449987498008) (lf 124804099866638) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 1728691) (lf 8560009904213916385294) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1237127) (lf 3482023) (lf 1044916484390387732) (lf 1237127)) (node (lf 7046897705) (lf 1026938371845161046) (lf 118753564754000) (lf 7046897705)) (node (lf 11953940559313576148996) (lf 9298239979323086733370) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332287299617) (lf 124805576261668) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 2214731791) (lf 3375413) (lf 8117414153830718210074) (lf 2214731791)) (node (lf 34637770711055) (lf 113257751363612) (lf 34637770711055) (lf 34637770711055)) (node (lf 51132727140421) (lf 981896877006602316) (lf 51132727140421) (lf 51132727140421)) (node (lf 1080992019110461640) (lf 124807857963078) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 5972959257) (lf 3342687) (lf 7010609514903689986084) (lf 5972959257)) (node (lf 103915996995749) (lf 837765196256067630) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 9372026976508780085344) (lf 14698569923) (lf 14698569923)) (node (lf 17114734831) (lf 738667311011233804) (lf 17114734831) (lf 17114734831))) (node (node (lf 10625756950164750401552) (lf 94566926450732) (lf 846777890384609336) (lf 10625756950164750401552)) (node (lf 105016045559987) (lf 837769594302578742) (lf 105016045559987) (lf 105016045559987)) (node (lf 104576584825608357357895706) (lf 124804502519828) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8523817079) (lf 8560136005003482988558) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1384581) (lf 3260687) (lf 8560081966206000955414) (lf 1384581)) (node (lf 3959808043) (lf 138546787581957) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821735768226848774) (lf 119860592590926) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 1044959919260631078) (lf 1892579) (lf 1892579))) (node (node (lf 1204243) (lf 3522875) (lf 8560280126788628873242) (lf 1204243)) (node (lf 8781505959233624260750) (lf 1144037459110920220) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062970472097464460) (lf 9298122896727891165262) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1958125) (lf 124809334472796) (lf 1958125) (lf 1958125))) (node (node (lf 12550627475) (lf 3506539) (lf 6936804525309719674918) (lf 12550627475)) (node (lf 34638441930775) (lf 9371864819434403758126) (lf 34638441930775) (lf 34638441930775)) (node (lf 1098999269854691524) (lf 1022395190134030348) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 62129454063665) (lf 7010609501709550452748) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 55528894275619) (lf 12214902838) (lf 972878680890736696) (lf 55528894275619)) (node (lf 33539064504349) (lf 927841586850152502) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057741) (lf 1022435872735952918) (lf 68725987057741) (lf 68725987057741)) (node (lf 1144050110474928310) (lf 6789095454835348815892) (lf 1144050110474928310) (lf 1144050110474928310))))) (node (node (node (node (lf 1138821) (lf 1139548161054703804) (lf 738671708118220820) (lf 1138821)) (node (lf 8412526040113757855876) (lf 16107217008) (lf 8560262131081817030716) (lf 8412526040113757855876)) (node (lf 69823216705583) (lf 112162668904506) (lf 69823216705583) (lf 69823216705583)) (node (lf 69825498701911) (lf 1022438072027676698) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 7453250302387237781643) (lf 3178785) (lf 82469680971798) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 918836583665713180) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973286981) (lf 125359358771296) (lf 5973286981) (lf 5973286981)) (node (lf 108203214782563297027211302) (lf 1022435875017654328) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10182836931262867980292) (lf 3359055) (lf 8117414157129253093408) (lf 10182836931262867980292)) (node (lf 1080961228892078224) (lf 113261241024556) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1071970524325265550) (lf 9371927891819419615318) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389501029) (lf 8117234002149041668108) (lf 8389501029) (lf 8389501029))) (node (node (lf 33537319477261) (lf 3539325) (lf 8560118009296671146032) (lf 33537319477261)) (node (lf 9076653869361651925142) (lf 100067638165556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1044959917515800588) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 6124994650483552600078) (lf 2007267) (lf 2007267)))) (node (node (node (lf 303109) (lf 8523849825) (lf 7010609506107596963860) (lf 303109)) (node (lf 8486322024707362447494) (lf 963883579015348302) (lf 8560181070686570725444) (lf 8486322024707362447494)) (node (lf 4765294659) (lf 9371873833230728282170) (lf 4765294659) (lf 4765294659)) (node (lf 6510338137) (lf 1022435873407041568) (lf 6510338137) (lf 6510338137))) (node (node (lf 1171471) (lf 3440941) (lf 6936768489915630878746) (lf 1171471)) (node (lf 6936768500368374268044) (lf 1008918473160097820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980291) (lf 138554572243056) (lf 13758980291) (lf 13758980291)) (node (lf 62129454243881) (lf 124807321092158) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 118209782145171) (lf 3277145) (lf 8117540257918819696672) (lf 118209782145171)) (node (lf 6863008549520194945170) (lf 1144008871808794668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901350691461164236816) (lf 9298194960918998990938) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1957999) (lf 6125039685380314759180) (lf 1957999) (lf 1957999))) (node (node (lf 12819112079) (lf 113258757996572) (lf 891809488611885104) (lf 12819112079)) (node (lf 101717040857256) (lf 9371873829932193398836) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101272279) (lf 1044959917650018318) (lf 15101272279) (lf 15101272279)) (node (lf 8121131109) (lf 747675609777618958) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 335889) (lf 3211529) (lf 7010456384819777716246) (lf 335889)) (node (lf 15637749927) (lf 119855693889626) (lf 127550328914000) (lf 15637749927)) (node (lf 13758963909) (lf 9372080998813587701818) (lf 13758963909) (lf 13758963909)) (node (lf 123709890961569) (lf 1130524463755657252) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3288473613) (lf 3424567) (lf 855768596964950042) (lf 3288473613)) (node (lf 105015240155303) (lf 1008923970718318620) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 1026932873280389196) (lf 51132458639373) (lf 51132458639373)) (node (lf 1080992019110232232) (lf 1044959921408114758) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 12416393367) (lf 3424613) (lf 8117423166527531106340) (lf 12416393367)) (node (lf 101716973625493) (lf 117659421818926) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564352149) (lf 9298240002412830916708) (lf 14564352149) (lf 14564352149)) (node (lf 16040911055) (lf 6936768482219049484300) (lf 16040911055) (lf 16040911055))) (node (node (lf 10625756950164750401552) (lf 927837189810274350) (lf 8560136028093227171896) (lf 10625756950164750401552)) (node (lf 103916399648923) (lf 113261912113206) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020867820241098) (lf 124804502634516) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8523800679) (lf 990869989521752078) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1646737) (lf 3227925) (lf 8117396137233185439766) (lf 1646737)) (node (lf 12550774955) (lf 1144052852877934716) (lf 12550774955) (lf 12550774955)) (node (lf 127008023060679) (lf 13825409102) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731139018789) (lf 1022424879364341808) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10134659219) (lf 3547567) (lf 8117315077937450762272) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 1080990361923141660) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523139655) (lf 981897976518230094) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941675) (lf 5903597691702104670220) (lf 1941675) (lf 1941675))) (node (node (lf 14698373275) (lf 3359091) (lf 7010609516003201613862) (lf 14698373275)) (node (lf 93696104730989123407855638) (lf 927837188803641390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269451923604) (lf 1022405085738827788) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1085498367919587504) (lf 846753702068322316) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 55528894341157) (lf 981884783385329718) (lf 855787288662622268) (lf 55528894341157)) (node (lf 68723570860061) (lf 8486466144289054965814) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839366271999406604316) (lf 1044959918186889238) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 66527500640313) (lf 693635711844433940) (lf 66527500640313) (lf 66527500640313)))))) (node (node (node (node (node (lf 286725) (lf 1007675) (lf 6493974571253223391252) (lf 286725)) (node (lf 95119098552483) (lf 13691297868) (lf 882808886426894396) (lf 95119098552483)) (node (lf 103916399665325) (lf 9298140897932261146678) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 1022413882771505178) (lf 14832853197) (lf 14832853197))) (node (node (lf 1138699) (lf 3211543) (lf 846759198686937110) (lf 1138699)) (node (lf 12550758563) (lf 1080959575597105180) (lf 12550758563) (lf 12550758563)) (node (lf 7896134315035445444742) (lf 126458199326806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705812644005) (lf 1022438073504071728) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12013723795) (lf 3293509) (lf 8560081971703559094304) (lf 12013723795)) (node (lf 97318524526737) (lf 139646433427484) (lf 97318524526737) (lf 97318524526737)) (node (lf 52232104501263) (lf 9371954909019137376334) (lf 52232104501263) (lf 52232104501263)) (node (lf 1859787) (lf 639588119208902668) (lf 1859787) (lf 1859787))) (node (node (lf 33537319477275) (lf 3252619) (lf 8117450189224807006246) (lf 33537319477275)) (node (lf 105015777091751) (lf 9298122879135705120814) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 846753702403866636) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 8560172032700990390284) (lf 958563) (lf 958563)))) (node (node (node (lf 1335431) (lf 8523735135) (lf 6936768486617095995412) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1106040) (lf 8117459209618201296958) (lf 88859811120682653817520134)) (node (lf 12819325111) (lf 125356808634426) (lf 12819325111) (lf 12819325111)) (node (lf 69825364418639) (lf 1022407286104293408) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 42334217805837) (lf 3178789) (lf 6125039693076896153626) (lf 42334217805837)) (node (lf 103915460059277) (lf 14630469660) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512069) (lf 139653010145376) (lf 13490512069) (lf 13490512069)) (node (lf 135805189808295) (lf 124806918553656) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 12147957909) (lf 3178833) (lf 855771896439357472) (lf 12147957909)) (node (lf 3959873587) (lf 126455380754476) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 8855473100950141190230) (lf 62127843434569) (lf 62127843434569)) (node (lf 7315497005) (lf 8117243009348296425484) (lf 7315497005) (lf 7315497005))) (node (node (lf 51131384569877) (lf 3506559) (lf 7969840213335401267248) (lf 51131384569877)) (node (lf 31339772813353) (lf 119858847760436) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 1022407284896333838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 8117261024846317568014) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1613957) (lf 8389599329) (lf 8560136008302017871892) (lf 1613957)) (node (lf 3825541159) (lf 1080977169327194190) (lf 8560280149878373056580) (lf 3825541159)) (node (lf 14161633475) (lf 9298122885732774887482) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800657) (lf 1044959918857977888) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 13892722831) (lf 3440943) (lf 7010591495007622332442) (lf 13892722831)) (node (lf 8707709976289488437388) (lf 1144026463994478620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893197963) (lf 8043708269816829296716) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642313) (lf 1022425980218163268) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214797335) (lf 3440987) (lf 8117315080136474017828) (lf 2214797335)) (node (lf 31339638464533) (lf 100067235512366) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 1144034160576233562) (lf 1761491) (lf 1761491)) (node (lf 8523735143) (lf 720652911562194956) (lf 8523735143) (lf 8523735143))) (node (node (lf 87971266216078) (lf 8926461980) (lf 1044931877553176624) (lf 87971266216078)) (node (lf 1531963) (lf 9298194940028278063156) (lf 1531963) (lf 1531963)) (node (lf 15101272265) (lf 1022408384810631188) (lf 15101272265) (lf 15101272265)) (node (lf 16980549861) (lf 792711606051405838) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 79791760605869320014184452) (lf 3195149) (lf 7305658333195195957270) (lf 79791760605869320014184452)) (node (lf 15637815465) (lf 1080989263955099748) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 125358016593996) (lf 1630279) (lf 1630279)) (node (lf 15101264032) (lf 1022424878693253158) (lf 15101264032) (lf 15101264032))) (node (node (lf 9731956877) (lf 3277113) (lf 8117459189826991996954) (lf 9731956877)) (node (lf 105015105872015) (lf 1135026961187029020) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 1135019264605880396) (lf 121509793849485) (lf 121509793849485)) (node (lf 892971) (lf 16845094992) (lf 892971) (lf 892971))) (node (node (lf 12416458905) (lf 3457383) (lf 990882084283973668) (lf 12416458905)) (node (lf 9002857885867424759972) (lf 131953073193006) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832836757) (lf 9372026979807314968678) (lf 14832836757) (lf 14832836757)) (node (lf 1974385) (lf 792710506539778060) (lf 1974385) (lf 1974385))) (node (node (lf 2885984291) (lf 95666438078510) (lf 882806688343162936) (lf 2885984291)) (node (lf 9224227824150620029098) (lf 12214796342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1810525) (lf 1022418280549646358) (lf 1810525) (lf 1810525)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 548871) (lf 2056379) (lf 720657309608706068) (lf 548871)) (node (lf 99517413531813) (lf 15033171973) (lf 7969885255928744820796) (lf 99517413531813)) (node (lf 103916332548268) (lf 1035927977907241014) (lf 103916332548268) (lf 103916332548268)) (node (lf 139103322218701) (lf 1130506870898262042) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 9597722763) (lf 3326231) (lf 8560136009401529499670) (lf 9597722763)) (node (lf 26941055082509) (lf 837769590141796380) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486466157489704943750) (lf 139652339056726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8707908163813707907236) (lf 846777891659677752) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7748434236364146507923) (lf 3260743) (lf 7969822190140798730272) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 98967589650476) (lf 132503030833321) (lf 132503030833321)) (node (lf 113813078204559) (lf 1135020364117508174) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 6124985642184786214924) (lf 1663147) (lf 1663147))) (node (node (lf 51129237069845) (lf 3219847) (lf 1044926379995037734) (lf 51129237069845)) (node (lf 135802102669479) (lf 9371927869829187059758) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151126) (lf 1022425976460066828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 974899) (lf 1044912086343876620) (lf 974899) (lf 974899)))) (node (node (node (lf 1597579) (lf 140204511772910) (lf 6936804515414115024916) (lf 1597579)) (node (lf 100617059360931) (lf 16912539772) (lf 104459913527358) (lf 100617059360931)) (node (lf 17114325179) (lf 138550948364346) (lf 17114325179) (lf 17114325179)) (node (lf 12913288357932668993614) (lf 1022420480244023328) (lf 12913288357932668993614) (lf 12913288357932668993614))) (node (node (lf 112711552835723) (lf 3309861) (lf 7010483408616565243930) (lf 112711552835723)) (node (lf 103915728511117) (lf 16107044892) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 138553766936676) (lf 15638012101) (lf 15638012101)) (node (lf 9076870067985174806694) (lf 124807186874428) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10256777027746147745798) (lf 3342673) (lf 8560172043696106668064) (lf 10256777027746147745798)) (node (lf 12148170915) (lf 139649520484396) (lf 12148170915) (lf 12148170915)) (node (lf 62128917192781) (lf 9298239994716249522262) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 6789095450437302304780) (lf 16175177901) (lf 16175177901))) (node (node (lf 85837127663780156267462668) (lf 126452897726469) (lf 8117423173124600873008) (lf 85837127663780156267462668)) (node (lf 11511025036863824265240) (lf 131953475846196) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526963769431) (lf 1022420479036063758) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056371) (lf 6493974567954688507918) (lf 2056371) (lf 2056371)))) (node (node (node (lf 319495) (lf 3195139) (lf 8117459186528457113620) (lf 319495)) (node (lf 7046766629) (lf 981902375437156438) (lf 972886377472131142) (lf 7046766629)) (node (lf 55530505183301) (lf 9371927876426256826426) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332555735073) (lf 1022420480512458788) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 7600842263877932630150) (lf 3244337) (lf 7010609509406131847194) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 1026933971449659420) (lf 34637904994319) (lf 34637904994319)) (node (lf 1679437) (lf 9298086866831360507980) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 1022438074846249028) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3825410069) (lf 3342685) (lf 7010591500505180471332) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 102266258800686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 8855473106447699329120) (lf 14698602707) (lf 14698602707)) (node (lf 8523735087) (lf 7231862344203410636812) (lf 8523735087) (lf 8523735087))) (node (node (lf 104463940632718) (lf 11543830572) (lf 1044931877553291312) (lf 104463940632718)) (node (lf 94905178124558541550600218) (lf 8043618185729653817398) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52233044189211) (lf 1022421578950361108) (lf 52233044189211) (lf 52233044189211)) (node (lf 16443547829) (lf 7010609502809062080526) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1646727) (lf 3162383) (lf 6936768487716607623190) (lf 1646727)) (node (lf 3020251171) (lf 126451891093509) (lf 3020251171) (lf 3020251171)) (node (lf 98530627489893313900199942) (lf 138552156323916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843875) (lf 1022435873809694758) (lf 843875) (lf 843875))) (node (node (lf 11879456909) (lf 3440955) (lf 1044919782925271066) (lf 11879456909)) (node (lf 8781442908838841073806) (lf 1080987063388209180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464516) (lf 8486466157483194499150) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 811051) (lf 124809066037336) (lf 811051) (lf 811051))) (node (node (lf 1269787) (lf 3391851) (lf 8117360117232259432486) (lf 1269787)) (node (lf 9002857885867424645268) (lf 7600977388355065577518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16443482309) (lf 1144046255204139120) (lf 16443482309) (lf 16443482309)) (node (lf 7584194609) (lf 7969822179145682452492) (lf 7584194609) (lf 7584194609))) (node (node (lf 12013854883) (lf 12080701492) (lf 101161378644024) (lf 12013854883)) (node (lf 9224227823600260169882) (lf 9298077847537477845046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605901) (lf 1022425977131155478) (lf 68725718605901) (lf 68725718605901)) (node (lf 16577781975) (lf 5903651739295679725588) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 286739) (lf 139104664395965) (lf 8560009907512451268628) (lf 286739)) (node (lf 8412490009117514285188) (lf 15301910628) (lf 103360401899580) (lf 8412490009117514285188)) (node (lf 1564735) (lf 1135007169977974838) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 124804905173018) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 10403045515) (lf 3473693) (lf 8117450180428713984022) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1080963973643681820) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973286983) (lf 14630715482) (lf 5973286983) (lf 5973286983)) (node (lf 57731273252903) (lf 124806918438968) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 83417800140907063963435012) (lf 3440973) (lf 7010609512704666730528) (lf 83417800140907063963435012)) (node (lf 8855234388183685070992) (lf 102266124582956) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1071970524325265550) (lf 8855419057754612645974) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389533805) (lf 7010429357724455305228) (lf 8389533805) (lf 8389533805))) (node (node (lf 18143888187405) (lf 3441021) (lf 7969822198936891752496) (lf 18143888187405)) (node (lf 135801968320663) (lf 9298239972726016966702) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415303) (lf 1130524462145044492) (lf 135804250415303) (lf 135804250415303)) (node (lf 111830139851395718072385586) (lf 8117234003248553295886) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 7158066364012550996100) (lf 1148555360443678910) (lf 8117396136133673811988) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 17046757502) (lf 990896377935134782) (lf 6715398561535624495238)) (node (lf 17114325167) (lf 8043708259921224646714) (lf 17114325167) (lf 17114325167)) (node (lf 6510338141) (lf 1022425977802244128) (lf 6510338141) (lf 6510338141))) (node (node (lf 7527046280383705464964) (lf 3309863) (lf 8560009910810986151962) (lf 7527046280383705464964)) (node (lf 130304812884133) (lf 927853678659469340) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107537483) (lf 138553901154406) (lf 6107537483) (lf 6107537483)) (node (lf 57731273498697) (lf 124807186989116) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14429659287) (lf 3178841) (lf 990879885126402080) (lf 14429659287)) (node (lf 12282388627) (lf 1035922480349102124) (lf 12282388627) (lf 12282388627)) (node (lf 101553901283135817486237712) (lf 9298167939321234718810) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980484301) (lf 8117261023746805940236) (lf 16980484301) (lf 16980484301))) (node (node (lf 12819112091) (lf 98959536390151) (lf 7969876242132420296752) (lf 12819112091)) (node (lf 11511308765289616048152) (lf 8486430114392524308532) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900403601495359512) (lf 137998239399950) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 9224480056518695862450) (lf 8560027918612425900046) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1368199) (lf 3514795) (lf 8117540251321749930004) (lf 1368199)) (node (lf 11342766245) (lf 1035945571099918422) (lf 1044953867785797712) (lf 11342766245)) (node (lf 11953940561512800755716) (lf 9372026955618059157562) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510288929) (lf 137999715794980) (lf 6510288929) (lf 6510288929))) (node (node (lf 3288473615) (lf 3424565) (lf 846761398649716762) (lf 3288473615)) (node (lf 91277957943850287122169894) (lf 1135020364117164060) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110461608) (lf 1022435875957178438) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5973155865) (lf 3490145) (lf 8117414159328276348964) (lf 5973155865)) (node (lf 103915996995733) (lf 9297996778346138517550) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 9372081019704308629600) (lf 14698569875) (lf 14698569875)) (node (lf 16175194319) (lf 6936723446222775697420) (lf 16175194319) (lf 16175194319))) (node (node (lf 1297089471455658008) (lf 11678031918) (lf 7969840217733447778360) (lf 1297089471455658008)) (node (lf 105016045559979) (lf 9297996782744185028662) (lf 105016045559979) (lf 105016045559979)) (node (lf 104576584816600607743361050) (lf 1022435872601735188) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8121147495) (lf 7305766415188206534670) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1646725) (lf 3326223) (lf 6936804516513626652694) (lf 1646725)) (node (lf 3959775243) (lf 138547525812344) (lf 3959775243) (lf 3959775243)) (node (lf 118210990497987) (lf 123159127523406) (lf 118210990497987) (lf 118210990497987)) (node (lf 1859779) (lf 1022418282294476848) (lf 1859779) (lf 1859779))) (node (node (lf 1543675923) (lf 3162431) (lf 738678305187987488) (lf 1543675923)) (node (lf 1450033) (lf 1035953265466703900) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 9371909873022863589454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941731) (lf 138003474006108) (lf 1941731) (lf 1941731))) (node (node (lf 14698111123) (lf 3539307) (lf 7231952430489609371686) (lf 14698111123)) (node (lf 31339772698647) (lf 8043708253324154880046) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679371776148) (lf 1022398488668962828) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 7583965233) (lf 846753701128798220) (lf 7583965233) (lf 7583965233))) (node (node (lf 29140078370853) (lf 927841587856785462) (lf 990893079400251448) (lf 29140078370853)) (node (lf 68723570860085) (lf 9298086854736732602422) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555702301) (lf 1022438071759241238) (lf 53332555702301) (lf 53332555702301)) (node (lf 8121032793) (lf 6936669407425293664276) (lf 8121032793) (lf 8121032793))))) (node (node (node (node (lf 1204357) (lf 1139548161054572732) (lf 8117306064141126238228) (lf 1204357)) (node (lf 1368103) (lf 16107233392) (lf 990895278423507004) (lf 1368103)) (node (lf 69823216672815) (lf 113262180548666) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 1130524463084568602) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1155085) (lf 3211553) (lf 1044917583902015510) (lf 1155085)) (node (lf 103915728511147) (lf 1080966172666970140) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047028805) (lf 126458870415456) (lf 7047028805) (lf 7047028805)) (node (lf 131407277777063) (lf 990893079735795768) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10182836931263069331460) (lf 3408207) (lf 846764697184600096) (lf 10182836931263069331460)) (node (lf 1466419) (lf 117659287601196) (lf 1466419) (lf 1466419)) (node (lf 44535523156041) (lf 9371954913417183887446) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315693645) (lf 666609716973174796) (lf 7315693645) (lf 7315693645))) (node (node (lf 51129505521677) (lf 3383707) (lf 7010609521500759752752) (lf 51129505521677)) (node (lf 9076626847213796245654) (lf 102266661453876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 1022398488803180558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007251) (lf 6789077437138304417806) (lf 2007251) (lf 2007251)))) (node (node (node (lf 565253) (lf 8523817073) (lf 846758099175309332) (lf 565253)) (node (lf 8486322024707295297670) (lf 981897977524863054) (lf 972885277557784644) (lf 8486322024707295297670)) (node (lf 13356277955) (lf 8043744288718243676218) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018337) (lf 1022438072430329888) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 43433863536651) (lf 3457325) (lf 792718202181648410) (lf 43433863536651)) (node (lf 8707709976289488486564) (lf 1026932871938015260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698520779) (lf 139654083887216) (lf 14698520779) (lf 14698520779)) (node (lf 66527500754985) (lf 138001460625470) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14429905047) (lf 3293529) (lf 972865486751203360) (lf 14429905047)) (node (lf 1482805) (lf 98967723868206) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 9371981937213971415130) (lf 6107619411) (lf 6107619411)) (node (lf 7584211047) (lf 6493974566855176880140) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111055) (lf 117656804573212) (lf 8117459201921619902512) (lf 10403111055)) (node (lf 101717040857240) (lf 963869284357554228) (lf 101717040857240) (lf 101717040857240)) (node (lf 14564384969) (lf 1022399588717477908) (lf 14564384969) (lf 14564384969)) (node (lf 8121131061) (lf 8560036925811680657422) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 598033) (lf 3227913) (lf 8117261029244364079126) (lf 598033)) (node (lf 11879653541) (lf 1135026961187028997) (lf 990910671586295896) (lf 11879653541)) (node (lf 125907840344261) (lf 113263388508236) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101296856) (lf 124805576376356) (lf 15101296856) (lf 15101296856))) (node (node (lf 5435957261) (lf 3473719) (lf 8117423161029972967450) (lf 5435957261)) (node (lf 97318524477583) (lf 1135024762163740700) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 8855473095452583051340) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080992018976014504) (lf 124809065988176) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 14563877015) (lf 3457381) (lf 855774095462613028) (lf 14563877015)) (node (lf 134702591025317) (lf 119858445107246) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832787605) (lf 9372026978707803340900) (lf 14832787605) (lf 14832787605)) (node (lf 16040911023) (lf 7010555458514021908492) (lf 16040911023) (lf 16040911023))) (node (node (lf 15100813465) (lf 963865986829303854) (lf 855785089639366712) (lf 15100813465)) (node (lf 103916399583387) (lf 117659958689846) (lf 103916399583387) (lf 103916399583387)) (node (lf 1126020867820241050) (lf 1044959918052671508) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8523800663) (lf 78071634460686) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1384601) (lf 3277077) (lf 828744801116946454) (lf 1384601)) (node (lf 11611234443) (lf 11543085084) (lf 11611234443) (lf 11611234443)) (node (lf 118211393151171) (lf 138552290541646) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280644) (lf 1022425978875985968) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403094675) (lf 3178821) (lf 8560036935707285307424) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 126451891093532) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232238784583) (lf 9298140911126400680014) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958115) (lf 6493893502061884063756) (lf 1958115) (lf 1958115))) (node (node (lf 120409073868947) (lf 3391859) (lf 8117414160427787976742) (lf 120409073868947)) (node (lf 93696104703966975552176150) (lf 9298086850338686091310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854576788) (lf 1022407284762116108) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507124990128) (lf 8560136003903971360780) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 88253503491431971867082756) (lf 1080963975187660854) (lf 7969849227131725791292) (lf 88253503491431971867082756)) (node (lf 33538661785629) (lf 9298122883533751631926) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492374438441746460) (lf 1022405086678351898) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 113643491687329514818043960) (lf 8117261028144852451348) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))))) (node (node (node (node (node (lf 548869) (lf 2072827) (lf 6789122476433113088020) (lf 548869)) (node (lf 99517413499043) (lf 14630469637) (lf 7969876248729490063420) (lf 99517413499043)) (node (lf 139100906021045) (lf 9371927874227233570870) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353243) (lf 1022418280818081818) (lf 16980353243) (lf 16980353243))) (node (node (lf 1006739467) (lf 3227927) (lf 7969840199041750106134) (lf 1006739467)) (node (lf 12550758539) (lf 819754091852234780) (lf 12550758539) (lf 12550758539)) (node (lf 8486430125394151096454) (lf 131955757547606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108474179749) (lf 1130524464560963632) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161207443) (lf 3342661) (lf 7010591498306157215776) (lf 14161207443)) (node (lf 132503030849709) (lf 95669054717996) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465414) (lf 9298194954321929224270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1859755) (lf 5682263784414951669772) (lf 1859755) (lf 1859755))) (node (node (lf 51129505521691) (lf 3424633) (lf 891803991993270310) (lf 51129505521691)) (node (lf 105015777091735) (lf 9371909855430677545006) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 1022420478901846028) (lf 47834326425623) (lf 47834326425623)) (node (lf 958547) (lf 8117459182130410602508) (lf 958547) (lf 958547)))) (node (node (node (lf 1597575) (lf 8523735103) (lf 792714903646765076) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 16912449541) (lf 891817186132803646) (lf 88859811120685952419553286)) (node (lf 140200551866551) (lf 126456320278586) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913153249393756520526) (lf 1022408385615937568) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 80999653353768227677749252) (lf 3195173) (lf 6493974574551758274586) (lf 80999653353768227677749252)) (node (lf 103915728511141) (lf 15033171996) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 126459138850916) (lf 14564270279) (lf 14564270279)) (node (lf 9076870068535266394310) (lf 1044959920468590648) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 810731505810817156) (lf 3211601) (lf 7305793446681575456800) (lf 810731505810817156)) (node (lf 3691405331) (lf 131952938975276) (lf 3691405331) (lf 3691405331)) (node (lf 62128917192783) (lf 1035945570093285462) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177957) (lf 5903651734897633214476) (lf 16175177957) (lf 16175177957))) (node (node (lf 51131384569869) (lf 3539327) (lf 8117414165925346115632) (lf 51131384569869)) (node (lf 66524279136309) (lf 123157382692916) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108004270018969750) (lf 1022408384407977998) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023603) (lf 693632414249074702) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1105927) (lf 8389533793) (lf 8117423157731438084116) (lf 1105927)) (node (lf 7046766631) (lf 113258758340686) (lf 990900775847329862) (lf 7046766631)) (node (lf 8338874188302428700867) (lf 9371909862027747311674) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6510321753) (lf 1022408385884373028) (lf 6510321753) (lf 6510321753))) (node (node (lf 11745222795) (lf 3457327) (lf 828746999200677914) (lf 11745222795)) (node (lf 1433647) (lf 963883575726948380) (lf 1433647) (lf 1433647)) (node (lf 14698504387) (lf 8265069198701746569292) (lf 14698504387) (lf 14698504387)) (node (lf 108807456308923179341512744) (lf 124807723745348) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3825410071) (lf 3473755) (lf 6936768495413189017636) (lf 3825410071)) (node (lf 33538661720085) (lf 7896026214343152943150) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794259) (lf 9372081016405773746266) (lf 1794259) (lf 1794259)) (node (lf 7449927759) (lf 8117288045344570212364) (lf 7449927759) (lf 7449927759))) (node (node (lf 104464343318678) (lf 8053293063) (lf 972874282844225584) (lf 104464343318678)) (node (lf 34638710399003) (lf 9372026952319524274228) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101272217) (lf 1022413882368851988) (lf 15101272217) (lf 15101272217)) (node (lf 2072821) (lf 8560081961807954444302) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1187975) (lf 3244301) (lf 747680006884605974) (lf 1187975)) (node (lf 15637881001) (lf 125352379449349) (lf 15637881001) (lf 15637881001)) (node (lf 47834058006599) (lf 126457528238156) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709823844512) (lf 1022425978204897318) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 10805715087) (lf 3309881) (lf 8560181047596826542106) (lf 10805715087)) (node (lf 131404458745999) (lf 1144034160575987740) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 8043744299713359953998) (lf 121509793800333) (lf 121509793800333)) (node (lf 909387) (lf 127558583386192) (lf 909387) (lf 909387))) (node (node (lf 14563942553) (lf 3506535) (lf 6789194543922755797030) (lf 14563942553)) (node (lf 9002857885867424759956) (lf 11677925422) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16443449541) (lf 1135033558257041510) (lf 16443449541) (lf 16443449541)) (node (lf 7584210993) (lf 8560081960708442816524) (lf 7584210993) (lf 7584210993))) (node (node (lf 11208532131) (lf 1135002771930857477) (lf 891813887597920312) (lf 11208532131)) (node (lf 9224227824150620029082) (lf 138550679928886) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555817037) (lf 1022420479572934678) (lf 53332555817037) (lf 53332555817037)) (node (lf 17114783975) (lf 6789077440436839301140) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 155659) (lf 2072701) (lf 7969714097152671875092) (lf 155659)) (node (lf 125905692598437) (lf 15033475168) (lf 8117459208518689669180) (lf 125905692598437)) (node (lf 138551150198964) (lf 9298194941127789690934) (lf 138551150198964) (lf 138551150198964)) (node (lf 16980353229) (lf 1022421579353014298) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403029131) (lf 3162395) (lf 855766397941694486) (lf 10403029131)) (node (lf 33538124849165) (lf 12214255644) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646665) (lf 123159932829786) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 1022420481854636088) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1220629) (lf 3342663) (lf 8117396142730743578656) (lf 1220629)) (node (lf 132503030833297) (lf 100067101294636) (lf 132503030833297) (lf 132503030833297)) (node (lf 131405532684431) (lf 1144027563506466894) (lf 131405532684431) (lf 131405532684431)) (node (lf 9224444023323630321834) (lf 6493920523659648335884) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 33537051025421) (lf 3375485) (lf 972868785286086694) (lf 33537051025421)) (node (lf 135802102669463) (lf 8855446057362144362542) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 124803965648908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 811091) (lf 8117540246923703418892) (lf 811091) (lf 811091)))) (node (node (node (lf 1335443) (lf 1148555360443678910) (lf 7010591491709087449108) (lf 1335443)) (node (lf 127005338427555) (lf 17046683653) (lf 1044939574134571070) (lf 127005338427555)) (node (lf 12819292335) (lf 139650460008506) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1130506871300915232) (lf 1843297) (lf 1843297))) (node (node (lf 112711552868493) (lf 3162407) (lf 720660608143589402) (lf 112711552868493)) (node (lf 130304812916909) (lf 983068) (lf 130304812916909) (lf 130304812916909)) (node (lf 15638143177) (lf 139653278580836) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1022435875286089788) (lf 1908841) (lf 1908841))) (node (node (lf 84023517546404981246148614) (lf 3408215) (lf 891800692518862880) (lf 84023517546404981246148614)) (node (lf 12148170899) (lf 8855355984270085161004) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418129) (lf 9372026971011221946454) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980484325) (lf 6936669403027247153164) (lf 16980484325) (lf 16980484325))) (node (node (lf 85837127663781805736230924) (lf 131950455947269) (lf 855780692532379696) (lf 85837127663781805736230924)) (node (lf 11511308765289750364184) (lf 12080578612) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12691900407449987498056) (lf 1022424877082640398) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1859795) (lf 6789122473134578204686) (lf 1859795) (lf 1859795)))) (node (node (node (lf 581639) (lf 3227907) (lf 990873288056635412) (lf 581639)) (node (lf 3825606697) (lf 981902375571374166) (lf 8560280150977884684358) (lf 3825606697)) (node (lf 11953832472922519257092) (lf 9371954898024021098554) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6510321697) (lf 1022424878559035428) (lf 6510321697) (lf 6510321697))) (node (node (lf 1187857) (lf 3260721) (lf 846761397710192666) (lf 1187857)) (node (lf 25841409253391) (lf 1035941170838618140) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 8265105227498765598796) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506789388489) (lf 124807723860036) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5972893717) (lf 3277151) (lf 8117396144929766834212) (lf 5972893717)) (node (lf 103916265447603) (lf 8043618181331607306286) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 1080987063925211232) (lf 14430134467) (lf 14430134467)) (node (lf 7449731119) (lf 738667310071709708) (lf 7449731119) (lf 7449731119))) (node (node (lf 1318945) (lf 927836090298646572) (lf 7010609525898806263864) (lf 1318945)) (node (lf 94905178115550791936065562) (lf 8264979114614571089974) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584825608357357961290) (lf 1022424877485293588) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2007221) (lf 846754800640425998) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1187973) (lf 3211535) (lf 792716003158392854) (lf 1187973)) (node (lf 3959791659) (lf 126451891093511) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 139651667968076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811075) (lf 1022438072832983078) (lf 811075) (lf 811075))) (node (node (lf 11879587985) (lf 3473723) (lf 8117540254620284813338) (lf 11879587985)) (node (lf 8781505959783715651726) (lf 123153356161052) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 990904631520952460) (lf 8855401038958056620110) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 614443) (lf 138003205570648) (lf 614443) (lf 614443))) (node (node (lf 50031738724379) (lf 3441003) (lf 792724800190939174) (lf 50031738724379)) (node (lf 1499191) (lf 8265060175009817395246) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 9372081028500401651824) (lf 14832672917) (lf 14832672917)) (node (lf 7584161873) (lf 8117396131735627300876) (lf 7584161873) (lf 7584161873))) (node (node (lf 8338730055520019054755) (lf 927840488345157684) (lf 1044936275599687736) (lf 8338730055520019054755)) (node (lf 1548349) (lf 8043708257722201391158) (lf 1548349) (lf 1548349)) (node (lf 51133398229021) (lf 124804636737558) (lf 51133398229021) (lf 51133398229021)) (node (lf 16577781943) (lf 6125012668180596998164) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548899) (lf 139104127525053) (lf 7010501419716539875348) (lf 548899)) (node (lf 8412526037914533249156) (lf 15436128358) (lf 1044938474622943292) (lf 8412526037914533249156)) (node (lf 34638576148527) (lf 1144014369366933558) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701915) (lf 137999044706330) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 11476885643) (lf 3490077) (lf 891795195900248086) (lf 11476885643)) (node (lf 90673421238057828838834188) (lf 1144014369366392860) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047028807) (lf 138553095848026) (lf 7047028807) (lf 7047028807)) (node (lf 108203214782563847118798918) (lf 138001057972280) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10182728842672787832836) (lf 3457357) (lf 7305757417884556427296) (lf 10182728842672787832836)) (node (lf 1080961229026328720) (lf 837764096744439852) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 130855776895118) (lf 981902374564741206) (lf 130855776895118) (lf 130855776895118)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637))) (node (node (lf 33537319477269) (lf 3473789) (lf 8117396151526836600880) (lf 33537319477269)) (node (lf 7010591510958326464662) (lf 1144009971320422446) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441649815) (lf 76972458491916) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 666610816484802574) (lf 2023669) (lf 2023669)))) (node (node (node (lf 106501) (lf 8523849849) (lf 828743701605318676) (lf 106501)) (node (lf 8486285992611741450374) (lf 112159112495180) (lf 8560280146579838173246) (lf 8486285992611741450374)) (node (lf 1144019321196298414) (lf 8855364999165921312826) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332690051105) (lf 124805307826208) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 918828891447050372) (lf 3375405) (lf 8117306067439661121562) (lf 918828891447050372)) (node (lf 130303739076749) (lf 963882476215304220) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107553867) (lf 139653412798566) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 1044959920737026108) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12282159251) (lf 3211609) (lf 87967239110688) (lf 12282159251)) (node (lf 12550824099) (lf 9372026947921477763116) (lf 12550824099) (lf 12550824099)) (node (lf 101553901350691461298487312) (lf 9371954915616207143002) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16980484269) (lf 693631314737446924) (lf 16980484269) (lf 16980484269))) (node (node (lf 10805764239) (lf 1089564) (lf 8117450194722365145136) (lf 10805764239)) (node (lf 101717107974313) (lf 927840487338524724) (lf 101717107974313) (lf 101717107974313)) (node (lf 103972048137830297584074776) (lf 1022435872199081998) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2007157) (lf 6936723447322287325198) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1630343) (lf 3383707) (lf 990873288190951444) (lf 1630343)) (node (lf 11879653543) (lf 1080981567373705302) (lf 120952588042320) (lf 11879653543)) (node (lf 13758931139) (lf 1135009369001230394) (lf 13758931139) (lf 13758931139)) (node (lf 6510223393) (lf 1022435873675477028) (lf 6510223393) (lf 6510223393))) (node (node (lf 5435957263) (lf 3473717) (lf 8560136011600552755226) (lf 5435957263)) (node (lf 91277957943849737030778894) (lf 1144027563506122780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51132727140365) (lf 9298167931624653324364) (lf 51132727140365) (lf 51132727140365)) (node (lf 8855486620552901755048) (lf 1022438074980466758) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10268893333) (lf 3514795) (lf 846766896207855652) (lf 10268893333)) (node (lf 103916265447589) (lf 112161863598126) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832836819) (lf 1035953266674679908) (lf 14832836819) (lf 14832836819)) (node (lf 16175194287) (lf 7969741114352389636108) (lf 16175194287) (lf 16175194287))) (node (node (lf 1297089471455658000) (lf 11678048302) (lf 8117414170323392626744) (lf 1297089471455658000)) (node (lf 105016045559963) (lf 9371783759039157452854) (lf 105016045559963) (lf 105016045559963)) (node (lf 104576584825607806998102042) (lf 1022438071625023508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8121147479) (lf 855761999895183374) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1253521) (lf 3178773) (lf 7231952421693516349462) (lf 1253521)) (node (lf 11745468587) (lf 139646903238776) (lf 11745468587) (lf 11745468587)) (node (lf 118211393167559) (lf 126457662455886) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859747) (lf 1022420481317765168) (lf 1859747) (lf 1859747))) (node (node (lf 1812111379) (lf 3309887) (lf 8117306070738196004896) (lf 1812111379)) (node (lf 62125695688749) (lf 1080989262411497500) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097415308) (lf 8265123242996786741326) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056429) (lf 1044959922884509788) (lf 2056429) (lf 2056429))) (node (node (lf 12550627467) (lf 3285391) (lf 828753596270444582) (lf 12550627467)) (node (lf 34638307581975) (lf 8265069182209072152622) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098999269854691476) (lf 1022399588180606988) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 132507124990184) (lf 7969840193544191967244) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 55528357437477) (lf 963870384875814966) (lf 8560280143281303289912) (lf 55528357437477)) (node (lf 33539064438813) (lf 9371873831031705026614) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057693) (lf 1130524462816133142) (lf 68725987057693) (lf 68725987057693)) (node (lf 8121032761) (lf 7010456383720266088468) (lf 8121032761) (lf 8121032761))))) (node (node (node (node (lf 1335429) (lf 1139548160517701820) (lf 8560027921910960783380) (lf 1335429)) (node (lf 56628003282983) (lf 983045) (lf 8560280145480326545468) (lf 56628003282983)) (node (lf 1432179320012849198) (lf 117660227125306) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 52232909938767) (lf 124804905287706) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 42333143932939) (lf 3244321) (lf 972859989193064470) (lf 42333143932939)) (node (lf 97318390292621) (lf 13690830876) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973352521) (lf 131956428636256) (lf 5973352521) (lf 5973352521)) (node (lf 135805324288199) (lf 1022438074040942648) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 99516071190675) (lf 3440975) (lf 8560136014899087638560) (lf 99516071190675)) (node (lf 3691421747) (lf 119858310889516) (lf 3691421747) (lf 3691421747)) (node (lf 53331750412365) (lf 1026938370838528086) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315693613) (lf 8559955859918876213260) (lf 7315693613) (lf 7315693613))) (node (node (lf 51131384602653) (lf 3408255) (lf 7231970450385677025328) (lf 51131384602653)) (node (lf 9076653869361651826838) (lf 112162266251316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068102) (lf 1022399588314824718) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007219) (lf 7305586271203111387150) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1155205) (lf 8523817057) (lf 7969840197942238478356) (lf 1155205)) (node (lf 1384489) (lf 1008919575289135182) (lf 107758448410692) (lf 1384489)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 6510338129) (lf 1130524463487221792) (lf 6510338129) (lf 6510338129))) (node (node (lf 9961448974183116652550) (lf 3506477) (lf 8117360110635189665818) (lf 9961448974183116652550)) (node (lf 8707655931444491223180) (lf 1035940071326973980) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 16912449656) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642341) (lf 1022438074443595838) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7896026202252887867526) (lf 3342681) (lf 990879885260718112) (lf 7896026202252887867526)) (node (lf 29140480991253) (lf 8412526041208705155118) (lf 29140480991253) (lf 29140480991253)) (node (lf 5839151171) (lf 9298239996915272777818) (lf 5839151171) (lf 5839151171)) (node (lf 8523751535) (lf 6789122472035066576908) (lf 8523751535) (lf 8523751535))) (node (node (lf 12819062935) (lf 123151744991239) (lf 8560181059691454447664) (lf 12819062935)) (node (lf 833265998702641304) (lf 9298122882434240004148) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384921) (lf 1022401787740766228) (lf 14564384921) (lf 14564384921)) (node (lf 8389566565) (lf 6936768483318561112078) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 335897) (lf 3260681) (lf 6789122477532624715798) (lf 335897)) (node (lf 12416524453) (lf 1035951068658057312) (lf 1044953867785846872) (lf 12416524453)) (node (lf 15369576645) (lf 117661435084876) (lf 15369576645) (lf 15369576645)) (node (lf 123709823844512) (lf 1044959919126413348) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 3288604689) (lf 3178809) (lf 855768597904474138) (lf 3288604689)) (node (lf 131403519221927) (lf 1144031961552699420) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 1035940072535146572) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909421) (lf 138003205521488) (lf 909421) (lf 909421))) (node (node (lf 10805780629) (lf 3359079) (lf 8117450188125295378468) (lf 10805780629)) (node (lf 103915996881045) (lf 123156980039726) (lf 103915996881045) (lf 103915996881045)) (node (lf 14161584277) (lf 1135032458745413732) (lf 14161584277) (lf 14161584277)) (node (lf 17114718415) (lf 7231916387398939181068) (lf 17114718415) (lf 17114718415))) (node (node (lf 15100813457) (lf 981880385204600878) (lf 8117423177522647384120) (lf 15100813457)) (node (lf 105015911276715) (lf 119858981978166) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020867820175514) (lf 1022401787874983958) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8523800631) (lf 1044913185855504398) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1646745) (lf 3293461) (lf 8560117995003019984918) (lf 1646745)) (node (lf 11745452195) (lf 1008900880973791260) (lf 11745452195) (lf 11745452195)) (node (lf 127007486173379) (lf 139651802185806) (lf 127007486173379) (lf 127007486173379)) (node (lf 107598678076773038304280612) (lf 124806381568048) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013707411) (lf 3195205) (lf 6936768493214165762080) (lf 12013707411)) (node (lf 11216124826914795094032) (lf 131949449314332) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523106831) (lf 9371927887421373104206) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056431) (lf 6936615359831718608908) (lf 2056431) (lf 2056431))) (node (node (lf 981886983751221386) (lf 3424627) (lf 855775194034716710) (lf 981886983751221386)) (node (lf 93696104730988573316399126) (lf 9371873826633658515502) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1761367) (lf 1022408384273760268) (lf 1761367) (lf 1761367)) (node (lf 132507124957360) (lf 8117423153333391573004) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 88255274378863047984037892) (lf 12483338298) (lf 8117423179721670639676) (lf 88255274378863047984037892)) (node (lf 68723570810925) (lf 9371909859828724056118) (lf 68723570810925) (lf 68723570810925)) (node (lf 15101305051) (lf 1130491477735243802) (lf 15101305051) (lf 15101305051)) (node (lf 1024123) (lf 693635712783958036) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 90119) (lf 2089211) (lf 6936696429023057936404) (lf 90119)) (node (lf 125905692565667) (lf 14630821978) (lf 8117450201319434911804) (lf 125905692565667)) (node (lf 139100906021037) (lf 9371954895824997842998) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101305037) (lf 846761398985261082) (lf 15101305037) (lf 15101305037))) (node (node (lf 1812045835) (lf 3277079) (lf 8117414151631694954518) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 12080021532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8486466154191170060422) (lf 14362280022) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229124) (lf 124806381682736) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 12013756563) (lf 3162439) (lf 7305739403486046912544) (lf 12013756563)) (node (lf 132503030849705) (lf 8855220876281263800364) (lf 132503030849705) (lf 132503030849705)) (node (lf 100949364644900102929465358) (lf 9298239990318203011150) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2056395) (lf 5903624713299868942348) (lf 2056395) (lf 2056395))) (node (node (lf 15944730714125) (lf 3449251) (lf 990883183661285414) (lf 15944730714125)) (node (lf 135802505339063) (lf 8855419035764380090414) (lf 135802505339063) (lf 135802505339063)) (node (lf 52232641372183) (lf 1022421578413490188) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 990868890010124300) (lf 958515) (lf 958515)))) (node (node (node (lf 1204363) (lf 8523604031) (lf 8117360107336654782484) (lf 1204363)) (node (lf 96218610196643) (lf 16912523388) (lf 972881979022901310) (lf 96218610196643)) (node (lf 12819325103) (lf 131953878499386) (lf 12819325103) (lf 12819325103)) (node (lf 12913288357932669026390) (lf 1022413883174158368) (lf 12913288357932669026390) (lf 12913288357932669026390))) (node (node (lf 81000833945388945089052676) (lf 3227941) (lf 6789122479731647971354) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 15301640220) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 131956697071716) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266394278) (lf 1022424880169648188) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1237015) (lf 3244369) (lf 882793493264105504) (lf 1237015)) (node (lf 12282405043) (lf 11543707692) (lf 12282405043) (lf 12282405043)) (node (lf 62127843434513) (lf 9298194958719975735382) (lf 62127843434513) (lf 62127843434513)) (node (lf 16980517101) (lf 6125012663782550487052) (lf 16980517101) (lf 16980517101))) (node (node (lf 85837127663781805736280084) (lf 113258757996549) (lf 846773493277622320) (lf 85837127663781805736280084)) (node (lf 66524279136281) (lf 125356405981236) (lf 66524279136281) (lf 66524279136281)) (node (lf 1108003719927611542) (lf 1022413881966198798) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2056419) (lf 8559982882616152113166) (lf 2056419) (lf 2056419)))) (node (node (node (lf 122887) (lf 8121098337) (lf 855765299369590804) (lf 122887)) (node (lf 3288670245) (lf 1135020364855738446) (lf 108857960038470) (lf 3288670245)) (node (lf 1613893) (lf 8265123232001670463546) (lf 1613893) (lf 1613893)) (node (lf 53332555800609) (lf 1022413883442593828) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 13892706443) (lf 3178801) (lf 7969822186842263846938) (lf 13892706443)) (node (lf 34637904994343) (lf 981897974504865820) (lf 34637904994343) (lf 34637904994343)) (node (lf 14698504331) (lf 8412643151291691417676) (lf 14698504331) (lf 14698504331)) (node (lf 132506789404901) (lf 138001863278660) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 5972893719) (lf 3490139) (lf 8117360116132747804708) (lf 5972893719)) (node (lf 64324987297813) (lf 8043600166933097791534) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 8486529217773582450784) (lf 1728707) (lf 1728707)) (node (lf 7449927727) (lf 720652912501719052) (lf 7449927727) (lf 7449927727))) (node (node (lf 104464343318670) (lf 783720902088310828) (lf 990888681353740336) (lf 104464343318670)) (node (lf 94905178124558541550665770) (lf 102266795671606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008925627905540248) (lf 1022418280415428628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16980549813) (lf 6936804512115580141582) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1253511) (lf 3260685) (lf 8117315072439892623382) (lf 1253511)) (node (lf 1400875) (lf 125352379449351) (lf 1400875) (lf 1400875)) (node (lf 56630151012419) (lf 131955086458956) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859683) (lf 124805710479398) (lf 1859683) (lf 1859683))) (node (node (lf 11879456911) (lf 3359035) (lf 990876586591518746) (lf 11879456911)) (node (lf 7010555477762724118670) (lf 1026943867054456860) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 8265105228598277226574) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 138004279394384) (lf 909355) (lf 909355))) (node (node (lf 14564139161) (lf 3342697) (lf 6936768496512700645414) (lf 14564139161)) (node (lf 9002839869819446395028) (lf 138550143057966) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564237461) (lf 1144040757646000230) (lf 14564237461) (lf 14564237461)) (node (lf 62129856716849) (lf 6936804511016068513804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013838499) (lf 1144009971790233646) (lf 972878680488017976) (lf 12013838499)) (node (lf 9224227824150619963546) (lf 139650191573046) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057755) (lf 1022421579084578838) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114783959) (lf 6936651393026784149524) (lf 17114783959) (lf 17114783959))))) (node (node (node (node (lf 286731) (lf 8389369917) (lf 8117288049742616723476) (lf 286731)) (node (lf 125906229502117) (lf 15033171975) (lf 891816086621175868) (lf 125906229502117)) (node (lf 138551150198956) (lf 9298239977124063477814) (lf 138551150198956) (lf 138551150198956)) (node (lf 1135030266232520908) (lf 1022424877887946778) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 11476770955) (lf 3375389) (lf 8117423158830949711894) (lf 11476770955)) (node (lf 90671650296583557193433100) (lf 918834384642424860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 4899528773) (lf 126458467762266) (lf 4899528773) (lf 4899528773)) (node (lf 9003074083391570215076) (lf 1022424879901212728) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 29139004465171) (lf 3375437) (lf 828750298675085344) (lf 29139004465171)) (node (lf 797232803100295312) (lf 9297978762848117375020) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130855776895174) (lf 8265123247394833252438) (lf 130855776895174) (lf 130855776895174)) (node (lf 1941613) (lf 6789068428839538032652) (lf 1941613) (lf 1941613))) (node (node (lf 51129237069837) (lf 3391869) (lf 990883183795601446) (lf 51129237069837)) (node (lf 105015642742935) (lf 8855473078959908634670) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748167) (lf 1022435872064864268) (lf 119311441748167) (lf 119311441748167)) (node (lf 811059) (lf 990868890144440332) (lf 811059) (lf 811059)))) (node (node (node (lf 1597587) (lf 140204511772862) (lf 828743700665794580) (lf 1597587)) (node (lf 127005875298467) (lf 17046741118) (lf 8117540274411494113342) (lf 127005875298467)) (node (lf 140200551833775) (lf 918836586618650682) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690051161) (lf 1022421579755667488) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 774698310208405636) (lf 3227943) (lf 8117288053041151606810) (lf 774698310208405636)) (node (lf 130304007577741) (lf 16912449564) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 131956831289446) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1022438074309378108) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10256777044238889312262) (lf 3424599) (lf 8117459193125526880288) (lf 10256777044238889312262)) (node (lf 12550856883) (lf 9371873825534146887724) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298487368) (lf 1135024762164019286) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 15906676941) (lf 7010456379322219577356) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805797015) (lf 95666437472284) (lf 8560145030894435418160) (lf 10805797015)) (node (lf 94300641405253634983526424) (lf 138550545711156) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 12691792317210438467608) (lf 1022425976594284558) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1859763) (lf 720654011073822734) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1171591) (lf 3416479) (lf 81370169344020) (lf 1171591)) (node (lf 7046832169) (lf 1008923973335646294) (lf 990910671452045392) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 9371972912422530613306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510288977) (lf 1022425978070679588) (lf 6510288977) (lf 6510288977))) (node (node (lf 1140973581) (lf 3309873) (lf 7969840201240773361690) (lf 1140973581)) (node (lf 34637770743823) (lf 1080977167783411740) (lf 34637770743823) (lf 34637770743823)) (node (lf 42336231399437) (lf 8265123241897275113548) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388457) (lf 1044959921273897028) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3825475609) (lf 3318163) (lf 8560118002699601379364) (lf 3825475609)) (node (lf 101716973740197) (lf 8855274920576303972398) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 8117306059743079727116) (lf 16175194343) (lf 16175194343))) (node (node (lf 1297054836503805968) (lf 963864887317676076) (lf 7305757431078695960632) (lf 1297054836503805968)) (node (lf 94905178124557991190806554) (lf 8855274924974350483510) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825608357357961242) (lf 1022425976996937748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023543) (lf 8117414147233648443406) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1253509) (lf 3244303) (lf 8117360108436166410262) (lf 1253509)) (node (lf 3020251147) (lf 1144046255808168048) (lf 3020251147) (lf 3020251147)) (node (lf 98531217821732469624815622) (lf 117661569302606) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 1130524463889874982) (lf 1876195) (lf 1876195))) (node (node (lf 792721505079378060) (lf 3506491) (lf 990876586725834778) (lf 792721505079378060)) (node (lf 8781505959783715618958) (lf 1135030259721961500) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062962225558880396) (lf 963883578008715342) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 109412288176133264657432618) (lf 1044959922616074328) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10404368996933625331722) (lf 3457387) (lf 8560081975002093977638) (lf 10404368996933625331722)) (node (lf 34638441930791) (lf 8855355985369596788782) (lf 34638441930791) (lf 34638441930791)) (node (lf 16443285653) (lf 1144052852273938552) (lf 16443285653) (lf 16443285653)) (node (lf 7584161841) (lf 828739303558807564) (lf 7584161841) (lf 7584161841))) (node (node (lf 1351717) (lf 1035926879402246196) (lf 8117540271112959230008) (lf 1351717)) (node (lf 33539064504365) (lf 8265069186607118663734) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605853) (lf 137998776270870) (lf 68725718605853) (lf 68725718605853)) (node (lf 16577650871) (lf 6493947549655459119124) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1139548161054703836) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 15436144742) (lf 972880879913992252) (lf 8412526040113556504708)) (node (lf 69823216705591) (lf 9372080996614564446262) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690001999) (lf 1022435873004388378) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 13624369291) (lf 3522845) (lf 990874387568263190) (lf 13624369291)) (node (lf 90673421238059478307602444) (lf 12482723868) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436416069) (lf 139652607492186) (lf 5436416069) (lf 5436416069)) (node (lf 108203214782563847118798886) (lf 972878681226281016) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10182836929063844724740) (lf 3539277) (lf 846764696245076000) (lf 10182836929063844724740)) (node (lf 1080961229026295952) (lf 112161729380396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 130855776862350) (lf 9298140915524447191126) (lf 130855776862350) (lf 130855776862350)) (node (lf 7584194605) (lf 666609716033650700) (lf 7584194605) (lf 7584194605))) (node (node (lf 51129505521685) (lf 3506557) (lf 828759094768107568) (lf 51129505521685)) (node (lf 9076653869361651925158) (lf 6863008549512073887796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 124803965763596) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056437) (lf 8559955861018387841038) (lf 2056437) (lf 2056437)))) (node (node (node (lf 172037) (lf 8523849841) (lf 8560117993903508357140) (lf 172037)) (node (lf 8486322021408760414342) (lf 1144026464464650316) (lf 891820483728162884) (lf 8486322021408760414342)) (node (lf 1597507) (lf 9298086856935755857978) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 137999447359520) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918828891648401540) (lf 3391789) (lf 8117315074638915878938) (lf 918828891648401540)) (node (lf 130304812884109) (lf 981896874993221660) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893214411) (lf 16107110512) (lf 13893214411) (lf 13893214411)) (node (lf 62129454243913) (lf 1022424880303865918) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14429642899) (lf 3227993) (lf 1044923081460154400) (lf 14429642899)) (node (lf 12550824083) (lf 1135001672419835948) (lf 12550824083) (lf 12550824083)) (node (lf 101553901350691461298454544) (lf 1035947769116541018) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906480301) (lf 8559982881516640485388) (lf 15906480301) (lf 15906480301))) (node (node (lf 12819112087) (lf 1105948) (lf 8560172052492199690288) (lf 12819112087)) (node (lf 833265998702641304) (lf 9298086853637220974644) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691900407449987383320) (lf 124804099981326) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389599349) (lf 7305658328797149446158) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 204817) (lf 3178761) (lf 8560280123490093989908) (lf 204817)) (node (lf 12416524455) (lf 117656804851798) (lf 1044956066809086032) (lf 12416524455)) (node (lf 15369543875) (lf 1144016568390189114) (lf 15369543875) (lf 15369543875)) (node (lf 106389051217826615441096736) (lf 1022438072698765348) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 2214731789) (lf 3408183) (lf 7231979445490303877146) (lf 2214731789)) (node (lf 105015240155307) (lf 981902372551442460) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928820162573) (lf 8486529206778466173004) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 124807858077766) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10805780631) (lf 3375461) (lf 8560136017098110894116) (lf 10805780631)) (node (lf 103916265447573) (lf 113261375242286) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564352197) (lf 9298194966416557129828) (lf 14564352197) (lf 14564352197)) (node (lf 17114718439) (lf 8117315066942334484492) (lf 17114718439) (lf 17114718439))) (node (node (lf 1297089471455625232) (lf 918829990421299246) (lf 846777891324133432) (lf 1297089471455625232)) (node (lf 103916399648939) (lf 112162400469046) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733373595) (lf 1130524462681915412) (lf 121510733373595) (lf 121510733373595)) (node (lf 8121147447) (lf 855762000834707470) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1384593) (lf 3195157) (lf 828744800177422358) (lf 1384593)) (node (lf 11611234467) (lf 139647037456504) (lf 11611234467) (lf 11611234467)) (node (lf 127007486189767) (lf 131955220676686) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876069) (lf 1130506872374657072) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3350935) (lf 6789149504627947126816) (lf 1812127763)) (node (lf 11215841098488869093392) (lf 125352379449372) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1695823) (lf 8855419053356566134862) (lf 1695823) (lf 1695823)) (node (lf 1941707) (lf 127558583386206) (lf 1941707) (lf 1941707))) (node (node (lf 14698111115) (lf 3482023) (lf 8560118003799113007142) (lf 14698111115)) (node (lf 93696104730989123407855654) (lf 8486430111093989425198) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098997070428668052) (lf 1022401787203895308) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1085498367919587504) (lf 8117414146134136815628) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 55528894308389) (lf 981884783251111990) (lf 1044936275599802424) (lf 55528894308389)) (node (lf 68723570860077) (lf 8265105215404137693238) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718491165) (lf 124804636852246) (lf 68725718491165) (lf 68725718491165)) (node (lf 8120901689) (lf 7305604288900155785236) (lf 8120901689) (lf 8120901689))))) (node (node (node (node (lf 1138823) (lf 9335178535360133824700) (lf 8117315071340380995604) (lf 1138823)) (node (lf 56628540203047) (lf 1089656) (lf 1044938474623057980) (lf 56628540203047)) (node (lf 1432213954964701238) (lf 119859250413626) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825364451415) (lf 137999044821018) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 24740957921293) (lf 3277089) (lf 990874387702579222) (lf 24740957921293)) (node (lf 103915460059301) (lf 13825064988) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047094345) (lf 15033368672) (lf 7047094345) (lf 7047094345)) (node (lf 135805324288167) (lf 1130524465097834552) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10268876947) (lf 3457359) (lf 7969849211738563002400) (lf 10268876947)) (node (lf 3959857203) (lf 123156845821996) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434573) (lf 9298185951520720978006) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 6789077436038792790028) (lf 8389501005) (lf 8389501005))) (node (node (lf 33537050976269) (lf 3441023) (lf 7305757426680649449520) (lf 33537050976269)) (node (lf 9076653868811560468630) (lf 113261777895476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 972895731106496662) (lf 1022401787338113038) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056439) (lf 675618015739559950) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1220741) (lf 8523751521) (lf 8117414150532183326740) (lf 1220741)) (node (lf 2751782949) (lf 1035941173053407310) (lf 1044942872669454404) (lf 2751782949)) (node (lf 13624729795) (lf 8855401027962940342330) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 124805307940896) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 9961593089371192508422) (lf 3359023) (lf 8560081968405024210970) (lf 9961593089371192508422)) (node (lf 8707709976289488486540) (lf 112158239719452) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13893198019) (lf 17046683768) (lf 13893198019) (lf 13893198019)) (node (lf 62129454227529) (lf 1130524465500487742) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1253401) (lf 3359067) (lf 8560280130087163756576) (lf 1253401)) (node (lf 33538930286629) (lf 9297969756748374245422) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 9372026973210245202010) (lf 6107586627) (lf 6107586627)) (node (lf 7584211023) (lf 6936696424625011425292) (lf 7584211023) (lf 7584211023))) (node (node (lf 12819062927) (lf 125353386082332) (lf 990888681219424304) (lf 12819062927)) (node (lf 101717040758936) (lf 9298140896832749518900) (lf 101717040758936) (lf 101717040758936)) (node (lf 123709622509769) (lf 1022405086275698708) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389566517) (lf 792711605111881742) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 598041) (lf 3293449) (lf 8117288050842128351254) (lf 598041)) (node (lf 15637749925) (lf 1080987064931844192) (lf 1044956066809102428) (lf 15637749925)) (node (lf 15369609413) (lf 119860458373196) (lf 15369609413) (lf 15369609413)) (node (lf 123709823844512) (lf 1022413883576811558) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 5436088337) (lf 3211577) (lf 8117450182627737239578) (lf 5436088337)) (node (lf 105015240155279) (lf 1008926169741606940) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939107644646129676) (lf 9298239989218691383372) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893027) (lf 124809334456400) (lf 893027) (lf 893027))) (node (node (lf 12416393365) (lf 3408231) (lf 990882084149657636) (lf 12416393365)) (node (lf 134702322458773) (lf 125356003328046) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832836805) (lf 1144039658134372452) (lf 14832836805) (lf 14832836805)) (node (lf 17114718383) (lf 792710505600253964) (lf 17114718383) (lf 17114718383))) (node (node (lf 123156108083344) (lf 1080959577006932014) (lf 855785090578890808) (lf 123156108083344)) (node (lf 105015911276699) (lf 123157516910646) (lf 105015911276699) (lf 105015911276699)) (node (lf 9224362949183415074970) (lf 1022405086409916438) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 7986798679) (lf 972855591146553358) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1646761) (lf 3326229) (lf 7010609507207108591638) (lf 1646761)) (node (lf 12550791339) (lf 11677319196) (lf 12550791339) (lf 12550791339)) (node (lf 127008023044291) (lf 119861129461846) (lf 127008023044291) (lf 127008023044291)) (node (lf 134706081112293) (lf 138000521101360) (lf 134706081112293) (lf 134706081112293))) (node (node (lf 14161191059) (lf 3227973) (lf 792721500716531744) (lf 14161191059)) (node (lf 11216124826914660876304) (lf 1144046255204073500) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232238784527) (lf 8486511193479468286030) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958091) (lf 639588118269378572) (lf 1958091) (lf 1958091))) (node (node (lf 18143888236565) (lf 3473779) (lf 8117423167627042734118) (lf 18143888236565)) (node (lf 105015777091763) (lf 8043744282121173909550) (lf 105015777091763) (lf 105015777091763)) (node (lf 52232775721031) (lf 792710506875322380) (lf 52232775721031) (lf 52232775721031)) (node (lf 132506990739632) (lf 855760901323079692) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 88255274414891845003001860) (lf 12483354682) (lf 855787289602146364) (lf 88255274414891845003001860)) (node (lf 68723570810909) (lf 8265123229802647207990) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977997) (lf 1022407285701640218) (lf 123709890977997) (lf 123709890977997)) (node (lf 1040507) (lf 8559982885914686996500) (lf 1040507) (lf 1040507)))))))
set_option maxRecDepth 524288 in
private def p40309 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25f64c3897d0f2524de4c18936a7932264435c98910d54f1e49b93c5930622729d1d3c52746345a9e2c61f0c4633ea9e1cc2b082e2f929e0c96311d94efe49288639316218a9dec13b07354eee0b293b981da02029dbc8a510b14ed693c88d6a76716dc42ec06310ba24e29d8c0630a724ea69d4885aa75f12740a886510b6e4eb629c93ab926e4ea64c18926a74f013c17848a79306229a9d2c1670101251e3ed861f0a76173c4a3895511de268c1e586e710514e8e3108cf0a7430c149cfc75505d94e761e588f10ba915ee12381fa8ae715cc3cd857aa687201c3af934291e323c447c8948a737201c3f2875710594c664049318a62f201498b492f930e24ba931c54524c524864aa8920a563200c0b685ed25614e6647c88f091b7236c4b1c97712c54c86377932111d94e5e952898ca72b1bd4378843124c94e4e29d86110b994e3e405938e9233266c48c53258cd64c929c8c4690d294e3e1f1879d10314e363938818a53f17cc39180a3253d4e2e0c281971fe94e2613083c0a70f12dc2755385895602029c1c4bb0a8a180c2ef488d931222329c0c89f26ff2174031537d913a23864c188e0a6f7097c36c5379895a020249dc93b11cb253c47253778a76162a9bac5b926bd4dce35086d690ab215445a53718e521dd29b7c7550ef54db64b786eea6d71d4441553698c02206c3cd85d8a66b202c3d88335066e4cd42f0498f8aa200ca427c84f131d4d9e0518f8ea6cb0cbc428536384fe1c329b0c0c90a294d7e2a185a0927f266c49f535d8ea61dd29adc7511061254e3a992d890a7214c4a9531f90160cbc98f535990160cbc21183e4a6a3202c9a853578a8e15240195355901610ac419535381860c3a18ac263061d0c4618a807706214d462158830a69f202c215882ea69b1fbc09d839e8b4b1fbc1cf459f8b4a1e8c2cf52fd82fe4bf29a5c7530e194d2626184bf00651a663358698a68f12dc99753458fce20aa9a1c429105910be217882ca68319c433a8234a67f137498a890f0f1a25a642a89690ddd25ae37782d312d62644460533d90224cee377898d133625a299cc853128d25064c88940a66f131c99a417b812e05ec99ac4c5006512f625e84b900654a8e95189408887025c221810900654cce994899ea66319cc33a8032922b25dc48a52878c164a1a997c73725b14cb633886f70f921a22995c66f0f861cb434448e9819209fc21382ec90a31fbc09d83988a0319ac47488ed109e2144460895f12de0b5434c85010ddd230e4619329930e2582993c26905ea0b4a1ddc3bb0ddd4c962348698a61720a498582d2a6471bbc4a2932192ee25ba98fc42307c54a5e94b8828a63b09c419183cea637152c3f7813b0b4d4c663e28605102d4c5e30487c5102d4c562e684dd262724fc4cd890ea623059c1e0530f8ee61db48e5530d927e266c4c648c592ee2312985c8c512ee2682984c2330eb608da983c05304661d6c95d485d92ea2172982c43b09094c0e020825303ca08521b5c385076d0d861b0879d06d54c0607681dea5ff014c12a82d9046502be01e82ab015d4bf60a480f50226074c97dc8771316226a97cc54b0bb54bde07f80fd0f654bd619483e2a5e71d5405b80af0e520244140870ca5e30c9c1cc52698fda49a2977c7a50f621672976c03f02be0202964c6a1094e4b22975c7cb06c94ba60f28212a5cf0d941b087cb04be1b5a972c7cd06c94b8e02a843f096e120a970c05304ea09dc11a52dd8cde19cc230512b84aa094c15d5127a5ba44ac24b9136a24b4494248848f224d4496896849722494b7e71984911c694b7624f849b224d4b6e25184eaa5b3202c13c870ca5af1d6425b870ca593014c96452d580a6095c04052d381f60492968c24d07554b3e07d815f02494b3640492bd016209d439b92cb89761c32464c8c905ed4b2611b8031090d4b1e02a84a701014b163b78773226d4b0e33888070fca1eca960c0fb06b2049295fd2bd01621cdc15d52bd807a02ba464c8c9114b262c45252b780a64ada95dc25300a6079411b52b985b24ad295bc237003a020295ac05304aa08e2000c011000e0004031846b10ae241e4c48906a5671ff437085d1079224fc3c38855131a2042370c7fd11ce23bc42a8853131a251c2e785d10f0a1b844085295900612cc0b6929510aa239c49f92b1879a1e442e95295911e243c94a81a8a55f201439687c310314ab69568811131a21544738979078e1bac3c952ad8dbe1b8c3c983c712fa261c47552ab8a8a17f4941c80925054aa614a86ed09bd4a9e0b98177006549ce2a5880924e617842628484a54b266c47352a3909e2672950c0c903954a7e28e84b109b949ae93585e0a53b11ec019529b81920bb214ac72305294a6610782bca52f49ec1e552958caa1372949c13b0b414a461948368a51f071416f81c28d0f19bc343528d910a260c437528b8fde1eca944c1ef05e60a42943c73310394a16404854b250713042ec5281901249ca93fc20f24fb19bc22f868ea4f7267493cc99111d10a560518294a4ef0c7c1e3527590d626244915273898249c62a585e0877726444b543b9877601ec1dc526f86460f32936c32f066a08da935c5510aa600ca934c6710eb608c43555267887e122a932c7e91065498e30285d8a4c3185c25884690a091b4e03a807b06311b46368807f0da5) (ReplayFast.packedGroup 6 0x200c8004985809234624c1c66b27d9260602993e492ff09849dc49798ffe50224bbc801272515ee01c857a86d705641b549758e824c9a4b9c415263925b60af92c08797200c1e5467b8cd219ea089c03702251a56335869483fb00e40fe41ff807207fa0fdc03903f5113e01d844e889b00ec226445180761142054c0350151029601a80a4814f00d4053412d809204b2095c049025504c60248130825f01240974129809204a208bc037022d02f602380bc817f011c05f40c1808e0302111c04b044508860258220823700dc08d44538076114a100c039040108960258224823300dc08c4115806e04524aec80324dd11b6026846c88df0134237446b809a11aa238c04d08e11a5e3358696916f264445b489193222242488c991122125564cd896c9253266c4ae490192ea2402458c975116122a64ba88a890cf25d443348cd92ea2332438c97510e1242e4ba8928921325d448540179306005a47fc98311fd22be4c188ae910b260c4424879930621e247cc9831211225e47c889692632554498489592aa22524b3c97726d925464c3898491a7261c46948f791ee25424a5c8f71295241647b8904929f23dc4b3493d91ee24f2495c8f71255243647b890c91eb253c47a48cf929e233a459c94f116522ae4a788aa9097262c42548fd931623f2424c989109123ce4c488f2915b2624456479393021e4a4b8c97f0f2525b64bc87928ddf25cc377486192e21bba42fc96d0ddd018e430806290b3217c031485790b2018a426c85700c5005e42680169097212c00b529788321d2c3ff816d04e24a5a1e3c803078d0f3e40183ce8793200c1e443cd90060f32408c7fd102120a63ff88288ba320042e845d5900217522e6c8010b99173e40085ce8ba720042e9467d8cd219f2a17c055285d50863959420905b201c41653f78ce24fdaa21c72928194e8613a93a0a6b7201c9ad538d900a4e329b5c80726d54d164039344a60f094c983530980a64c22057c0eb015d4c1602a930491d31d844745287900a4a1a938c80924e14be640492f8a5eb202c97a52e984a64ba2967c03f259d4b2612c92c8a5a700fc969423380a608ca11ac053046908de02982368477014c11d448780aa121a245c0550915121602a848489070154241448980aa1222933c05524cd20be403882e9063201c418482b900e20aa419c8071065499640392648473014c11c42138082084a936c05324d9177640485dc8bb720242ed43eb90160faa2f0c8090bc1176640485d88bbf20242ef52639012498a40dc805103502d601e80b4816300f405841ed8cea07b2222c6730889049601f81248197013c06546ab8ce21aaa09ec051027902ce01e80b2816f00f405b46898cde1a22346c66f0d191aa633886a88d4f19c435346a58ce21a92108c041042108660208218842b010410a42178082085a230c04308c10f8e40583e287cb202c1f243e790160f9a1f4c80b07d11a2e337868a8d1f19bc347481f900a207a40ec805103920664028818902f201440b54298ffa50a29c1c809270548960209224a683014c9a052dd80864b72424c849002d50fe070943ea883249c29c543f89224f9aa1eccb916ce0bd4594543b890e19cc22087b2a8731c1414282830f66153e2a6854f006550de382870301324cc2a1ad16723220dcc8355433805e009c26454318e861a5aa17c43f090950b6027805305d50a4638e81f9052150ae1978423269950a640087ff1a89509e02a859ea84b19d4382821505795086186940c9a03508468054238e961d0c5c853cd8056130c9e654218c36185467d4d019a021884699541f8986031c04c541d82ca077aa0dc17f03263ccaa0cc167076d505e3a99415896e1452915ccb308d23222912c069004608527d2cfd7245613f49124f9580a2014c1cf4f039f4a3e540c38f0291cf19ac3a387e1043e1a5a42ac85511cd230e46182d2917725dc45d5413830e37eaa08c4691dad49de8529003030e3cea851c7530a2d400613892769e73428c79c81872001503e3a78774a81b1d4c3bd540b884a20b2a04c53b0c3e173a48fc977123d501e4b78f3f030e42a24b7c17f03263cb2267c58f0f65133638d87c10cd2200c138831f078e239c476899b12ee255c4b7867b0dde133c2668d8ca80b0ce43d95403900609c420a83c692b7196498049598692256c4bb88d4917325644c388b8a8031c043bd53ff918a23b29fec40d058122fe4cd88bea7f707e472553f9847e39c29ebd3d700c545ce0368071061d20b63a8882ca2830104021914122ee19e48b953f78e9e1a9a4b0c961130e24729fac32f072d4fce4bb895aa7e318f472053ef88323aea9f6c7430d294fae4948975113d216e4c1885b00c54fa649581d111ee22829f3c53727534ea403153b780c64edc0fd53e585b208d29f1c9331103262444053e188d231929efc96312894f7644e81d6a773058c9dc497b932225ec3c953dba7b62c4c1f98b0aa7b70fdc1fe8b9aa78b07449e28884a7b324d443bc98b10ed4f1e9e381d8a7af218c42c53d5913a076268cc0f30255340e4038d1919e7340c30886130c2a33ca681d3d51a06187468d53d58c3e18846734d199012201c68c8d3527a733d43118d0e9a33202440393d119fb346430b8cfca7a3186430d8ce4a79f328c646861f19014f36243851891b3261c46c53cb8f82)) (q (ReplayFast.packedGroup 6 0x1c9436b55dd8f961a3aaedc90d1115145e21c844c8a23144428b42f990b2233c17c4869889a241443455d98db2575e03d85c6abab01d42e3553380f654caae9c12900260882436c08910da55b2ae8c16303bd573e0d9882ea8ab12eca2a55cd83721452ae5c75d282957263ca87a30ae9571e3af84331061571637886ff09e1570e39b94fcab83241443f55bf82ca171a692c6af1a4956f612d82c0ab7703b418b807b03bd56e6074941cab6f125442d55b580fe0c5aad9c7e9105d56c63f6875b04621a9a1cec7350f8e207a1cac39d0f4a0e52ad7c2652a2556b60a680f30b0604b2ad5c5570aca1ecaad4c107011a0f640be497192c625c2ad3c333065a0ef2ad2c1070f65568e079811483cf079c10a435f84be00b497b835f2b431a0c10a559f8226567600680a4ab371a7436b4381871a0e043d9486d90da02a24a6c8711299566604680b0ab2f021405f80a710db218c4365595906a20f46505593822654f409555918fce20caac7c8431981563663c8c73107a31f2ac5c7af0f420e6aac4c4c10bc14a762a7955f0b3a04dc94e558784b60852ac2d3492a75560e12e8212ab0317ac2f78ab8aaff07840ff82230cee1a4436b538580864e12abec49d0ca2037c9f3557b819210d2abcc54b0b4155de3ea85ab0c221622abac7cd26ae15daab9c0f7025155c606980d121fd55be0af8357078155b604480bea367037c06a8faa8a6b127424b91b28a5f14bc02d8534aad71274772556982be0da2ab3ced31cd61a4c77755659dc616046f75563870a55860ac83beaabf153c2d0555d8f4a556e3d885a0a723128c9c8555984260da2aabc1e103f555561538212aaa70fd45435551aaa20fbc1f88a7aaaa32c4c1fd8a96aa9f05b4a23554d85be039c187554b87fe29eaaa4c8391971550e13c95432a55551e405832f2515551613c83e6aa871e741f45541814606b2a98c32f2a6154fe07480b6aa7b21dc441553b8eb21c32a9cc0e3016d54de3a588289a331f1c202832910321be41f449198a3a4a7c68c8919121d54d6125937eaa6701d418b5531884209fc1f5552f8966137aa96c669272554ae39a8407103154a6118839eaa4f036c29c9525a77e02a2a91c20f06cd54863f484251065547e38083eaaa3b1cd440c551b865e1ecaa8cc7cd0f654c2e3a5930aaa2f028c26f55158eb21fac24086a4aa2712b436d551183f21f0433e550f863a25f2a86c6ed079d542e1f98986aa131f1c40c442f8fd21d7c21755078fa625f2a82c6e31021540e13a82beaa0309d417654ff8f961ecaa7ec2750e1953ee0fc8348a9f3083c1b454f784b60c5aa7ac4b50e9a1422a79c3d90f6553c64218cb6a9df4d2438654ed919623841d9546b8f9651aaa67c3f902da533aa1cd43907d1531e41788310f4a531aa75c7eb0f6553a63e58686a9b71efc39094daa9cf1ab447354e5811600ca5c7c74b171d538e0b68946a9231efca48530d8e3e4c32a70c32907d1537e1078688a9bb1f8410f88e711b7236c1bb54db87fa20426b5c32907c9354641c88431ad535366a68843106a35426a6cd6b107235329c9c74d2725536614283e6a4ff1f2493f54d792aa26329c0d381039d535642d886ea9a710ec2bb54d186460f22a67c6e10791533607484eea997095c11c54c98d5a1a22a63c70107c5531603c8460a98716e4a60c5430ae952fe0b183bea97b11542b854bb86520d92159c2b30e1952e63d9831b079152de10794b58e621a3aa59c26d079552c613c83e2a95f0ca43d954ada75214caa55c27925e952a6141828526ad529e04792bca94b081415d540b8976502aa51c5ed0ba1528644a81a8a93f498c37b9318a93b1f943ab882a867300a419c549b83ce0842a4cc60b28b9525e3ab87e50d561a9412c86daa92b150c2b8549387da2062a48c3ff1021523e226890500c5523639687c3102d522e3dc867aa913181c275548784fe0bc2a42d3390f2551863969460a90709741df533d89624cf2a40c02f090951fe13286d8a8fb09841db547b90b222cc110547985da0bbc13e8236a8ef16244978942a8eb057c092547384fe0f8aa38d30d0ba151be97b8124a8db216446782fca3ef1fdc3f991f6a4bb49748f8546b841e0d8aa34c6070cc94c369868810a8cf04b4a32c8811099518e3e48686a8c31f0c343545f88be150c2dc87c90ae151763998816a8b71bdc40b5459896e143aa2bc5e5096625daa2ac60328a715142ec54518ebe4d12a27c75f1061513639787c908be1a1aa25c51d1a31511e1389446a8931cb498b544787f220449cb83caa88b247c4a2543f8e662062a18c75d26895096399860d102d49763fa925ca83714ec2f584b30b99502e2ff85d8a8131bfc415533d8ffa09c41fc933ca7db12d42e653e590b2233c17f53cd8a9617629dcc71910214ebe13186d8a73b1d74415491d923a24bc2c4539384d2259a288c6ff0a214e4621d8486a6db0eec4af45018e9a140299fc801267d4a562f69294a6d30134a1f532790064e72985c7ff26154c564009314a55b1ff4956531d8cde5092979c01f27994ac625992b0928f200c4a352cd807a4bca935c80924d54b0601e92cca57f00f495f527381be4eba937c7df272149864049368a00301549394d198e8a49824cdc66b286126463f792929317201ca05442f900e10ba4c4c197283525be0ca896e930f) (q (ReplayFast.packedGroup 6 0x1024b4d8d4b2cf22bf472196a92cfe2e9257ec66f0ce219d457e967103be01f403d815d042a1b5cb498ba4acf35a6c6e5866f0ce2326c3588c989a971334b4d8dcb08121bec33786710e6a59e4b618e432d82351c35e87751a955b062668735081259e46e596c31c865a6cb6056c38cde19c413286d700fa0f02b60c6fb0cde35243f9966d262238e2b40c66f0cea5a02b5fc66f0ce22ba43588ae6ad133a743fc8ee89c1b35246a386bd1a95352635886b51a911336266969b1b96102437d866f0ce21cd45528a0d1422326464d86b12cee38346cc82ab0eee5a1464e4e0d832606046ed8e210ac64b3cb5744cdad36101c20483ed0f421bec381866f0ce21cd435686d12d121b5c255877b05560c1427784cd1066104c64c8ba5193630846308e0d16b91336337867119322e9464d8c21194631845ae874308321332b44c73504c619c433796890da15af601380b0ad7738146ff83431b795ae633c8e30ad6f050c09556b59202221ab58c04d009237aab57d6b10fe61fd474c569b9b96102437d866f0ce21cd4b4d967915fa59c4a0e81df00fa01ec36b87752d5e5ac675287f71ddd5abe33896af108e32bab57c66f0d621ad4653569b9b9619bc33887352d325ad4368969b1c86211cb58569b8ce219bc36896af2d355ad637d866f0ce21dd43bd830b2d6712b436b56afad5e19bc33896b1995e1ac46534af58cde19c457c86b115e95abe33786710d6a1af465256ad81861452b55d6ab0ca2192c77456ab9dbe191c76d56a98cde19d4b53c25f04295a76b4e8e30ad3326c4b4c56a582da5a8e30896a18a76173ab4fc30d0ef54b76a1292dcad3b1954762569b8caa3b92b4cce350c9e38e217cc2c905f126c632986551db526be4d789b10101372e6e58aac9c1b1d1c2664dcb993e1e8437d8dcb196e20fc7064dcb993e101c20487351b9559b618582650eed372e1f687a10df630a4b368dcb1c1b20ac65f4dcb975a19c465883ed0fb21d0c6e584131c1a20a44ce9279130e2d9418296889c1b1c0c3d686150bc2324a6e5c6fb1b961dec155830516ca10647178e0d0302361a6e5ca1f0f421bec3d7866f0ce259e4b3881df00fa01ec0ab815d0dae0e643bb8be30556105c6c38e0d030e372ab36cc29143e288c3388cb12cda32fc3ec9699036606c4a0893a119262d9430a9296ad3330a450f8a232d325a6ca088c92ad37185471f56998ce232c43ec8a1f14461bec320941119264a5cb418b64ad2f0dcc6ef5675807e59d2b4ac7a10f5e19c433a8399073610b411a56939cba376c1a18ea495fb01b403781de95f719bc3388af795ee2bf43578afa8dab19bc338806b00d21b52b48cef51c8606140cb96771c42376c03392d2ad1f5a346c881931ba95a360cb819b1ae54c7638282bd263a01dc03d825f03be390ab45cae90d5e2baab3cd67902c601b40ef56779dea0614b3b56898df61deab43c85b27b95a1677287731d1150460bb8173266129763d086fb0e061eb43388051009e015452e85a70a32293ca088a3cad070c143bd568184ba08529e9c82119e64f4ab3fce291c460d0c6df567d9dae3bac2c18df6acf706fc28c5679ace25742190c3050eed043e087832106954da627e9368acef388477a81970336376c6cc967581f659ce0469330ace301dc07680e9263959be3cc8816acdb1e8437d882aacd725249cc83c8acd312d42e854118c465042b33c7c3103d537e3ae9264988f1f2ca6f4c3d8c3e185461e4c3b987618646235373894e4dcab32c85d0b5d598e37886f905d959863988686acbf056c2ca813ca6e709649b9565d8b32166c3d9565b84ae08dab2cc1e5042150963e29424acaf03ac95e565585a2459aabbc53b2aed594e19a828307c559460ae8124ac9f1a3c12f868696d714ac2928b6aac9b1cdc160564b82c24b4ab24c0eb09dd591e07484f0ac8b014402781caac8305e499a9640a4d749ac1f45643897617fc2ee564182f249ac1f553358f624cd2935c70b05060a14935563f81da5072b1ec6710fd64c32b1dc57709ca15d2b1cc7272a331014a84530d8a8654623bfd41b0bd64c323bec77f0de21df2937c66b24dd58de3b68504ac6b1d749aa5633ab7e01e4a0e56318fce20ba99ac5e1098e4cd2b17c4810fd616729eac85b27a94b5e33892d6aa37202ca8d527d8f9249f2b16c235072d58ae12d830eac530c9c3f78398ac4f0cbc1f1540f8d8e503a2e0c1db0b82198ab12c7512689588e4b488b4ac43097c10c561f863a2552b0ec91f0a09586e40387e92c330c9c3d9561784da0f1ab0ac6ad2899584e3f687b2ac230794119527f8e6e49fab07c7a506c558363d283e8ac171a142bb56098982514aa6fc73129bd581e218813caa77063cacb52e3890e120c971953aac0b04f4b01c10502061ecab00c4b70ec2570aaffc90d10e523e606a80a710ca23e427e846aabfb57c442644f581e6045a276c6f10dfe13ba274c4f50dee13b2271c4e909c61c32afdc0df27d214c2afcc1130756239443e55c1891e10e408a95c1089957de4558902a6f309949bc55f58e621a22af9c0df27a957c64408128abdf00d406d884cabdb1a742c98486abd7035c01a804901e6215c43b95e6abd31be438584f0a6f3008c00e816726f1579e0c98114abcb03d40bf8114a78f018402e8059278e16baaf1c4ad0dae1a3caf0c6d92bbf) (ReplayFast.packedGroup 6 0x3cc85c974520d606ec7de4437913e242c44d88fd092e1344afd844d2ebe13dc21b8483233d23fe4fb90fd149618b406688ff01c63d648d0819b09aa074444d8863014e0034b8b90230ace467424b886311fa5d8247fc0cd13ee43f43168fbd234213fc51b81972046159c8ce849709a214c4493892311fe21ac2268011017d28de52589f721fa18b40e88899146e21ac26880bf233a00342b39717204528de52589f721fa18b451b80bf001a5c5cafd9023092e159c8ce4a4b93ee43f42dc85c51cea39dc0a4814f0286408c8c8906b0ab215a407c9762946f21cc435892b113214c402f81d093ef170c2dc85c50cb228dc0ee91912342469c8d2973714965d944fb836d256e06dc0dc81b320d63ef485c814501ee13fc06a812926f34a34ab652b7a34e466c41392b72172172cad98c96a56f06bc1ca805304b200641ad808102fa531c5174a4ba342469c8d28545255651542ed959903623d647de84d509fe316a4fbd1a72322292c4fb97649497172c85c81b3035e466c835837117ca17bc54649f7a3222f744fb81b7027a466c1ad836f04b2459a4fbd06b286a09640938a4b286a27e44fb80809497014c95b86a10102467c2c38a4a946f4de48358659234a5cdc51b82652eca06bcaacc5450bb528de9bc906b00a246848d38659234a170c2e28e751cee558cb9783c1077e466c7ac8327071a209c26a95ab105e13a451b81dd01014de68d08659234a170c2e28e751cee5dac132937928fe56bc33b87c92ece0efc19d83270fda56ac3d9919d0ab2125c268845320462414079814110fe045a9bcc5c50b72170c32c976b04ca46848d38e751cee5d9c1df95e10e9e1fb4aac877b00624de411786f701ca1aac28a8482abc30994af0940d0912467c27d858718dd556619387cd0e9e1b1c3f6877b0f661cac2ac9558aed746848d4876d0efa469c8d2973703ba5d942a285d928aa176c37f959903663d648cd883109aa209c6705765a34246a43b6877d2eca32e2bb4c75d10615d968d091a90eda1df4bb285ef15555d9e13283c0aecb46848d4877d0eda3242bb1c38102795d8626c819b089a004405355b7809a56da1adc01b0042020200cc019003e02021a7c35b069e1ecabafc49109f614c2acfc8632b3d5d7626c80a6aeb701d403c85430b8d5d660249380aeaf10f4230575592f6257c34c5753809a10e4a47575184ca1b5aba7c7590d4d5d361ab9474abcb0524af252cf86ae4b3aba5c08f01221c32ba4c03703b2226c44e887710b6002408a493b8b6e24ec1d957478d0a1182ba2c4ff017d5d0e06f80d51f5959661299658ae8313f405f438f871e4bfab9fc2c901795bbe01b96eeae7b00dc0a6849d2ddd5cee21c869308d95ce604284d301515a7e395969eae6f1824b9ac7c510355cce07192bcae63150c2d3572f807a03a40405525892e035426980852a4a14cab96c75d10650e76204839cae571c949ae567b8eba59ec41857298a1614343865727891a01e447d8517099602c2b92c58302555bde07a834302250a5e12196f6851f0a3c3718296ae471a0c98155358072051c02484a12a695c860a180f7278a04a29ecc11527b216bab8fc24906e20eaab8ec23f03c207fab8dd53d02290016484937f000a11aab8cc0dd2d0d5c5e0cb971583a24bec08a5713807612649bf5711811202f24b7c96f1e0a060c78844cd8e6a1e642668818addb5bb40cc81831aed5c3e15d82c101d602c2b86c5831bf15a2e049933095cf5a2c573570b9c2e19447095673adba59cab80c7052e015c2602880532b155c16b828c20ae0f013c03282f1062d5c1620b8bdeadcf5b9c7248e8d068a371ab81c0d11b615c061609587057d5bfe3b88e3497671a4c5d956fd82825bee0798128adf31e843d781b9036a0e7ab7bc36f0755329635a8ca4adc71abc66e53f9adc63b3c24b8ee49c8b39149fc8e5cadeb0d14aab56f382a205246e956f1871208dab77d37f10f60452b76ce0903023612b75c0d72dd3021c05255878cde19d4ac34d2581c2034c6d84d1d8cde19c46948d251a395b9eb738dc9067e3702b73c3410686392aab4c3b92ad20efa722c24b048a3912b72c03b00723932b71c49f09363b129dbc1e1276d5b86b708195030636f2b70cdc902fe3822b5fc0d701be3632576d6bf15d9567e43b959e95772af43588abaadbf00dc01d8dccada35b446c281931b915b460ca96d0adbb007c03280b0adb72bd471056d985765b5e1ac9680adab3b943288eeeada7022c06556d1833235ca17cc77105f1397e72f8e89048239c272fc24f048a397ab67cdd30ca23742b66c88702555b2e718817f1c1d5b2671a817f1c255b1e4b388ed07995b1603b807507815b0e1648db8ad8301f403f83c0ad371dc47415679832e37ca57ac66f15e959c60a181491be22f346e954ad8792069c44a88eea63b04ac9f185ae95f71abc6584af595f62bd435e8aa695e71ad435e8af29b9724e42db4d4ba5a6019cb3a4bcd82aa2f325ffc86b01792f3607c8124899b133457ec735262d2a4627d94ac899b102433786710e6a372cb4d84cd1a9659e457e8e291c862a4436b84ad0fee38e2548c4cd2cf21cd4204969b1a962bf47218e29080e1e843d7806900e201dc03d825904c6389498e96712cea04946fd802701f202c46ef839b27060dcc5ff8bcd02da2a42b38c4cd0e6a)))) (q (q (ReplayFast.packedGroup 6 0x459c030805d047a03c40168e751cee0d7c34f823706da04b4443890908d61a8e27d91a68d3b057c8c88251235209248a2824322ce0e34835806100ba016411e80f1005a00bc73a8e770d3a03ec07f835f21721e5434f86a3046e0b141b687ef0dae121c33b8685233e467421c81291106221c47e8871089e5c442658fbd13f2582e7ac84d32341568621c95ad2d6a1142a0cc1652e5d1a760af869d065a4b9234ec021003600b401393572046057c8c88251235209248a2824322ce08f473a8e7704220854ad086810d0a15dc2bc84370d3a0afca0c823706661ecc3f7838b2baa1a6aa0cc43702be4644124914504a246a4342919d0cee008400d802d004e4d5c121916700c239d473b86910d421a7c8cf87b30872041c22890b911f62414483887f08de57942be95bf21f91a8e0168233046a0cccb09469d805a4b8413a869f04660ccc3d9469b8542138c058438b8d3608d43aa86d882bf057c8d4824b228a00b411e869d04220854398838b048a459c1198275057e513401383bd00ea02c234ec23d071600b40af91a9048a459c11b824b228a008400d802726ae018402e80f11cea39dc19d832d02420d3cb1e90230d46045c8cf887510f6240434e91a302ce10dc2e38079095246748d08439089a132cbb297728d3b22041c6906b00ba03c4b92415f8042006c016802726ae0e2c11e802f1cea39dc0af90232f1a467c2538d1f22ce08fc8a294190f9a0d3c34e95ed2c161b5aa0cd419042a5684b05415f8242057abc6d78d06760e2c1dc578d821a0e2c1c6906b00ba08f4078811710ea2204bc6919d2b4e5c948d155a7895639dc0b397910aca5064ad383692c7a1a1436b578d81e2017408b887b12020e2c1c6906b00c208f473b843929fe11448d1867702ce5e4425694190dae569cb1e54ff8b06018402e84f510ea21ec43f8907120224f4bca85ae9a531db4694415f82be0ef268fc6a1046d19feab0906a8ad7059c1df438b804e008400d802d005e39d473b83332f1a451411f824b22ce46a41c5856b0d42129c24297930a9e1ecc9b9947f0cfe50322b5d19f2f1a451411f91670716092c8d4833306da0e34835806100ba08f407880270042006c0168e751cee15ac0b384ad2f2215f42a7812d0f66221c2b28909233a10e423786910dae53fcbb3456ba33e5e348a2823f22ce0e2c199836d071a41ac030805d01e2009c010801b005a39d473b91a30b0604b44418887111621dc47e8909127a4d5c2d787b30b461f243e29795233a15bc2b59023234a045c08a81f70bea347abcac061087211ac226851d23415e361b6838d20d60174078802f2f1a1fb41c587ef22ce09148d4979123465e4c8cf8583025a220c43b88fd2f2a0cec1ac811720455e56030823d005a085433b8685233a10e42285793894e121abc8c167095a5e3e21b85c6af1b0ccc11e802d1cea39dc2a4834f0f661f2410a578b8422598410a57898eda14e2bbec1871eb203a4bbdc4e501615c8e09695618b02469a1c6c23d1cea39dcab0972323220e241c69167048a08fc8d4977122895c8eab0977b1cea39dc121824904a2459c8a291a907265df2ab0c23d2e4646440ac9561076d5e1e2268f592f0b132cbc1c0e901615c8e11e802d1cea39dc121824904a2459c8a291a9046e1a7cb0187cd2e455e062bf91a6aeff05fc87e577dae46580abbdc0f92ac2040c972577782264bec0e75561aac246a4bbb823d1cea39dcbbd83890fda459cbb8823f22895dee0ac823d077d558eab18fbcaef303a495e5561847a0914128916723220e24ab05777847a00b4bbb91a9048a09448b396f123215dde19d80f92046018402e823d01e2009c73a8e772ef2580c3e597770dad5de607c8103047a1e541b28159071a0efabbbc079094e12ac8cf91a1233a045c43d89010a2e5dd626584d32ee702c47ac5771820a00b4b01834f2b4153fe19394fe8c53035427f86310b9602fc4a68628aedf036c26980a693ef05244fb576d8fce5cb2bb5c49108d54f160a193c502555d9626a84d3234a5d8e2af919caec3239444456fb82825c6cb7d57178eee1bdc28c55e189520202ad7c085019e02faab1c2e323354ade32a81d0886f10dc8d34ab590ee292e44d81d893ef03ccb8b4437949627dc87e85b90b8a18b421b91a50ac6157c2fe8607204646848ce80df092e2ad47ac92b720d6558c85c817f01ea5c52ab1c08d020202d409e817d04f24c7a95bd0fd01e65c540bf90b92b3203cc024803721fa01dc95b81170676075c44c889d1102216cb7d836d07460ef48c852b790ee226c0eb49f9811627e255ac49709a6064c55b95fb0c3a2ad24fcc0e3016110de4fb90fd086e0e1e06f91a086ff0e1c1bf87b291ff109cb69443791fe27dc87e8a4b0c5a10dc0e848ff91fe178c4fb90fd0b8616e42e2819b030a065c7ac90b9204600f4acc80fb011a159c9699455257a05f439b832904f24e1c98f83e3257e04f4213835904165844a1a808113f227d221bc8ff0bc616e44fb90fd1496170c2e28899110210dc0cd8185032e3d6485c9023007a566407d808d0ace4b4ca2a92bd02fa1cdc1948279270e4c7c1f192bf027a109c1ac820b2c2241aca1a8081025e27e64fc861d13e510de21b91a0946f097c9634437913621dc44c886b0b7227dc87e8a4b0b8618b421b919d0ace408c08a95e5001a) (q (ReplayFast.packedGroup 6 0x46821c3c0f100c20b0eb9e91a08273012409c906a8403059cbb3415f895a506204fc34f228a408c0af846f20d6027c87e817f0326065c85c8f59234a0424083820123460e1c1618141009200dc03080f126fe21ec443811702520cec1a1836d07724642100d0fd0282012401b806101e2009c2af919d0402467c24783a3016201d4066937f086e221c2e385358afa5ada1d1c48f09960e1cba942019cea39dc01795ed0ac21eca04fd02302be11bc8358141069e451401b80611cea39dc29a90b90212041c49a8f590342469404f835b019a468410091a30cb2171c2b097650abe1ecc8ce8593092e5d4c8cf4201a34203340a08049006e0184078849d26fe21ec08b833b06865b148c8409fa0460d3c0af846f20d624d47ac81410092451401b806101e205940b191a323220d0c08b887b1152027c10095570cee459c1d19373233d027e030809f26fe0b0e24e91a085730ae437c82c2926b05048a2806101e2009c010802d2e5e03a495e816502c64afc14491a3232209d41a1811710ea21ec44088a92aae459c11992e106da1a84ad6919e8a6b11bc835814100c2009c010818703163d648d2972f01d24af4058977d02ca058c14484cb234246748c88535068613d443d88a9120207ec00a844c88df008408090b902fe061c87e8f5902ae5cba0afc079091a129c25684ab233e46848d1919d029a057c835810106be5dfc85c415f895a468c0a684a7233e1234078838d02bd0d7e01b8061004e040485c81871eb206d40588fbd09964b9a1a7d023006e01840138021069e41ac08090b906be11bc87e815725c624d40c3818b1eb24694b9780e9036a02c4bbe84a71f7a132c8d0919d233e4b9e06a9752926b408c1a7906b25c604e423790fd02ae0d7c03080f1004e006c49a96ef233a0334963919f2342570406d84cb2ee54b8e73a8e77029a052c8d191912ee224162cb9790827300b4017804d009624148cf91670272129c3508486926b0d3c835846f21fa055c1af902300c203c40108e751cee566c9c2919f019a0134b77446f88de4682482c04d0096467c68f916688df0d3c83581012172408c06f869d2346056c256846e8d3b037c0bf814901e21944b8a446fa0460d3c8358101217205fc0a4835f00c203c421b96ef0b8e01342ca919e86bf39d473b846f233e566c340919c869f39d473b835f233e566c8ce834f0d03125c8d0434f9cee39d41af919f2b36467425390230282012401b8061004200b401786812bda241403a80cd109a216c4408865069e1a0c87e972f01ca3d648d08fbd2e720a241088213065a4baa1a7c0270042006c0168e751cee1a74bc8836d0a9e0d3c1de49058282012401b806100364b1c47d888729fe4dfa47dc16521fa059c341c0f1024e5adc094857d06da4b24a1a46819cee39d41af919f2b3646742539023005a468c97386770d060844ad391912d6a1a0433b84a70282012401b806101e2009c0178e751cee582c22988fb11fa2414440893510ae21fc27a9723054202c4971857d025a0e942d95723ac263d62b05c027099602c4b0556b58282012401b806101e20084066884d00c64dfc440893d120a21ec22984f52e4e43f48d081290ca20e942db55a78cee0504024803700c2569c42680631102241422984cb2d6a01d4b91572780ea5cbcb055723828203c4094836d07795ad60a08061004e006c96380b102c63d64af590fc8d074b9c3418677204639dc73a835f233e566c8ce8141009200dc030802700360cec196820f09ea0d9443d890126fe114c06684cb258e02cc0b18f5901ae43f2973c35f233e129c81181410092049c01b806101e200b410a833b065a13d443a887b11024dfcad392e70d4250d4b9155a78036033496381630d3d55d60138021003600b4aba559b894e009c010801b005a1a149ab8215065a1f34acd87b286bf408c0a08049006e018407880270042006c016802f08de0d7c8d195a7233a12ac342974726ae085419d87cd022e58ec43d8f5926fe584e06d91a0ab4f0504078802d08720e8c27a833b042a19dc228838d11f50e8e0788875071b2204b92435f88de0d7c811802d095a0e348ce95632b4e0e8c10a556386da049c010801b005a0334040816702ca4644a1a90fd06e208cc0689562ab4f19dc21c8141009200dc0308063120a1142237c493091e468c1c6919c86bf408c0a0803706be468c1c6919d08de56862c391a688df568434e9191087212b4024806101e2008400d802d025a11bc44488870d222394484937f08d6033427b808102ca43f406b80d11eb23ef4b698bdb07560ec4217833b1916085441a92af24555686256804900c203c4010801b0afa04b4443937f019a0204a7fc1650d3f0e1c87e469d895a012403080f102ce0d6cbc880cd0afa519a237c12d2bb611ba1d1c32d095a39dc3e683652f2258f436b438d895a00b473a8e770d0a085419695ab25ca569c3f686d686bf0504078802d2b5a220c43b835f233a1a1410a833b022d0d7ead6888310ee0504ad084f50cee0cec10a415f828201240308027095646848ce95ef2e4e3d62030c02d047a01841c6906b02be46441248251228a46a434e84a7095a12ac8cf91a3233a0d7c81194ff06760e8c10a86772b410d7e1c6906b02be464412891a90d3a129c8cf84ad2346160c255919d0872468412491450486) (ReplayFast.packedGroup 6 0xbc07e80ff0016037c030884d069e467c07d90b9013e3d64010801b01c6088c8d18161070f1294040422381e2018400080f920d6001c87e802f01fa03fc00581430092037c426888104450d3e00080f920d603c400390fd02862204ad0812a82730224ba0400b891a127c24891a90016467a04fc181006a037c0a19758801739d473b8497093a467404f91a2800f000407f80fd004200bc73a8e7702ba4684003835b2e5e3d64005849f092e127424891a9233a468c8cf809f8aca57b43d9400b81f642e407c906b01ca3ef40438035019a0124030809f233e13f4ba0800b10de469442d81470ac6468a04fc0fb217203e4835803500920184078802f013e468c0a3884d10d62204ab6812b09ee15f4241409f81f642e48d384ff0016158c8d2400b89aa54ea003c00b000e468c25691a9013e1fd48c8409f8016001c8d184ad235212a48d0800102ba03fc07e802d1cea39dc09084370ac615a41de91a50f665e2c346877d0fda1db43248d49195d002e03c800102ba077c00391a3094a467c25691a92342000407c906b0b7e469c3be85871a51001e24691a1000203e48358007233e129c8d4956101f241ac0a380f10256222c49e91a70c6e1132003c00101f241ac0a391a101e20e34003919d095646a407c906b0b06118c0a385a9091a01e402480fb217203fc0308027124624ccaf78f5901625dec8d3859f0bb6132c22d91a509f618dc2e5852f0b6a1af46884007887203e48358583028e03c48d384fb2e4a576cbb54001a34211b434e834f020242e404f91a90002468c2508139204600dc03080f1004e00b4003846f030e062c03c8f59234a5e0c0da977b09963ef48ce804726fe215c43d88fd070e045a003c34f08da055c34e809f235200048d184a10272408c03080f1004e008400d96ef022a01340238007001621ec8cf8fbd10ce2404072808109464674bb7978688db0d3c08090b90002468c23690228d3b0d3c341d1a101be035487e81b51f791a063f985b68cff5e048cf451781aa4682236d0fd0d3a4682226c7f30b690d3e835809f235200048d184a10272408c8d09561069d0e1e229833b0cee19e410a9144869f469c31b85af126622044c24223aac204aa000c139013e46a4811803700c203c4016802f000243f4111919f094a468406f849f069e11bc8358049109a21ac440812b025215f41b6848309ee0e1c11982c5018203247de4387a86a059cbc7434f813e46a48d0849f000243f406f8223233e129409c9023006e01840178387090613dc1a7906b0202056c85c835b01860e8e7de804729aa55b21a7c03700c2469c06f834e870f037c2ca906b234e0d3e31f804927a9088e11191a08587140c8d3422380c2027c8d48139204600dc00090fd01be56dc44e822320d6040485c817f256d088e026809f2352125481180370272018400090fd01be213444095a11309057e0bf81d08003469c111919f02be41ac04f91a92342127c0b281392046161c27d80010952467421c846b121a222c4c2400189f6161c02480610042006cb9780811eb2033407295ef00023ef443597408447057c8358049013e46a48d0849f02ca04e4030802100361294b9780811eb2033407295ef1f7a21ac0429745234d057e0b280210036057c8cf84a50b2a02040ee85c682bf027c8d491a10272408c08090b9006e018435181b51f7a0354adb886f2ad904e6811813f00be05040a6906b2346040485c81391eb2061c0438223233a0b0c8cf843902be4682161c4a511f1088e0818e751cee12a4ad585972f1d057e26988692edd04e6811814120d6052c8c8814d2346052487e805700be04fc04f91a9004e0084016972f094a12a48cf919d23421a8cbc28139120e248c3b68532827310e4b9d846d22ce1a44b78409fa0460084161809f0292053487e815f2345027e1618139013e0d3c8a29023006e018407880210036088c8d184ad070e0204bc780cd01c615f47de91a12e36261483581010b2a42e48cf808909225354ba043878042057c87e84ad027200dc03080f1005a056c0b3906b23220d0c089887510f621f44358881115a22a447286832e3e467c8cd838707460db4ab1823326fe0b141718fbd018211944c243a381e2464403095f8870f459ca1a957e84470b0c09c809f20460184078801b022a21d443d88ad12020e8c33f84cb070e467424c97130a2e114c226919f0cee005425392c726e61b5c8b3869104461a7c0ab8163286919fe811809f02720b0cb5e83a380c203c4340438781e2045443f893d0272018401084e5234a4684b9e849d0c86033406f85af270a43f40ab867e8587408c04f81391eb20e1c1d191a301e20184b0982c28d03033416143a3827201840788021003612b42b2919d074641ac0a0811510ea220447d8081019a1a04b7748fb828201840b288fb21fa467c24795ea874712b409c806101e2008400d815b010203341d196ef091e467c47cc5952f1d0e8e08090b9010e006c256802102b6020402f8149029643f48c8972701ca5e448d08fbd0afa16548cf843911f10e1e8118e751cee0e1c0a0814d029641ac8d19191120a580a1c3cf592c26027c0789023027201841619023013e3d641c391a32eca46821c3c13901e20184b77848d022a21ec433802f1cea39dc05380872172042408387b3070e468caf6919f0922))) (q (ReplayFast.packedGroup 6 0x91433c81e103f944ae3508484a0d713fc0604e778dee145273ac63709fe14c26a7c25102a6216a6a4c72b0ef134a60a987f90b6d3446075844c977749d429849358e021c2c28c490d822a0a24ace49058fca4daa480c4d92b2d23f6a4b86d091f71bc438082ba91f3009423048cd919a227a459c097012a1c32434c32b0065219e3a984b70e521c3226dc71f096617ac26d437d86460df49da83c690b3202ca57472f8dda1b9c48f89630a0a1db434a46a38ebe10cc419469fa9220c74a6b469d8e4e4c5a177c0792ba90b9e177870105cd1a6e39696668d074bd43e3867f8df2207a2d9c83b1a9d0d7e1af84ea88df0cbca39444f81d2113604692bc886f1ca4131938509d50e8e13d8098871b3f7c92884fd24950d7e39b92bd09d10b0e07996fa80c30504ad1400bac7a0492003d37f127216d2000c00b234610dc003906b0016468c00080f92046040485c8077283a43f40bf8aa50c82469a005c00b058619fc161857d071a001c83580f9204600dc08090b9000201fc030802f090613dc1af83a306be00041c6800720d603e4811806101e246848d38637089a0454b77887f009624f48b385b704ae09648c887f923511136003906b01f2408c08090b902fe06d487e435f800e1a0c83542c3871a001c83580f92046000407882c3233e002c22691a904be09941af91452322468c1a1811710fe24f43fb85b2889b113c8ce846f089a468c005838d000e41ac07c902301e2045443f893d0b5e469c31b91a08c4b1c94344446f800e41ac07c9023020242e40008077004e062c0c391a52ef63d62227c00720d604dc226800720d603e422386ad0586467c082800100fe00bc237844f0a2f1e542bb446f889a468c003906b01f2408c000825704a646448a283610ff20d0c5dd444d85860d7c8cf400b805e001c83581050206002c8d0435f800e41ac000807b00fe23e2161c00720d6000403d807f1cea39dc1618493091e468c8ce85652f1e165cb0142c3871a001c83580f92046040485c800100ee009c161817f031643f48d2977d233a0d7c8d042c3800e41ac07c902300020b0c8b382572322094c8a2804d071a00dc08090b900c25bdc43d937f0a2e11347de42c385863ef4026844d871a001c83580f92046040485c806101e206d487e817f0d3e5bba161c2c3009a0e34003906b01f2408c01b81012172000403b8061004e11bc23886932352097c13291452322145c9bf885910f622acb7b844d030e3d62237c00720d601341c680f9204600dc03089070a2e21321c6c00720d603e4811800100f601fc0a691a3026e5e3a003c0070afa000403d807f071a5e3c8d1446daec204a2227c4832e9e121a1dec1092b490e36ab0800681ff021407f434f8c5a077a112c6d104471cbc93e410780f601dc0ef40ff819e029a003d1a1000e05040a29023232203fc09083b881ff001c0a391a30282408c0a2919100be03fc078836d026103fe0008265235209748a28077004e220c47e8567233a19e4bba8452800f0124000807700c203c4013802f020e408c07e80ff0016001c09588871116220404f893d2bde46747ac977b234a159c8d186430b5d0056150870c800f00bc083902301fa03fc00580fb2172000403b806101e2009c06d80d51eb23ef495e89f9234e0a2439b84cb02562224441888b115623f447b800722ce094c12c912b228a46a413a80cb09ee116c8d2977b233a19e4227801503f9001e07880d51f7a036c7ac81072046001c87e812b111623dc49e8889116606e48cd91a7005e03f407f800b01f642e41ba822309ee116c8d28563234618dc2d74223800201dc01392bd00fe018401796d3058a09d411292bf0d22097c2428222820f001c87e800100ee01fc03080f1005e041c1a780db01aa3d647de96d303720b1409591a7233622244418887116621dc48483bd22ce0dd411282210d220054242919f09f65daa1a7c049130a220c4438877006e01849bf800101e2127c1c64107806e0124000806101e20d3c083898526fe220c24f8877071b46a412f82650719041e00390fd01aa3ef408381b12171041e06a8fbd01b63d6402d834f1152242427b800100ee03c4013812b1106222c43b88f7234e116c8d2977b233a041c1de9166820f000403b8027257a0a2427b8e751cee041c8a2825f0d3646a4286973b233d041e000807700c2009c0f0844d03fa464433c810688b718c42e58624889b0d0caab828925790ef600080f104ae094c1c6d191228a0d0c08b434f910e2612083c2652351001e024806101e200bc0a180072172042408380fb204600dc8d080df00164dfc44396b6800f001c8d04223a33e1a4c8d440078092050c07896b7110e001c03080df278a194432591a3234a5d8c04fc03b092e4dfa003c00100ee0184013802f02fe06048118f5901fa03fc1de919d0076468406f800b26fd00068d0800721fa000407c906b01f642e407f80fd00c203c4013802f01be002c04f8f59044600ec8ce834f01c60e348d18651077a55849e243bd830a5dec8d2438d8042006c0b095e0869f001c00080f901f6070a111c02f000203f407f800b000e43f406f80f920d6050c07d90b900920184078802d109a21ac440812902560db42be834f233e088c7de956d2e2213dc1628483046601f4a1a8121076d088e00080f920d6001c87e81430092) (q (ReplayFast.packedGroup 6 0x6056209882cb02705b4993581184c61dd2bf2d7e507d55e3e21581792f1d603e1ed870cb01b1b1c3bc580b8e525eb2c04c4b709dd601e2189264a99307bc3e194c8b00b101caf657bd91665ef2c01c19f1e496006bca95d0afff10c442857fd880e52c2bfdc42928e5587e3eb961ea9fb1cd426694fcaff31cb434757f78086010434757f58fce1672bf8c7cb2fe15fce3358745096a259aad8c6c72b61541e3359506afe31c943bc9289a5121a22bf7c7ef27795fb63d0832f08465c6c0ba8f9502e24cc2bf5c7030f655fa62119640afcf05e4b2157e584f21042bd5d7ab07994cde19593369a772e2c1188d3aafc71d6435257e190d21ecabefc3eb07ce0ca420857dd830e3d12bedc3292e254cf638f874d26795f663a68966afaf014c02a86aaafab1c2c15e57d3844222c64588886a77f4efc29857d183ca08d23e9c73b0d6a1f4c34b57cfa7920742b75c3312dd55f3626085dca80b00bc0189404af9710b4a9457c98e3a19eabe3c54b0f6525a63a28968af8b0ccc01957c3811a05f2be0c38305d95efe06f93c4af7b0ef40be57bb927e174abdcc17f21915ede2e986e912f95ed63699764931f590ca05817702e6263ab33c32b2ccd5ece3ab87e50d4d57ce42d95f2accf09dcb3357b184fa08b40f655238f96548abd7c4a90cb95eb625b84f0a9f31f2ca7c57ab8f1e259a965c7292595543e3eb950eaf531fac9fb57a781461c8c14957a580f601d418757a3a07e3ddc0c99118af431c8c4b3579f84c20c3abcec19f03424462bcdc43d09915e6613c832908060fa2a55c40329555e5e25a85d4af2b01dc03a83be9ad335a46b0cd590d623582bc8c6bd1ac95e3e1f587010e1620ccbc6c7a30bc1139e85e81871ec1138627084e70e195e1e864910d03023db2bc2c19503323c72bc0c4b30ba55dfeba580b0aefb5c3c04682c0aeeb098c18b5773896e4d82bb8c0eb016d5dbe37886ff09d55d9613083beaec71ccc9c3467f8cfe0fa2861d0c3031640b2bacd7592ec6065cbb2446f884211babb5c4272de15d9e031892b0a615d96bb1818b21495d8e7f7818520055d66880902702fe42f2baad0332192061c7b6575380aa11fc019574984ae08d2ba3c6ff0bc15d0699185d2ae3f4ba417482f104b65c7ab9fcfc50a0646f2a94c7ed2a51585eb0b85d8ae7b1134278573b812e02342785739857e27e4a80573380a2013c0e457279a86343430e8d30ae4b028caf0564fac9e1b6434357238e2e0a4ab8fc0e7063156b63f1866b08d256b43c9837512621632108c68f2c9e0842b8dc32f08460faab8ac30511d14d863b09360ae2709fc21383ea9c0f12dc394941729ae13c26c1cd832e02381a377c4b30dde259c9cc894525611d9645d89670eca0a4ab83d3390ba15c0604680b4adf7129c36d56f78e561deab07c7952c1d529613b94a4adeb0c9c10296eaade309fc97a40c381861442935c17924d55bae13e822b03d95b4e179877cad8f1c643de867cad6b12ec2ee53378f620cb499b85e08aa7176c2ee85532ce7131c0195671845e07b22a8c551098a1762b36d56906c5599e10281ecac471ca425d940b2c2f1eb43865613abb207bc33e86ad1a9158463a98514abb31cac13c82ba9187087c46195d8ac1709c43a388032d8d57e638d866903f209a41fd8969116a0a5246dc21f11b657de35888e6abdb09e4b1355eb84ea1cac38655e7a4d256c4241c4a70905254e39584c112a5578e2a5940aa8e312cc2f59470a4c3207437b9260abc30bd413496230525576e01482772e1d4e3e39a8279271d576635788e6abab0c7c1f79616ab831f0447688eb27e6234c33e87f5069156b63359754ab4f0524ba4493b82a624eaac2c6712b0950e64059438a67f12cc99f55a582925c52ad1c48f2ea556860349706800b0134002559d829657e2abec1512af950ee02a943aa62b12cc98a4e75893a39d26a7c4a11a9d24060678900a78b03dc9e24629811218a2acdc63513ed30f6044973e82bf050c0af4c3b987a30ea436c0cf10d9565e13295e2a99f12b4aec525d8bde533a8fbd1f724b94bf601b92fca7b30c8c9ec519d828e4672694c4a11a5156060a596f68273035409c557f81aa5d021c5c259071555d611f96f4aae30544b385563807a59caab0c72b2cd9555e0a495e6aa9320fcaa4555387de554aaaac5e72b01552e1fe954a9aa321146a851a381d6468a2d8c15b0b6144ae253912a8d0710143415543824255d247fc0e311fd347e12c8d1eaa7708fcaab55038de65c02a7fc1812dd549be3a2926ea81f1c94a0754e9880e550aa6fc25b2aa946ce06a957097ff03848d9499b8fb2266a4c2c1411309260e3ec8982930309544c04973900625ca4b6c03f12d9231e06982fd17fe231a4c5c7e91315535e0459732a96f094cb0854af81c65b4aa4bc43129bd50d63e594b6a60f0794983530589464c12974c04125d150663b080c905e14f661368417078d21a61968868a76b05349ec53a5860a540a975c7e926d54b9e0b685d0a5c71024a8452e18c42174295bc8f1079949f69518828a4971fb435551a784c24e928d1c25b054e0c628a2c25b04211a3613186da8b63165c09e45ad8b5a017c2d8456f8f921a32229c49b0cf202c495e84cb0512114cafb91448abb15742b787b2a33b160c07b812ca32301240a3885aa2cf0844a748212a28b) (ReplayFast.packedGroup 6 0x4d12990c2712642500ac66cba91966611c59158cb804e032ac64c3a51761631e3ca882ab18b20bc41887950de22062c61c847197563064a1894912fa4e6437583cc886f1ca43ba84370ef562fe10f8500a8bb500c59d47c78f8e5172c5ec75126e162ee3e39498afef1cb4bfb58b987ea2caaa01c323280562de65686bd1975564e0799592b1670c1421a589b8fd6626ac57c69d18ed629e638861518e561ee21d8460aa1b49e44a0950cacc31f24b3043218e561d5419058778a8a5622a77c75329dd4c760a3931c8a4f149c282573d8f9a15c42ba845931655436a8685d4a66f19a438d9336ad0711842bc564382d65622b17c6ff09e54cde401874b04e2259a960c7c72719331e292852b198d2696402987a86f362bc41a8379192a20ec65c8a27107a328420b87d7064662ac96088ed11d64e64c54896311b2269464498a70b72150c331962f196661cc5b381db03ba4d8406486f70a2250349ae8307258d4b06c57883506f262ac557883b197261dc4b98b2916ce360e39587552d050de6c57883d106a328441d8cb9316e07746c18aaf06f2105c99b85fd2ab205ac9605337b15e20f441a8ca1316e0de420b87d706da4e644d292ab0bfa556499b81b3175e0ee41d283f12399360ec57883d106a3284c5b81dd107632e46c18729097617fcb9e9642b16f20d4c57883d194217f43305617886a071a960c72b10120c8c1e7897304ce2d9c3aa83052c2e0afc38184c72581360e41a98af18d62abc41e8ca106f2200c594826d07ea61dc051872311da151495585fd2ab2176463d816b095e1d246c18966b16b12a42bc52a3b12a188495158b382460202c58c5b90cb562be1bc883b107a62bcb9b8c9cb15f0de4c5158ad8f8a2062c51c7c5271949863009260b14309d43aa830505d10de61bc9595106a20ec1bc8cb9314220d41bc83ed082e628c95598ad3142628c41a83790fae4aac64a88ed12c61d4c20b83c3155e103c0b6872b315250343ba8c89060a1ab42a185b92c5e2d9c4738cb2b1534e644d288ef267214ec30f88290dca1752c51c83506f20fb420b87d7314662a4c56d4d1315732540b68aaeb15320d49cc89a5314f31ecc4a8c94b14b16843f59304b1470fb420b85fd314653440b59558b14720d41bc84170fae4e644d293378bfa15143e68a27145631ecc498c890b724be499b865f0ae24c140d7859eb1430de41e1840cb13f150c2dc859f0b421e543f59517a60a15daa75c6b524dd4b8e2a185b929d5208e30295588f6b2454a8b437987da20f441d83790f6a1e0c3dc87bb0a82178c30298a3191a2e94a12840918c22a9458f93d911e2627a2a0d48d102e1c9c6534379907620f41f684170fae0c8c401949f3146323464e8a0b141e50943e2872718c2205c25985e3154a05b41e4894711d623bc46988d92672174c2e8878d0a8214fc411989f163e4b8c5d283a506960d241bc8377028204ac0f0823f3141628e41d8afd07da1a745928c9127b250944778c6715564ce42f6816d0966627c3c685d2b143222444188ab109607f4139871b0ddd627e0b6826d100612cc39186ef10461742c4ec16d2f0317b4bc057b782da5edac4dc4810b4d62663118c7eb12f1d4c9b858958e921884414545b8bb617743cd945ab1271d243118828b11b1d2cc4658918dee1bfc3bb54a1a94223bac47c9f905d50aa614c82a90e1962363a48b7a92e319ac4b888e6b117258c47358898d921fac3a784790d4953ae3f585a0a66f152c40487eb29d64cdc2ce588782aa04f2c21d8432689621613c830eb107589464e572384e20fd405182f5078e2154b9158818f4620aac3fc7e5273961f6aca8ca2b0f71d84a7e54eb8ce253aac30d861102d61e63a787eb0d8e1a92c06c323079d5e36260978d27394e5e1e393971021354e3a7980c8b6735342d98d52a66f0cac99b847f254d53ae2a594eab0ef0fd49ec5875843e23ac46c837683ab1e549c641d383a6015c0ea55ad8e8a56b2c39c7d7043e239c3fa8376aa0b49e44279505078d61c635a986f92e64f04473580d8e4a60326a6c8411a995e86401826d09625e82c36c25904711f4e10f87d2b0d7571c5ae5869880a4bd437c9518b0cf1c7443057ab916605f245cc3f504da1c5cbd542918e220bd4a8888b905215f8e3f697e2b0cb0234bc158639076328ac30c79b0bb15706064876126c21c2c17643ef863e0fbcaea81f92b81617e3e3881ab0bb02e4178585ba54a255ac2cc28105e15f6625a97d8b0af1fa4416585581920722c29c52127c961463928686b09f52bc0e356738aa259cc2ec584d8e560afac25c7430d31612613883cc9a8f1af46a3560b8cd6582a949c7ef0a964a4abe2c3312f89611e3e3873508122062c20d8411ed961163e18688b0871bfc9385841816a5c0404885deb07f5dc43bd583d82f24be2c1dc7e70f6560e63938816a67719ac3a2933ab06f0d443d95835a79a1bfc9a25833808200fc1b4583186760ee2c17c3eb305b1e94419496b8cd61d1c10f896ab05705e4b895829843e1a62c13c0c9282d60963f693f684a7094c11a5823885a4bc2951d2a327d9608647885d4b03f07240e2809301954d8e3aa93628153021406780a8abd71d54af5454d8b42167c2a68484b03b52bc0e1581b84aa0c3a4b4c66b096a25a2c0cc8070ebe4d8aadac0792b69605e3f48431105d))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c233824108a20bf44678902852714ec30e93ec8447088c3db8765185a02741498998859b09a4afb88e7195a1ab4bf842939656100439087290ffa20341b682cd0e021bfc39c86fb0ea61d543a78c7d16d232d4134866b043e0dec149877d0d5a239c4af884f0776204425a85e3192e1f349e685450fe22162149c09b04d20bcc68882932fbe22d420988bf05a50deeae2837b0bfe204464b896913190b3659584010e421ca44058a3326e21dec35682cd061214fc38192cd06f620444ca93f30c0e13a4223845f09b514fe394877b06124dc413193630ce219bc36b807d0c0e10da166c2630d5a2cac20087210e521ff45b4830f01d60dec408899527e6258c16688e70e1632d4b2486c7088e136ebe48cac86f7178c2f784f10976325a166c6ad0e52258c4738cb50ce24b5c363870d18fa32b4257952c8447266404e8765185a52acbcc81b303ef181c33041e3ae262da2050c07d03bd02764cc8765185a245c3b28c2d101a0b3420882790e562ec41ff831d31920db41dc87b70fae07dc636871f102226544c98997122a234c44a834b0692043408881ef0446325c25981e3191602742a185b9014254bc26e84470a42037c06a857718fa06a43ca87990f3a1d4c0b5859d0b420fac96c850b036e3eb20f1c72b063a1edc3fe8765185a14ec944950f2a0e31f43348667196a1d4c65686c7265a4b6204ec7d731921d9461687b706da0ee45d882cd101a10440fb8c6d07fe1c7c4088995122a264c4a8831d11a60d2c1a481110446325c26d810f11b218b45188a2d191616e404e9665047e4c741bd409d8fae63243b28c2d0f6e0db41dc8bb1059a203420881f718da0ffc38f8811132a24544c98951063a234c1a583490222088c64b84db021e1cac14487630ffa28c451687fb1d2e1ab4125869f26ba215c9f2853f18fa464c18282ab16d23dacbec809d03c6212a26dc7b712aa1fec24f849b09b5255624c849d09b5088e13c872b0ec628c451685fd255631f411182ab1eda061c0bc90c8844712c40f78289232a0af4123809b09be137424b985283ef07dcbf38c9683ef18b41ff831d0ffa28c451686071d3647a44aa834b069204440f78223195a1c640fb869f0a76322c2dc91ef093a599406d80e11eda0aac8ca49558c0e1ff446888d312aa264c29d949119161c64a2f8cac859b2ec41ff831d31920db41dc87b70eca30b44cc891712ba475459582cd0c0e31b2166c2790e560ffc8ea8e8b1d1a1ff44058a33145e132c38f8811132a264c469834903de17f4aec970f0582576c64b83050616009c045974b26122da4a778fc722e20b34bec8c7c9333210c651495d8e420ffc18e891729b647544ca8993122a234c1a481ef03f2181c2fe8cad18da325c3e487250d1e028c223952e922f17bc2fb8c972fce31b23b2c36d07860de4558876519821edc48b8ca3108232ec4cc83b931922ec4206895d165661d42f785f7192e5154636495d95620fe4c7587551d1a1cac965895cb1d70f0c1b6843516d210548e6495d95620fe419191d50c0e17f46368c970e3e05b440890c11326263446992a5069225740f782672ef961d6136872107f263aa4ccc3790eca330448b8ca315620fe43db987516561c84136899918da17dcc75c811131a63c4c7749998e420fe430398eb2732266440885ef28aa325ac3ac3790eca33044208cbb15620fe43db8d8316d21054a019875273232d44cc86710e9e4b2c40887190e3e4a6a965c72b0bc617bc2fb8c9718da4b2c3bd829d2bd163c60b5816d192e637e2fe9558a53732b493f8c6c922f0de4ac7876586f22ac4191880d0eca328cc61942531a61c9c6369319192e05b448b809b01462cacc2398c917621eec94d89431292234c9cc8349280625740f78b6904ce0c1415e529b86f250946368ab10eca328c40698d331861c9c98c8c97122e028c595984717626324259816d0be60c8c3eb945731a217446458c7d0c721d4cc6f88eb280625741e48b6904ce104c182929ab1bf1eec4a894c90ff632b435686b12a2a32d248bc4b302da17ccc6f890f122e24fc44b85d10c8206a2c6fc4b302da17ccc7885d11292225c9cc81a912ba195437198deb1e305b42f986410c7a06a4c6f888f0dc663be952895cb1a305b4b34c5e90c2659a23b2c3791562200c304869d19766344a129317291a31b43878735195a2cac334826d31d6028c476876531db12cc2588c97255631f2a97c5ed2a5d63ae13683f512ba05ac0b69559192d53fe3e29492a7af4f5ca7f588f8eaa09d4182988f057d4a2630e877e9aa71c946a986c7251163a697d811ab1cf1ca43bd58e581e65bbac49c4b312cd25a64008968a6c7202c9b1579d83265e72965c809259539d606a8e74a0d703548354c3d81a630f2c25c7db312560263ec984aafdb1ca4c0454fd900a53f2b38c7052fd90cc61989670aa231c74a88538f880e4e3aa3fc4ad28fd638e0278510b1c3012cafe469f8f7e1a7ac6fc4b30bca13724acc71d2a2207e44ac58dd8d8e5132c6dc841197563665c18b9108d22deac6bd81f01ce0722a64c8d312a20d24a6487fab1ab09b458258758fae500cc3088ed0fea622a3e9d40327821f4ac30c32330ea500aa04c60131aa205cc3087952811635637886f710561e8c2ec58d387e20fd45d88cc1308e2caac68c3ed07e2617c5d858cf8de2) (ReplayFast.packedGroup 6 0x4c142cf54a38966528a169c74705a563be3908401102163b61cb81bd073563ae25a8293288a1422c54c75d0a31543630f853b315254341e7899d31b71b9c41458c9931a24fcbc057978a765e5ac5bc727263161163639844a64b1f7c99257e18f9a202438184c72fc15fae40497eb0bc1623e3ec8828b0c31f84c3058758986031c28c58678f8a205ac2fc78d0f061e243c792acb0a719c433786d6b0830fdc390826d11de265c2f7816d10221e1c1e648618cd2200c13698668d4f19a438d84b110c1120e35586a7087e120a9ffc4132ed10b4e20a9403043e4ffc169582b84be084abf8c33505060faabf3c4b91d2d10f6392965326c651cc21e879d042155a61b182572ad144163e6836906ca0974a5f4f699ed240b40c9910488af115c2bc53258e8a4c92970c4b525c15f662fb871f29215f1e0468032ac6f2024be3491b8e8a11a4335885f07764ca448d963724dd5f260e2809303915ea63e68041007e0d9a67eccf319f9005e00b8be6ac371f34c0386fb2c355ddea4e8cb2ae8f109441756d38c2e31c2b24c6bd0d6232ba354c04b0d5158f6ba38832ac3f0fe42fa9396ac27129c24255078cd2541a9d2c72b274957763808729011e02bc3bd55db853a595aaeccc2d2ba70fe4558552d8b52196a619c41908362f1a5f6cbed06f230ca601c379180554663a9850eaa2b30dc1bc8bf2aa0f1c749c9545f88f6143a9bec14f03b24df41d553e7898258429e4c73709d54ede17998e696a31d5418298e696932d2420b8b50a70709a41dd533d8e16142c178532d84e25f62995c3f915594ace2f783f925654c263ee8828a5ff1b5c3be52cb8e5623ec3bd52a98f361e542d3527d906e32da8f7c16b0ba946562fb933ca327211464f4f6d81ea0524bbb4e9b88f6169a74bc72926c5356641d8d589d17187c93e897893331cfc3a08b7c92d31ad43578d5c92bb1d7428749598a1e255e252848692ab03b418c49298bda1c8c0519314922f130493149138bde0a4a481c5450bfa176246ac7c90d1123460ed8436917f11d428848af8b721f5e2a189908f9700a4016817c8d5308fc9db469b910a22bcae94697810a02f2333c2a52cb114fe2548043009e039c8d3451b855634420afc0d102be4f24b88437b89661c8c05184dd092e54ba111c1792ab105ee0ae92d2802f2ac400b8cc10eca30b41b6817b192e15143028223077263245d8831d0a36101c595837b0d3a328c29f8c6d02f24e0a29fc4cb014617ccc20437b956218141bd948d1959146e40e869b0e4e0dec65642238c0a1014c2f417b802e33043b28c2d02f632b439682232a322ec226dd36d11cd088e00b8cc1284a005c660817b195a1cb41118467a62e328a225c0750249088ec61801719821f143b28c2d044631b43dd83a5063a2ac43b28c2d07f6028c22581ef0692235448a88bb253e0a541478c7d04d20bcc4748b68889731b43918ab101460fec144836d06760ee43dd83a5063a005c660817b195a1cb43e287d726561a3c35686c7088e32d4a978913265253244738b690c721d54c1f8f6e82f72004558801719821d94616836d0cd219dc3dc817b077263245d8831d06f61a7465185e908962cac1fd81f903c60d2435686b111aa234465a89152c3e14ec64597a92a2a4ba463e914d253e1834636444b8f8a54aa1d3c80128ae14eca42437b8f7219dc3e298b703c6088ea958b2a83c70fec4ac417b802e33043e28765185a101440c97370e4e630c651409d81462caa00bcab131b61edc3fe8765185a202c1b68763013a0ca44cc822318da1c7c2fb8017196a05ec5958401014620444ca8993132e4fcc48a88bb12a222541bd83a708a232b433496c72f9207d4225963d191663b40f18c7d25124e4c64b982b16d1078e2fb871f080220444ca8915014663b426e8997112a22ec3168a31145a13dc9f380e101be5e9c0d4826902d6078a228c0a30e4a1f2c363845086f7028c356837b195a1c943e584518d0e1a2422381ef25510dee35680a306f619e426f86ed2da65e9a1bdc0a32da60a3a0bdc74f0ce231b438f8329101628cc517840329565e64395827925b205acbbe88b303de083c1028cad02f6325cb1e8c8b0a765e044a293f32d8e584c35692ff0d524d74166c43f0991005e111809d0eca30b41b68691002e2cac20197990e5609e4bbe81ef041e4aec656988f0d625b1c5b48957125257da00bc22318da17dc38f89990c5a1d94616809d06521d8c3db8a33145e28c451687d70802028c40889951326265c9f989151176258c4a8889506f631f43a982cd16d2005c65686b12d8e07d4be4844b2556325c25984dd074e4f9c06f845103510e9e3eb83a70ff605440a681ac802f09fc0518763101619bc39287cb26c612bc26f84dd088e125caee868703de0824356828f052a53bc07086e704de09ac07885370d2a249c21c801686f71edc1118c6d0e3e17dc2008811132e22544ca8963122a028c3358999013a1ff43b28c2d09624e4c26f8b69088e119c656872506f5119e19486b124de322c3e6846686f7088c63685f70f6e1c7c2008811132a245405184b109ba148428d84df088e1ff4335939316d2265c44a8963117626643b28c2d013a0ca43b187d70f9a0dec65686b124de322c233c5b90a8615dc08681ab08a305acb89437b888e1d1433b95dd0d0e07bc356828f0d2a)) (q (ReplayFast.packedGroup 6 0xb4411d8e629abb32a441e8c989ab335346ac8d5cb2831ac43578cb6b27f013c02982f0aafb19c433a8255046d4e9eabe8053274d5a5eb4b8e28a74f1bec3828427274e55f63d7957cb27b00fc33a8673012603ec019593587aa1032c93c26d272d647e0e0810a92b705944ad591b832635eac76c6710cea096411b585b8f5e19bc33a87992f520d8c1b294df323d5a5eb4b8e24ae1359d4032844cad73649c65d56958de64c5ab46c07d00fe0efab3fc6931da158eeb1d8e32acb713dc982556baad6128424f8edaaad755ac77746939dca1a4c733563b9c4a1a4c72155d989f63bdaaeac49b09423b22ae9c6710cea596aabed42b2e2507d60fa9412aa235ae4721542b82e205d49985413802e32fa99dcc2d2ba63302754d4750c0e5af2730cc2d082a2f9a6d5d51130b65752518c0eb00324af2516c4ad08cd2646a0984f9832606046de446784c6614a1c7c66f0cea646a10ecd8909aa3b120fad93d2c7619bc0fa867108ce098c36b807d095a1a7465193012d3107d63d6866f0ce21e641c7963b04ca07d436b867b2ade12b42bb41f588ce1bec379877b03ea3304382931f2bb107d633786712c760e3c13286d7095a129c65a84670f5a3aa40fa830516d264a4730821d09f211a44c88c8a89f358ec1c782650ce219bc36b84ad1d5a3aac2538a2d1462119c3b186fb0e0631f4abe85132df238aa0fac66f0ce258ec1c782650dae129c37d870303ea143c63e41f588ce1d8c6608671196a28c4516866f195a1c643de963b071e099436b848d095a3aac75684a71d5250ac3278b2b0cea60ac72581f500f25e7c2378c2d04da13e471584fd1b560b6cb7c44f98ffa073406f81512afa19949ea84f90bc64cecc77563bb266119ab13c607016d19ee337867104ca19ea9fdd63b08c122566c28ea709a63aaa33dc4ab0dad0ff61098355057d0e3ec768a2f071e0ff423386fb0cf6562cb389695081e09646a4467b945e5c24c7687af0f3219ec1b380f926622ac40868cc10cde32b43de87190ce232d41c783fd07da64d43d687050de6645c09d840f185a322c15e80ab013659d463685f7102226544cb8963112a49bc0d58c7d02da562464b467b945e63b41c783fd2ce210321fec7af0cde1e641b18cad07fa33021c7d8ed32620e3c33d4e8d9c4638a419f8e2a8cf71e643d78363179a5b9c5d8438fb2620e3cc76993508ce3a34155830b27f6100c5e6867b1761504ea098dbe8cf759fcb498ab12d1a1eb43378799195a330438c87bd292226549f9867b088e15dc2569852a7f71ebc2338e8d31da4fecbd4840c9d1b3a3420753dbb0220c3a746c7af08225ea4b38438f88ce19c433a993d326264fc12a8235060a0e3c20781af2a610e3e233993d327e19c433a8255046a0c14c98838f02ae03b4c769709326a1c143d7879906c6589c517808119824f6c75a8e8d095a3ab43fb8cbeb27f64f4c9887a10f5e06dc1cb58ed8082119c3d087af0cde19d4c9e825b04260c149a098ed072d64f6233993b8df61bcc3bd43fd8e0a1bcc15d8bb107fa2caac9cced50c963b42c90c6710ce6165424358ed8ce219d44c099312e121e843d7866f0f32561cc8e94df06ca03e40e098ed286d4feeb8487a10f5e0c1418582ab268264841cb43fd87fa4feac9bc60708c164d623386ad32671bec3798774b2631e843d786710cea0e644c0958aad735ae471159218f421c143d786f3057a64c4182830b0736648409a81c1286d64c638286f3057a0c141859340b25f031c28a592d81c60202b4dd69b1de964ae33786710da164a612c9340ac2719c4339961288cf32ec3798d5131f6119ac93cb6905ea2caac92c611192d648e09a810ab2431e843d786710cea08d4c76591f81f250dac7dc84731f564763378675054a646e12d8212adff390cb7f8e26b2330e5c0db839ab2131eb43cc9747895215d29ebce311b12383c06b814927ad555e0069556ad875abc65b568b82025a2a738d6c31ce1563e1a0834322a550aeac78ca2a4fb1fbcba3429184d20a42927d27d0caa194c9274d619ac232dc42289691ac9358642188471ac149f689c864f226535b637c87010eed35466608cbb108232fa6a6c83524f916ce6a88d4d1ada16ca6a8cd51193d35b64238d6c9aa335446b75365884658c4c84967128564d9412b991907821704aa3987dab1e61f464f5919b21259c43f7832f10164c32ac7d58f197a20e465f558fab2a563ac8bc28502ea5c6ac8ac4b3096a316a460c0ed2f3d22de45b88c0b2272d6c17a8b1cb223327441b8ca0b21f104498f57e5afca0f92c85c031045e121273bc6f11ced6426c85990928a228bcc86c835143d642ec84846f2856108c9b2825700de0f042028a26aa8f150c3e29546b213108c00e942b26ca095c11a939b00de0cbc1e087cd3066101450f8a2f106a289a945d7c5251562a626098a8b20f1d4c02a804f096e144ac82c7570fca5f5a9a9d36126a54a9e252850e8aa715449538552a7071c849c1590397ca10545b35901984e30ac4208c28946f010451b58ff80a201542d34a4194862904019578f84b62552bc6c1bf2f1958f60bc978f0f4a1ec4b1e58fd816202dc395974a870f01541c358fb907e32fac7cc735103d63de8fe8f7d033e4112a50c3f501465284a5958f5a4e21bfcac854b387ea52cac2ec21b30b963ce9ef9324b1e3) (q (ReplayFast.packedGroup 6 0xec608687af0ce21e6419d83672b3a0db495d438f891a127424899651d910e163fa83b286d7021c06c80a485fb08847318981329503061c288a5021a00dc3d687af0cea19cc76295d50182398c02582fb06d639e412083b11c62052417e8eb7076e0b246d6804f0d660e3c01e808b323e00ca1c7c6b307620304731836b1cf2090402595d5006e36241c793d68d670dac73c80c11cc600dc0258385114a0bec12083b11c62052476295d505fa3adc1db82c9037e36b21dbcec50ee65754a3642fd8482012c42d88cb058e0bf21d8d94b0182398c1b58e7904820e1445282fb0096575401b81b31c1e06dc0dc8de91b5a0504a6a8c3c871f19bc33a82890516560c726436b870a22940608e6305f657544318037076236b41b58d89010a0edc718816332961acc07f80a5043a0a24765838f11823934162823f260206dc32c86971bd23b248c8886e8d67061c0d98e0e876f0ec46d6836b1b1202141c288a50182398c17d804b2baa3b1443180370292653c0c98e4d01fe08fc42d889d10de02fc28e81d086d70ec46d68261070a22940608e6305f6012caea80370df61c1433786750f32537c0758e4d047e0dac155851b061e383c16282f101120edc718814910b621bc05e43b782c6077ca9f84272932103a1b5c6750cde537c72683b104c203047318385114a21dc08686fb0e0a1ebc3cc8ea706d20d14aba82892cae023470780f50312044c0a481411c6237a4460836b05e10ec61c288a50182398c17d8877009e0edc72683b11c620524359803d01164cc407899511d4e0d140ca81128d6703047318385114a0bec1db95d5076238c40a4887710c636240c9890d1c9a08fc0738261061e55341628eb728f60db41ba8de902b25d921dbc04f04c20e14431866f0cea0104b40821329be0d5419d82891b123a9c0cf959f2dd20504707968b1bd10ec61308385114a030473182fb2baa393411f83b12a9a3adc01b81b1036a383c6f480f502820dd4c7043b19cc6393411f81e102c6098414481fb06765be41db42fb9d8a19bc33a80e101aa036c73c8dad1b126544a6f99551d4e393414495748183575476282572682030407080d51cf20b6c6d640c18182574c1c48de90282095c9a082c50d6600dc42d937f1196221c60482fd1cf1030612b9341058a19bc33a83b11112221c467887105f639e416d8dad0d2e03046c484f709fa537c7618e4d2c26092c76742fb84ae4d04162866f0ce219d4123824f1c9a3b3c10986d105121d8c17d438591060e141d8c9252ba50e1601b8e6300960e144588de902820ec4aea88571d8a038406f8e791c620984a5f55d5891a19bc338969c916322c473c8159070a5d92458c8b11d6e575406e96deabab398c12088b11d6e398c02580370cde19c4b728857091a5754ba88eceadcb0524b6fc1b71c615a76ba893f885fb03843b982fc9163104cca443858f421bec45883852b17651c75b43b18cde19d402c823f048209147268e791d9e6474a6f83b11b1122c61b688831161561e2be86710ce616042c38ec912ae3b0a604c2610ce219d411b892587120db4458d6fd1bd122b6025824510ad1ace02580491cc60e246f443b1821a3a9c0cf86b3124a226c1d88e3102c64e2407681631d8a1ebc33786710f320da4ba886d132c20e3c51b84ad0ec60c147618ec93252193c29b84fd2df236b2359c26111360ec4a5f8e3087630734b4e81d8800737341b6957d1cc61ebc33887990742000c1b2821f1c9a0d9c1a18a888443000c110836d06e60ec46f44221b2a608821d8c1b7036a3adcca18dac84430e8410d87a10f5e64645f14003ab0e3024ca9958b000638c4076815d1161000e604958b32a61acc121804b0cde19d41d888dd11c622b4110800303c24dfc72680d729be3622ac5c14f028a38c46f487a10df63b3441581f5104e656aa3dc04b1c9a5b940f0947a98131accac3803f0486012c38187050cde19d41b9836f1bd23adc02880f9266265740e081bd013238c46d68e0f29be053ccb497112dca5352458cec507421ebc33786750f3222c419d995f01b603546c48dad29be65441b146b38742086c337867132a65b7c6f4958b06e665347678c090d66302aca6c48d08cd561e1d08365329a0dcc6f495872dbf1234aea84671d9d561e1d08365329a0dcc6f4836f1d6e561c71899691b9a39341a1814b2dbe090c025937f11c6654c1d9596981a207046d659678d623b3aaeac48d2baa1254cb2d9211d85561e1d0836532ba65321b2c7af0f3264741b29586b29b37340a582431c9a07841a18221115a23741d548b18486561c72681e1044222b446e994d1c6222c4cb28dcd02960eaacb2d5871c9a653471888b10486078411088ad11ba2f346f4814532a60eba458c343116205746e6594d9d8a037c0a78e4d03c25b94121804b044222b446e884d27f2658c1d848b18676561c72683431b9a07845e681251bd203c41b98145329a22c40945953b2a6658e23384ad0fee3b22cb0c48d08ce4fe2cafcec50486012c1d788dd11c622b4110800303c24dfc72693f90922010412d92c71d8565761b9836f1bd2656e0db8eb6b2b30aac18859578562535acaac08b2cad654e3fa8eceb2a3022c057594fb23a0e3c753828903320292ca6c24306e60882ca5ceb732931e8437d99479d9a6516419882703e9650e3388675058a) (ReplayFast.packedGroup 6 0x5cecb84817d036652aa146c003051a1c0c2b680b90df619c428a93050012159c3d687a10ce24c142ce80fb008619bc37986731dd23b542bf8ce919d628e4998973b08c212ac77a86b119dd0a3607d87a10df61c0c3d685e30bb20a34b3a808d00aa63fc0be850f00124d5451c8a3b0c3e07d21dbc7a10df619c433a93d319fe07d441986a3086206cc5ba823b17de087c712428d8e061eb42f185d90006159c05c86fb0de619c428a84f1260a0024052821d0c5e18c476d421d998a17b467a40a58bc6196a004c4ff0a063b42001c7a10df61c0c3d686f30006373400480a51d960a341db8dad1512383c07d8ecd0bb216e498b8ec509d6145441584ff2ac607d410e93a3198617bc5594a89814a3b2c76685cb0f5a1c0c0b585df076e36b437d86f30f323b1428a881709fe18a467c883519f50ede7668a89014a1bcc38184eb009e000c6e6993d1c1e3b2c0c783b695130294765804f00063734c9e8e0f0b961bcc38184eb0f5a177c4fc821d156d0a3614680a5814a38c4ca581b71512383c00480a51c6219647648ec5093a3b343168de92b0e2aee07b931c9513029471881b332952a0e3ba8a7d8fe61db465b40a5814a0734331800894bb1e843d6805100aa168a526c04f29c926ce15e8410930354d46e549258596231a486c66f0ce23832279c0f926610ec6aaa84f3076122c63378671157522b6325819b1571220e0ae930089e717a42f68cd48763555457785e515810ebeaa49910871f53340ef436b95c617c455b42fb8be617d466942c18de659ba004c7030f5a3b340048ecb0bb20b0470785cb05f636240c7863315bd0bee00487030de60bec27589f885fb343c56b85f51a2d0bee37d87030a2a36b476682fb09fe3b1217dcecd00123b2c1608e0f0b961c0c3d685d919ea18c476242c18e061eb400485d91d9a000c6e687a10df603ec0ff82c11b1259d4046805100aa63fc0be8de90a324d54ac38cf314990b060018dcd03fe026c38186f3001213cc6d68ecb1d9a1bec7628515043a18c427f8cc4851b1eb43cc857083ff013cc9e41fb90d622640eb40c19662028c66640a58006158c6e6400980123b1476680031b9a18dc0604009800637340fd8e310f421eb40528e0f01f6158c7648009035e168464040a5800637347628ecd007e05ac2b18ec903fe0294499886b11020a346f4805101f20884998808b010636b406a9744851b03dcac3812a844300fc02880f9036a50da0ffc0031b9a1c14379814702a637a47478bcd2dae0d5c7268ea703fe3624160818d051a29f20ffc0031b9a057407481de83f7000c6e681fb02a203020fdcec501be000c6e681d7113a24dc05280c18ac63b22052cec51d9a000c6e6849d0b5e561c00480f91bd1002676680031b9a00fc37d87030ce219cc2be95870afe37a47618051091664bc99840038f421bec0608e8f0296002400180a51cf207fc6c4803d03f6088471896cb01ba023476282fd1d9a18fc17d8eb7106607d40eb8a5d113a4cc4470810107560dc46f442fd8c5a652c17dc0a51cf2088471880dd01823a3c00480032d96052c0de81d71bd23b3444c80f32b0e2204b5b4221814a39e40608e8f0296652c0d981b70372383c6f48dad1d9a03d4ac380d31d8a04ac27f937883ff002400181870326383c71881b30182002400180a5030e383c0c98e3103fe398c73c8e8f0f421bec38287af1d6e0ba41cb82c706de2d0a0ffc7a10df61c143d786710cea06cc0d881af05da0e6411d40a58012000c0608e8f0ce219d40528d8903260bf471840a581823a3c3d086fb0ce219d405282211cc62604ac540a58012000c71896cb032a146c753400981823a3c086824d049239e41b28e4c80073b140608e8f0296000c6f480f3014a36240fd811310f6002445480e105f639e473199312af907ee0608e8f0cde19d419d83430682393475382b1042d02960018de901e6012476280c11d1e052c08680370cde19d406d800902260cec1a18e4d06ca5aa410b8e791d9e4fe4144877127c9002607980491d8a0304747814b006e19c4339887510f622049bf848d27f2124476184870afa04b41b6837331da398a001cec501823a3c0a5810d006e1ebc338879900a20e3c1d888e310f6220c0048dad008e215c45280a51c9a0d9c1a195810226383c078801303f607fc17c8d89051639e45448003075e658ccb342f98cea19cc01e97c6814b3b144418037071e0304747814b001236b4023885710c60ec443d8051021a1bec382866f0de619d4339804106ca39e417c833b022603c400680f50066383c0468d89014a0a24c1592e91d9e1de473182eb0ee20b2454142f9818204341b28e79008e3a3c0a580370cde19d498196a9042e398c767828905f100267628883076221ec1c7805101823a3c0a580370cde19d44588e7900123934020968b1c1e03d4089833b06824c0cb5482171d4e398c7678289056222b46c4886306d500261d8887b116239e47628883071e01440608e8f029600dc1a195810226383c00480132d16215c01e88a51b12232e14581fa91630304747810d06ca3934ac081bb1c1d220e06a80df1b5a06d471843b19d8a22a41d880e101aa0bec73c8dad1cc61ace12a82db26810ec601b8ec5071e0304747814b07624dfa1dbc9f91b110ec60258e6300120304747866f07624c0c72683431365)))) (q (q (ReplayFast.packedGroup 6 0x576476c44379b721bcc37d87751b6a29f46d8412d886e04b2540d93315e910de33884370005231e77284fd1db1021604288c68c8713dc30d93d2843b362c2818d96825b04b4321821c8af71bec3818514843b02e400186fb0e0619c42bd87030df602e4289866f0006087425586710dae02e437d870504c6096473d8e6505d60b24540421d81721bec3818ac10a263b6437d866f0de619c4566821d1595229e0a098e48cf70e24ae94643825a118c05c87030df6144c54f45ad8f5a19bc33987992e8e118210ec6af0eea2b3a05bcab3016e17ac2668ad2825b000c38187ad025a08746fd85ad1c6a035433d8e3b0bbe062c6df85671c72190c24e88a70996248c71984fd1861248e05c8ac0914f38d405c86fb0e0619bc339846100f2128c05b85131c661334453467b8abe15b45448a828b5b37ec6bc8991031e15b471d421d825a000c10e85ad0ada000c05c85ad1582248c5f787030df6144c59880030abe30f40c38d8f1b1a19ec6cb4c3d8006157c6e88dd91ba619ee27e867a9813363c6c68d970c6e4f4a5f7cac10abe1e843d6859c9663362c0c38dce95831bec38186710af5248e00185ad1c2602e470884fd1c221c0c00186fb0a26157c70b87a10f5a167470e867b8afe31ba2d6c0b9008619c42d693050cf601ac24684ab09526424a1b80f101f22cc431686f30e0613c437d8799102e1dd44918ac1031e35d46c58d8f16e7160c98e4b318f5a1e842d186f30e0613c42ef87993266205c4918ac1031e0ec46ba8d8b1b1e160c17e4ac18f5a1e842d18ed515823ba2491c7ad0e06177c7088e131c32229e27e844e8cf71c0c33786f30ce62cc222dc0430f5a19bc339807d00f6019c03a816508b611822d6c7030df602e42d685188c6317a417e45ad8e0619bc379867309462cc210ec0b900061bec3818671043a15ee28a9304843b04b410e445bae7a1eb43cc84590aea05741ad8124889f113c66585ef1985113e2f685f719f5087638180030df602e4289844f0f421eb43d787992fd619ec2bd85670ada16744538923099608745f780030cde19cc23084ab027221bc439893711ee116c77485cb0c62029467a445b8cde19c42bf863708b633a467585ad0d623bd210eced11da63b5431b80a50439248e3d687a10b3a1ebc3cc97eb0e061bec05c851312463b447698b7324ea39d2491c92317df3b6c76f857f0b963392491c0d5027221cc4958e752ebe18c477448a78f5a1e842ce87030df602e42898e171c22384c70c857f0c62196c673457b800619ec38186fb0172144c22780e9008e19bc3398bef181212a423084cb187a38447098dbd1c3203543188491034614c47048927124624ac453886b2afe00dc041800f257a02bc14482b11c0637fc123857b0222018a61ecc3d1daa3b7c06a813910e624ac31e975e987b062c6e88dcf01aa18c42488c31977604e2604c7990f5a15d25f7c7af0f321e843d697eb000603a437d86f30abe1394544859d016e1334415877503ea28ee6a693a28cf71ebc3cc87a10f5a5fac0748e1d1dae3b8433d8eb31476376401b818b1de2157c2728a891dd602dc77b814d099a0ac4155860f1cb63a1c31682470ee24da251dce1d1dae3b8424880d50f5e1e643d087ad2fd61c0c37d80b90a26113c2b3856d1dd63bc43218b7310e624ac29884cb14752dce06a956c94773bc47708eeb0c86196c10e467b831206446ec856d1de1113e338843789ee4c14004428d8df619bc37986710da2119c3bd412d8172000c37d87030ce20a340968515260a00243d0867b05f21eb433880030df61c0c05c808d0a2a4c142d383b70bb203a4058844f099a010c5f78c09147610dc41581f494771e8417c87ad0b4e113c2668dd91dae068c759851b03663a1c05c86fb0e0a19c476082ed059663642f78b72886f19c400193050a6605943d087ad0b4e1c0c2ec86fb2746187c51d84371a9930267788ed50b0e37ca5f7c6fb0e0602e428a87ad0bb21e8451c8ce519e217bc6ea8ef11dbe37cc4c28887036650ac43888331d7a30c4835841903e919ee00187030cde1bcc339867b32122cc6278846095df07d43d087ad0ce24c142d38cf315c74f449e9467b8172000c37d87030ce21454982867b0013002477084fd1dad19ee001855f0ce24c143d687a10b3a06bc6378533acfa14cc2bf85811bd514ce76985871be104b614680b900061e8437d87030f5a19c471f85151c6a4c1406a84ff1c6604b42af8e392d3216742bf866319cd0ede3378673011a1394a62977a825b19c49828e331b7e38d471f87030f5a176471d81a1034618c46bc8e2b0a360edc17c8ddf0b0e5ebc338930525be38cc6df87ad0f3215d42dc812c85f3014417c43b78f421eb41db8a3d0b4e0be608082f8822f00dc337867510f2216c08b823d048e0cec10a8e22825b19c4675866f19d203cc0a0867308c2132c67785330d6221ec4438e43022e04b433d83a51c5114ce71a866f0ce2242c0028533047a1b5cb7f4a898f5a19bc339879909564fea541ce431c7238d437d86f315050a36001828d15112b0677a8df30fe6160c68e4a8981f615b42b3804701721bec38187ad0cde19c43398eeb1de238fc2ec8ee10a2a190c24e80d5260a3b5c27e8a8908c2558c2558d971dee00d426a81a50a623acc49392cf1a9e3a8a544c15d25a603ec38186f309e2) (q (ReplayFast.packedGroup 6 0xdb41c497211b3921767108e171bfe054401c824b0daa38043598d9f008e4f5236ac0390da9094e21b82532db51b5602593d484a7085cb6b843701825aac0e6866f0ce2094c32e8ae689e701442794253800655ac06080430cea19cc7778aef02a2014407c8ccd0066022c6dc4217800610dcab580c12d56010c33786710cea19cc66a82170daa21746c48af500a203e47108033011636e46628ccd058a537c74482531ce121760608cd52ad61bec3d7866f0de619d43cc87630ef2537c1b180af0556022cbb884cb1a3a353c6ac46d5842e10dc00180c100861bec3d7866f0de619d43cc885d0ec61de4a6f8363015e0aac00f97712cee132c36a8d1d030a3b7c9398ee890bb030421b885d1303061453e485d842e030466a84372ad65aac7108e171c2638647028a83033a094465b8e090ee20d747018dff015e00e40458d9f008e217469442178182335421b8d4b000655acb55866f0cea2f340928d611b1226046d68217056236de70c819d1c1136266c496da9ac3009c02186fb0e0a19bc37986750ef2358405794df2cae1164b874dad8182335421b956b2d5619bc33a8981030a060c10b82b11d5d362657a8aee9ac3009c01086fb0de61de4b2b80eb06160202577c0c1000619c46fc8aef278a15f49c84d4b800610dcab580c12d56010c3d6866f0cea19cc3cc807d00f6019c03a813f08c25cf42ba811f09962f34a3a8d4b042a00cc04589811a9e38846accccd1b71353eab580c115ea1d8c68e8ccd1b6236d46d487f924e5347670b8e13150649ca4c0c0c1039a000c02196910daa343c0c28e171bfe26046ee4d0f9dd2395c4c08df28dab2a0c0c29688886f19bc3398003095611842658a8901825aac0e686710daa054421b8055260a4e44b3a84f70cba15f49408a3d1dbe384c0c28adf19ff172c7704a3d893a14c49d585ae886f030436a8151000612ac54496ab086e3b4476a849d30a601a411e825904be59d47328e4f1c22012c01c818527a910de36a800309562a2406096ab086e614c249804d02a201a411e825f04c659d47018dff00725c6221bc6d5092601340608151000612ac54496ab147a06140c18eaf086e395c01c9853047a5a1a51ec493009a03040a88003095628f4c29823d04be33fc7284a3d892603040a8866f0ce6000c2558461099664ac3b193e90a711b563378673000612ac2308a8901825aac0e687030f5a1b54b3a85df147a385a67fc03927a928f60608ee9030a073432e8adf0b963baa36acedb009e015436a99071b6a3b4c27e86651479233646682f699d7334c6cc8d8f1b2235ec0a8864704965992674c151028637c2673c7711b4e13f473d4ce5809a012c7324cdb9dca13546cc4cd582a2053c74c4cd3807200d46bd4ccd808e03040018671198a07441628899113e21acab684f7260a332c9bf80391ca204e47274ccb847a4d047224cc5af9e5c4261ec0df2e0530266cd8dcf1ba22fbe27e95fa966300dc01c8dc095f31bec381850f295d2bbe7108ee51bf25efc566ceef2e1a3b62565c66f0ce2336c66e86bd19ad2a0e70b8e210ff23812540c06703bd04b67178e230d6638940788dbf0f421eb438287af0f32377c085839f06ea146caf88e2b06d20f8c43a88a3068a55d408983f5172d045e02780430e0619bc37986730952157c0b38461325a13c2060c12d0006030408b8da088b70994976443786ba5aa208bcad1022e38d402780430df61c0c37986750ce6390c54187750eda159c254855f1b7e16b471d84f10c92038c045803301e210dc713853f1c521fd465b4437899638d4721849f0ce2038429c892710f20454030813f0296377c0408e293242095cb1d8af8822f38d402780430e061bcc33a867315a2390c541849f0eda159c2af8dbf0b5a38ec278818b0346132c324808b1bf638ac019968b0a3603c46ef8e27028203840248117288103060018a8115962b4422d8c3d086e15b402187a10df61c0c3d687af0f3220ac598859d0a1e07d45f78459036a06c456085332fd630246628aef099a3b84775864f01812b2e001845b187a1bcc37d800315961dd43d0882b03ea5a5438187ad0cde19cc481860708c2128c2ce8acc959719bc33984ab326d116e61e865b0f5a1c0c2ec845b0de61e6440b866f0ce6331425584611596077a662c7a10df61c0c3d686f30eea10dc0da882b1662169c0fa8acd8a1e2b32661c76d2d0929f637986fb0eea3b7c77a8a7d1dd130f625492dd0abe159c2d680430df61c0c3d6866f0de619c427885d915820a346d88db90eea35843b68cb7121a16e4a0a8a3a95971c0c3799646958319d43398c3c9503000c5408ac10abe159c2d680430e061bcc56584f094771e8437d882b03ea28ec6db4acb8de61bec3ba86750ce62b2c61ec04f011600cc3d687af036a06c40854a8180062a04568c4ab05192a0600184370df62a043d087030f5a2b44598850f0b3a2fbc03e86f30df61dd49808acf15ea5a12618c90d193d2fbe3d086fb105607d437987750cde19cc23092dd28aa2b32598c7a10f5a19c49c881b50b412b463d086fb105607d4381866f0ce6196c568850f15a7128cc9b4ad1ad2a2a04568883515a52b3633786711ab235349d18eeb1dee1fccca08d6495972bd46dc4ac189520a32540cac1051a19c427b930515012b0633884f7260a12ac540ca811dca) (ReplayFast.packedGroup 6 0x1abc21b80c1014e132c238811f0d7605441d085b70bbd047e05b80032ad60d9435786730cde029c265856d08e2047c23080790d7610dc0608151076e27e405880830d0200dc360885b1c22367c437957e8d0305446e78dbd1b3604e4340886e823f1aec0608151023e374401b966488e3030461e89f92d7d029e00180b701821a4c05b80032ad610dc3578471014e1b542b68dce8dab15b46e884fb1bb1029e05b80032ad60d9421b86af0d7603040a8803710ae018c43188771256029c36a84e52cca4ecc08f85390ec61ad456546d5af123632053c0c10326555c05345b7806e00e401a85b71ae51aee672867b2d6111c6060815108e21aec08f8531124e1a0649b8680823f047c76846c182fe22c235dc00301821a4e0668c3d2d7e022cbbd447182a216bc49989070d76037c06e8c3d1da239f423886b30d251aee2d78939147a001476846af800602dc060866f0ce219cc98284a3272213dc230857d0ada132c27286070cca5afc0a885af147a24f46c68dd1006a064c4de8062886f03040a880030cde19c43398ee52daa037c21b930509464e4427b84610afa132c51e44378182054405b96d5086e366435d8ee501be55ac76c804d006a4f5221bced9009a030400180b71dca037cb6a81512ad615b46ed8037086d0d9600180b72ad60304337867319aa1b0435783651dde3b946cc96d501be15b42728ddb08c200dc2518ed9009a10deb328857159a21dc17c95e51c410d9600180b70d821abc0608cd52ad619bc339856d06ca3a647498d811b8e194406f84e5006e11842518e91009a599442b858310ee378caf282f91c090d9600180b70ada0d9436086af01823354ab5885d016e000c2b680c1086e3b6c6e98d8f01be0edc36a88572e1621dcaf24437816e000c2b680c1039a1fe421b86512d9e363427283b713f25b24b858c3d116303d4b774437816e000c2b680c10daa327c06f8c3d0c0e27e46c643658df619bc3798671006e2cc46e983650ff21de421b485d800602dc36086af0df619bc3798671008e21743fc8a6714da1dd4ca0485d9b1e36d427289f88dab02dc060800310ae018c43b893d1a52374c6c795e5076e385a360c6d5049e09441258e730d82392236acea5049a09247448e5d0d8315b41b246af8cca030406b8003016e55ac35786bb0ada569c6ed46bb8182000c0c9856d1bb51abe05b80c100061aec35781930ada371a357c003016e1aec33280c101ae00d466a956b0d5e3a4402693d48d7719940608cd5000602dcab586bb0d8215b46e946c18182035c01a80030cde19cc3fc8c9f15a615b49d9804d1b9d1aee06086fb0de6064c3ba8af48d5f19bc33984a308c2181c57646659362030221bca6b3282299210ac4932cc902de05b80c1039a1c0c37984f1086e08547748d8f09aa19944564215818210dc06f80030cde19cc37980b70e0613c423084a30956123403e85ad2d56054410a85af127224dc44e86af0d761b040cd8185033a362c6bb8d85009a4b4c1ae8cea8d83364476a8035030206640268e191d5e4dfc96782511d391aee06f81d88d5f030406f80030cde19cc379870309e21184255806b008659dc0ec42158182054421b80030cde19cc37980b70e0613c423084a30956123403f806b0b5a5aac0218671042a59dc77a8ed919b62af423495fa842b1bcc38184f1042a094412585b70d5e3a740cd84d511622afa357c6710cea5b5c7228e4f046e160c1c48de08b6f35ecb6b8d80842b1bcc38184f10b6e5aac33786750d5e00d466996d7042a360419d87f9127516de0268ed51b1616dc0cd89c48d5f054406f96ab0bbf4dfc49c86808b6f3b546c5819b09aa22c221bc0030cde19cc37980b70e0613c423084a3095612342d680c12d563b6c6c68ee51da2054401a80d7009a10dc08f9664886f09441258e932dae394208fc57f1dc102de060800300861eb43cc80b7019a037c06e8c3d1dbe39f4027808b266202bc755819d086e15d4772804f0086022c998811f1ac22bd221bca8904c6047c9c240b78f5a1e6405b857484a7094c70c817f1ba9094e0c281971b79085e76f81971ba102de21b80c10df61c0c05b81ff05f259d402a8a5d2dba144c265821704a636e456688c71471094e02a82f919d255acb5582530b6e177c495893d0a723b6c7688ded0b0616ba2efc0450cde177c35886bb1352018a2efc0450cde19c453089ab0d82018a2dbc66f0ce21af435a8a6084a7015417c8ce92ad65aac129892b127a16dc76d8db51da613f429842538e061bec02a851300a6011417c8ce92ad65aac379867104a61de472f8063134e26b44d58ce72cfd094e17c8ce90cde19d4a6f851b1c8a343c031819d0072392a10bca5d00aa014c3378671138226fc4dd95672cfe2b3435886af24e502de6a58003086e0304b5582172dae02dc5e681251ac2362406095712ad65aac0e6800300865a444c086711c2e37fc6ee803904960124b32857d0b064e4470840b7842e03041ab80b71b6e06140c18eae816f1bcc10b96d70f5a1c0c2ef8003086e55ac06096ab00861bec129877904c203ac42e86d502a233a476d8ee900a213cc976973d0116128c6da85131da613f405b8ac68dab1bec37980030ef203ac13096d70182333453e8e450daa013ca6b92ed060a128c57c46d59b461b546d24a7d84c219c433a86b3046e))) (q (ReplayFast.packedGroup 6 0x14e402493a8822f1bec3798045047e1de40e9800300ba157c2b385ad0e0613c4060811b029200dc265867104a6045c05b849f18620d542dc819727225a6c35d93b0816f046c001805d0abe030477a80b7032e01342488388822f011402e80030df61c143388675047a397c08b82372f8208d21c4c0c10236052436088a71c420be46fc43558df61bcc022823f0ef22bd205bc11b000601742af84a901823bd476c9921016d094e02e86fb0de6011411f87790006157c2b380c1042e2bd4772423f8cde19c43688045327507660e980c102360524001805d0abe159c10b81d883a70114060811f81be037473e411590f21bcc001805d0abe159c2d6870309e2030408d81490952010c37d8671272264842be851501164cc407881152cf22214b5b80c082370114001805d0abe159c2d684cb0952030433786711baa371406e811b260a648427b8dd91b7618d40a1811f0da21d8c6e881d727d614ba08fc00300ba19c408d93910b7203042af85671baa376431a8c9f008a1bec3798ddb0ef2243208dc0c1000601742b386f30abe16b43818dcf09e2047c05382f91b76050c26580451b8a03746e884911baa192c08d8539125622840eb411f800601742af85670b5a132c06080451b8a03746e78dd109223754325811b0a7224ac45081d282370114001805d0ace1dcc6e24045800601742af85670b5a1c0c379804509e102de77b959b1bf1017e32680c0808b0114001805d0abe03041c480c100060114129805c808b011428d8003016e01742af85670b5a132c060805f01be3b7c6e88e132bca21fc4a58cff0bf1017e022851b000602dc02e855f0ace16b426580c1023637446de811f1b3608fc439886b125622640e8805f0a62248c27e8dce847f000c02e85670ce204e4ab6965b1b9d047e33a866f29be000c02e8567023637046e880450a362cc405b84a90182010c3d687af009e022c359853f2662370c6e3810b009608fc0a799211b9e1244af9411b800602dc06080430236013c045933101e2569208dc0450a3603ac33a866f29be000c05b805d09520304021811b234e0ff408f83551bba19d433794df000601742b380eb008612a48d380450a365aec70987af0f320d9c37d87030ce2056cc9080810a26098c12a8e011c22388427e8bb286ab03d4ad2411f81820524001805d095236a46cf8db11b46367412499211b5e013424886c0823703040a4805100aa0d541db800300ba157c2b385ad099603046f58d9d09222fba022c0eb0cea19bca6f8003016e017425485670182010c37d87030f5e1e641b4811f023614fc8d38c3d00a20154289804506aa0ff46f58d9d1bc2379427e834513d90ff606083b782922ad40304355818230f4001805d0abe3b7c4fb8dec808b1c0c37d80550a26014c0228051018230f40a4800300ba159c3cc87af06d2157c338993906aa39447558ded068a564c4f7846913d90d56001805d0abe030432584911cae37cc736823f114d046e060800300ba157c08d83550713192c31f8ef086cb12449bf43558182000c02e811b04a7157c76f86351dc1046e001805d023e02dc06081490cea19bca6f85672dce046c43b889b03a5057e55a811a823f000c02e85670cea19bca6f8b3101d602dc2af84a90182010c6ea8dd10c96037c08f805102b664848d380811b9e371c11e804d0922053c9ea411f8182000c02e85671ba2037c2af8dd50c9619d433794df1b8202dc6dd811f32625b9c6e3957d0492370c1b9937c823f03040a1800300ba159c6e8855f1baa192c07580b70b5a132c25480430a7e469c02a8dcf0922302205bc00300ba157c2b380c12d1e029c28d80b71baa06746e440b7800601742af80c1032e065475740a7800601742af856704a6030202ec00315a2030433786710cea029c11e843700ba3bbc08f824f049609147408e6b29be11c41c4823480bb10dc053823d06ca000c05b956b01821bec382866f0de619c433a867302be092c02e84e508c2128c1db95d3070608d433d83fd2d02084ca6f83552e710ff66e08e511bc2393c32880f316e50ede33786751cbe537c722405d814e057c122843706ca03041db8e670ca201721dbc0c1086e029c0af824b06ca08f412783fd08e2016433d83b688e35b44c8e991b1b810ff6382866f0de619d472383fd2d010ede3388675046a0b14ae9836d0d660e246e08d7b1bc2368c34b928d2df90e263378675042664749d28af480bb017402c823d0cde19d46e18d7d1c8a5a04109833b0512064c1db415f886e029c02e8059047a0d9405b80c10cde19d4b6a8ddb02be5a04109833b06aa0a2475a8195071236641dbd59f14950e2621b8ddb018202dc1b280a700065b540af968106aa3ad40ca866f0cea19cc27294df08c2397c25195d3278e0e24566415f80b203040018e4519963974ae982c5048e0db41c48e891bf21accb7e8db9110e057c4388e210d2e0edc6cc4437800615b405b411f9dde092c72a40a7800602dc2b680a71ba60304b798365023e1aec00180b71db6037cab586c11c2e10dc1db8d8e886f029c06096f31ba63b6c06f811f006e3bbc76995b7113a19940c981d0823f19940608003016e029c76d80df06ca0e84ab5866f0ce219cc98284a309ee11842b6860709961394b798dd30a62363c2db8193124e26f442d40a781820734b4c83652ad6) (q (ReplayFast.packedGroup 6 0x1ef433246938bee4e5a345c5b713a51a0618e85de8cf71c94345460386aa284a2dbc5b7143e20d451386030d3a287c50c883b0b6d199630f877e8ca30124a33464384fe08c4a0c4603943e16dc41e8a0c8bf3010402187c90e4a1a3a2efc669279516deae38a2e8b5b01bc01f804300e61e543d187e70b8e15da29fc71f28e114e63d885788a631e543d185788a5f59ac2e74471a01e5f7485744539e22401c0c08ff28873053c81844378fce55e21fec721324d0ede3b0842d24d208c499e936087131fbc3e683272c6d0d563e197f6869f014c027870b0dfe0bc2129c05531c503fe07f84fd277d08fe46681d6843b128cc3d421780fe11dc11a41fd82e20cdcb8941e1900a202c20641d98ab215a43d941d3853a529a096c343208501663f0897080af12b4146404580b201146ef87a10df637b406a8d9d1bee20ac0fa88270372379a022c04500ae02de05b800280af011402b80cd0006111c3d687990aee059408fc65903bd04565d788351759016e1558410808b015c022805b0de61c0c0018447019a045401380b109d6057430381de822b05740668003088e1c0c3d7866f0de619d43cc811b024a04b4a6f836305565dc4a4481de80b7015c02280cd0006111c38187050f5e1bcc02d81b3011a566407d92cf07c613ac301817c80b7015c0ae8045007a03343d086fb0e061eb43388673022a046cba6811f025a0984ae885e103b214542d0848b0a66016c0e980d51db5076600184470e061bcc2b185c309d6006405841d3aba20984b6b815d0006111c37d87030de619c43cc8db52b2e158c1c385b90eea207c2898a3a825b34946d380d51cf9016e02d80cd069e2aea08fcd9f01aa384a08ac0570de61c0c0018447019a011401380b109d6181cae84057808a01640668003088e1e8438187ad0e0a1ebc33786f30cea074c02b8dfb01ee38d406a80e11b42389c027808b0d66046c4fc94d729be6544712810b09d60a247118e2b07d2047c2b18e39025a098497684531c8604542538e2f073e38cc2d183c506ea160c5e4412d9c5664c47469697172e0fe4542405780b2015c71a40b7888e1e6405b4057808a016402b866f0cea04b20e9c04500b2015c337867503a638d4096c0d501c23684713811b03fe537c0df812c83a701646fd8045019a000c3d087ad0e0a1ebc33786751c6a03540708da11c4e022c359811b29ae537cca88e25021613347118e2b07d2114c72181151c5e0e7c1ba83c517a5047e02c8e230d66389402b87af0f320cec1b1811d2a76228caf8836d2ec9046e01e86750ce62932022c045019e036c02c87a10df638d46d88ee1105607d441381b91d7103063ba95b4808b363406a8d71008a362c060862d00b619c4339811b094a16e4243411b8006111c6cb8d750f5a1e646c781171aee07fc2bb41178b022aea060c0451b1635d402c8d790f421bec38187ad0ce219cc06085a1094a121428a8d9700b235e43d086fb037265146c340c19b2e1e8437d87030f5e1e9c33886730f32122ca1d8d8d0a2a4d8403f84a503724d046c78d871afa5be42c0863706ea2fda022cd750f421eb423180c11ae603cc6cb85a7022e161c001843908c601646bc87a10df61eb43d78799008a08746b881b9036220ccbf5864303e9045e02c8d790006111c3d68799022619642bc41138006111c3d687990aed03066ba80c1000610e46ba8d8d01aa35c40ff8d7701ee365c27d804480b30164b5f40c18b0e365a02cc11f01be015c00184470cde19c433a8799007a537c61e99511ca2013c04586b31d564cc473380f100b219e477281130236384c08b84f3038203046e88eb910fa0d1447292fd052e3a4cacb89b0823719d433794df1ca259d46e895750512344208bc0df1bda047c00186750cde537c72880590cf23b9461e86b31cce013c01e808b2662654475580cd0f421eb438287af1c260fa40858183022a3ae41cf8375078a2a2a08ac263007a1e843d686710ce60b7c57c9793258e05842d0411381be19d408f866f29be394461e86b31cce013c01e808b266203c4ca88057019a1e8438287af114622a443d80c11bda57c408a836d1d720b7c0df80cb273a0fa4abd40c19d5600f4089405981be19d408f866f29be394461e86b31cce013c01e808b266203c4ca88eab00ae030475c8059114622a443d81151bda044e17c84f32dc237441a28112822b015c1ba95f080b3078402c81fd0512595a060c11f0182098406f86750cde537c7288c3d0d66399c0f0804f007a022c99880f100ae016406687ad0f5e0b7c0e0954d037e2be46f6810b05124bb40fe8ee1094a228c76d88810b0204aa060c0df023e30f43598e6732a23aac33a866f29be394402b80590f5e19c43cc8e9306c60cfc5e0971d114a237c1d58297043e3ae416f8b3c808b015c02d8044816f1eb42bc40a78fba0c8ca864045808a04aa02fc43908d50176be98128808b221c484846a8007017c001805d0abe030402286411de1017e02f8045808a000c02e855f0ace16b438186f309e2074c11f8117014e3b9474480b7049a3a92053c117008a04540538251049e39ca08ac0030ce2127c24a81d91da2227402a81152609029e05381d30236569c06040a7847e074c379800300ba157c2b385ad0e0613c4060811b029200dc02284cb014e085c0cb82f9093e3a0cb4d8df3049e) (ReplayFast.packedGroup 6 0x6c4bf49c580364d2225ec01b0979270e00d93569383006c99849bf80364b524dec01b258d00ce00d80328103006c04049bb8e9624f24dac9b50d6646fc26991b48d67136435949b59ec23d7c2688f5c936317ac55149af8bee17b464a4999843e26624d6d1a1233e13f47de48a9828a22a24d5cb49083610645e849a9812e13223dec7bd2771269e403983a93334c94999984a8253051409449818fce4d3a4bac16d256523363a088cc86cb01341b2438584a20e12456c4d5115925c630e98ea92c31ff49c146a980721aa24a6c62d19f924f63ed8e8a92772004996493387f2634a17dc5e905f5120e37f8482925712dcb5649278ec24cf21bdc5ed06f5248e20a98608c8720f4c61405f891e017a1aac7cd06a907e625281f888431084321490d8ce65f9a484c42b2c79241e305976291bf1cf44cc42238bfa088a46dc7cd297521663e6885886c71f341b143698f9a0da245cc8031171233638b95e08d3f1ff434f48c38e76230a463c7e111b5149e39f8526916f1eeca8748b19012588a454c03b2b45229e02995a09147006c25682632775199e1ae866691430934b8c436581be0d92235c14101e6161c23596cc8d831b0420083ff1615221641d8c9e90fb28cc508883d144521e62699128871b160c1c64877a12a13f484c48718c9a192489a44ab8956117c36b485da8ae5114a254855b12e510c13187290ea612dcc0584eb01d6111c001934726c60c3a1b3c7cd06cd207e04480d110ea21dc435888d113655b40b7861303a11f0e0018d8709a63ae238cc3270e311dfe1d885dd15bd1c663f7930c8db701c45808d410bda338a038c0710bee17ac57046c1aa962a1a235c871121202fc008846a8d5f09a417a8975116e5e9a345c7ed0fde1e8c3ca9391091212942b8467b88d255da33bc07900ee1b62315c7d50e7e11a435a869512c214122fcc0c90ec2109ca4345b7892e127c91c45858b0a1a622d6c31d074a2172212c02b005e05f21f7d45502f90f060a3812a872f209c05f894d0c550d562029290853744247d684fd220d0a4621f979283f31654b2f802f090d078e1b896fc80e32afc2f78cd080df1ca400ec74f0d921dd200dc01d00365ea43d281e28037287c00d86c1145e01c403792eb077d078e50f86c1145e078c420936b143101ce13483f52f4e2154a01401d803a287a036cfc5235e0b448b7401d803a006e50c801b1082289a021c3f32a160b4c476876f3115010638584ee807f2114a78401d93d21b04517807100de0f040f1801d0bf2284a00eca1f003a01c40398677293a1b5a00ec04314261c64036801d13fa00fcc0a872b07de272200ec043142601b43a885b7003a01c40208a1527ee548411940418b6e274c00e80710d2208d40fc804080db16dc4e9801d00e21f943f48235142a01064f883a500d900fe2db89d30ea2201c02087e50fd228544f88415007d01063a88807302a0a4401fc5b713a6542c1388043142600fc02087470d625a4c6d589c90e3219a43fe88ed27e6259cb6384af025a1c3414d8d6c80870104021867a83f31fa421293f483c7006c513406d843e450200dc06d13d2611c4e4868b0f9a006cc1987a50f862064378883308261ccc18d803f00824a449608a19140627f4b9189b480db0cec00d83550f8a206439a872700e201cc36d85b713a6284c4f489c9143e286435e81f8803701b400d840513f901b61f687c30b6e01b435681e313a627c4a0188ed12c6239c148d49d1429078e3e1835500e201cc3f485ac80db1f0c00d85b7081245cc3bf806c807b064c0bf8f2880371f0c1aa807100e6078c40f86d700362054205803d0eea01b643c8a18807b16dc036803d008201c438087510d5d006e00e80710b6e207c11a829103c6006c1cb887b902e1cd420543978f8601c403783c10f3a5ffa00dc7c30fd201c403783c1003621ec40b879d0736581c1cb487ba72a1f0a301c6f110550a463e183550b6e0074038807304660a443f297b30b5b4dac36d429183c601c41f687c306aa01cc36b82910e4e1d443bb82f30b6e274c50a89fd13e20b4e13882d285230a4440a85b700da01c418b81e30f86180c01e80410b5a102c15e8701105521e63018878852316dc0368071062e0fb43e18355007a01041488735057a205c38098c690f3287c4238a0c8523287c50996490521078e038806f07821f0c2db801d03c61fa4a90832f084a1d5cb1641e3880e0d5440f8a1f142628544da89e913e227243dd86b1063a0e940f142918b6e274c50989e913920a4450c4873865e0e7a42ec7c129f5207ea4e87c28ff31f541d3412d825a47641a2903683f316dc036804100e20a2417a81f9062645223e1c6c1145d1c4610f93248c07180c1aa85b700de01b403880730e22278c4d7869d0db61f0ca1289d68f8716dc34e89df0d7a1b044f3940913ba00f42f693170c121cd47c880a3138d1c4634e87c30cd232dc38887410d8229d4a048a591002270ca1293172e6e28d439a83ed09665c944e847c38d8226d4a128a2f281201c403983550d3a1b6c2db806d140e280c50c83170bda1af498b860923921cd417a89c88ddf2004377477f8e4e1d443bb46c1b21a289c3608a190efe1a74506477f907a287a36ac41904e2604a360c83b143d1aee1a0901c8d6713548d845d78bae05f2096c33f02591abe18b82bc8d2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea44058bd518660dd41b8989b1cd2532c74a4b479012202c30a8b471796106c5a64b47882e10645a34d8b8c26186c64b4d898e0e1bf428a8d009b0f201c4048c969a033b8c3168809100a361c41cc8391a01361e40394129b0b361432a93f09b0b3b8c3208e3682731bcc38184ee80bf13f409c95ff00bd360631e8ef2849f012c0238fa8848b3604122824f048245da122cd8122ca09148cc4d8184860944126916e9afb091412890f6868b43ec121911086830d041a2914a9af718b441f85b29aeb0b6c12a823283c705041b881e31ae35d841d54d61a9b200ca4b7c453033225ba664ccb70a5614946644d59831206347834453a80e114a006c2c900193346281846a999b33346684d53892213ec2354abb8a062aea57fc37915fd2c0e55587a5064e34cc6a9936b1605354e699832710422a343b28aac9a9f185456b4d4b953a17945514b03952a1d945814d3588aa00ca699c329152d34a65528845155d34965558aad1a3b211c5524d118a7651dc1494d0f8fca20b267fc1dd061d33f6615897317c933d63e686710fda5862679c4bd265d33ae203928699d31f34c1b4ce78a8616ec2bb4abb819e11aa0a8c49d157505360a6815102a64012672c51f1251336e0b683cd11e225e266acff52156064c797472f8e5e246a669d121208a05fc86d4cd1a16219548744ccd8c7a19048564cc59ede134c8f54c09830a05fc82a4ae984da12cc29d85cd128a3024335878f198a2ba2357c21f0d5d2b6656c861f15bd2fe601681248fb31f743ec87db17f1332e2958928998b05b495b989c987b435c86c84d31e5d30ce6228611189530c60c381812011302613687232f4229b467a4bf7882e1b725f7c0e701010ce61de833897a35f240be46858d0a58825e4cf1b1ede0d0c7a848b991723e3c78d818b1e6922e645c90ef03423ff245cc187031e41523b3c9451292245445d939909ba5e9c3b388b89783014c12c80809143053c45046dd82da0fc4b8386dc971b14ec4944b77877a1ecc19cc33902f92dd6136980c8e771d0439f873b16ed2b1630f86211589194e32a865324a12bae5c6851f16e92b3e295851d159d2ae65758ab90a3e2b225d9c66914692e5e20d8a7e971f2e3c3b9876f21d52e3e85d876d217d2dce3b791c0946b0fd451a4b498df21bc4c9f4b3d807600e401a8f4a96632cc49098641222d2cc631e865522352b8e0b692e0929b33cc4a64a8980320d6c0be494d95c6253469a4a3584da1c8c37746818d02250a376d279128205b454485cf0dda28d24bdc53b12f519fe3e68329080a19fa580d151239a0d0c81c4af984e210641e54a13898a284a57ac7b30ae2111c0014337866e05c41f24aef8e8e60a2576d04106864552573c8012e81212612f826506cd0c96192884895c34d84216870b138a08aca0c499b8436266a118c6c730a104d6118813495a762d42ba4ad18b72327a3a1c7430e7a2e3a565c7ef0fda4e42560c0ed054a58aa55ec00f06c60cac1194ab5806a03649bf4a8b8092467424994648eff178c1d88ccf09961dfc2fb84f28783051c2da93e307812a262f492e6950b182432d4a8398662d0c20b8b4a8d37319c17a8b5488fb25144a4805da73222e2007c32706c50036120869b10de02f4006800f00b90a0621594c6826b1d64925847d019210b4178828104fa27f401981352f9522f620c95368f2312cc2f685cc8f17096c1b14421907a20fc65b842115090f3e191816d079d108621086e68dbb05b436e46e78e4e619a372c16d29651b764d188ef07921e443c5442188422a1430a89a30dca1b743738671107a321c6148b652a8e1d2c9848be28dcf20f45418cb08dcb18544d1883d150632c454284210dba1f144d1883d107e32dc39388050ce2321c5118c290fd6150caa3827f0f662f8c19b83350fba275cc4a8c788dbb1f1441e883f196e1c9c40294930c2a268c41e8a8311de321c6588aad0fd6150c338816d297110865428615134620f441f8cb70e4e178c54188bd11de18b441087db0a76612c41486e70dba1b943a58977128632c4ac68b650f8a206455683ed08422a2461444218e4e20641f687ff2c721084a958bad17c62c9c18e8d530bbe3572544c16d0f152a16316882130f92a0e3a1988e8f1714bc1e5878b31b529f6402874f0e4e1c3253ac16d15a92926be489fc845308a436598248eb71f142bb447f884a0712062c6130c2a18b46798a4916fa10b409d926904621d6ca94847f13fa0314c2c4a6188062982536c801312529ae535912f03224452535c18503064832533c9c30889299601a8039007600dc80d8f0909ca405a530c20f24fe09e4398977d2f3129663428366949b10ac9ad4a4b8d5a4dc251ec1db03ba02024ccc41b133128e613692b0946b1e441e64a2f8eba4d42513c14506e204a4bb092d0923b1f7c23487450c3a12d429d891d0a0913ce1d882fb1a65006e00d84f2943f006c9d34a19803650aa50ac01b1581284e00d97e0870f006c1c34a0d80364a2a2a9c01b0aa5281e00d973c9407006ca7749fd80365f124fbc01b2ce527c600d97e893df006cb3849ed80365d4a4c7c01b131d27a600d964093cf006c9354869803621a24f1c01b2821277e00d94a893bb006c99a49d7803656124e9c01b2539274600d94389393006caaf454f8036153a221c01b0885271e00d93ba92ff) (ReplayFast.packedGroup 6 0xfc41ff8c2a976f2edc1fc8b9a815702ac056835e9bf34b4cbf2840c9bef15142a894552d0537ce80c90f303263d326f8d0eb242a064492b4def853a0abc3864ded95f637ae6f58ded1ef606747c84ded8332066c90e4deb9e9244740d2913e9bd30d7c0584cd799ae37a40ca819d20ad37a690e81972085335e88e9013034644fa22bc9c308ad32966f48ca519ae3c1c0d2900e9bd337a40cc8195033a3c626f4d7a3032e066c7884cd783465e747a24ca59e7e5e748034af788560722579d11d2026067c7a446b58d7a1ad466b44898ec61222567cd8f19492ae63b18ab9159e1494559448995e62bda159c4a509110a7e14f82b29bcf0584a374de3aa6656d42e34ddf8bb2377c6f0c42508c1377e39b84f09bbb065c0cd8f1c9bb706847a44dd9964e2c343b28b129bab0e546e98dc717c5374e63c851f18d1115e3e48457006537366e6922c9ba31f24afa4dcf8ebe51e26e6d1ed06e2426a6e5c5e51929230e5b38cab1856640c659827111850ad683991cd06ea45c200ac2b500292aee37b97d4892b125455d4d019966247464a4cc785ea2c3459187d3162524068d891bf23723efc8e08f5f0a062402533ca6700652bae24d8495246d01b61738cc715d634040364dc9a45631ea6abd73f23952f565ea92fb2bc92f0e8f69161068641425dfd1351f5e140c8964bbd8c7e192c90d46bb95f604b435d914e92d325a4bc88d56976f2edc5e18bbf123a2ef26e1c04d0096011c7db4db9854a0c426dbc4ad26f529e6a3084ad1b751b0e01b803b006a3c520f3d78b03ce36da35bca790d8516de35b85b71afb4924247923e979701345e54ca59afa3f8c0a2900495f72bec6528ca885870b0c84d4d559b86050c0a790690ee241f253cc0dd14f11b0e53c80e101b23d0a35fc511094a36e2021cb5518d62f5c60c8b9d00863192295c5250a56316a2dbc4910b6d1ade35f86c30d6e35526e3cdc723b642341b9917c9b8f371c83b836f20c9371e1b8837522e914e63ce85389b8b37042424dc38286053c83b49c1821627026e0c67328092bee35e8afa9b7f1fa4a4b8b5f81c6022c5af4dbdacb259849814db1809236c26ddc6d90da2097cbfc4db98eba14541b2c511097e121a0e8c0df03a2227444f885b06ca16da6d9c0491b65017e2c3805e97ff03745ff4d039a062ffa6c7c1491b1d340e0708d0290cb098c61944d9a016158c89940118076216c43284d92eba0044a474db78cea1eca6d9c04d0096418a6d8c04b008e3e626d7c05304aa0202329c6410ca510e60a684389993036c06f8daa998f1d8c6638cc9193d093e893824f068a215a6bec14b0292050482e43459afa0d125f7c04f17dd36b678b876d1e3936ae7a1876d1e9136a67fc876d1ffd23e62bc8ad311f202026d3c76d20e111ae28f852920de46ec23591c69b4b096c13083609b473efc3b68fc49b433d943b68f5e94f329e406b80df1ebd29e679d80db21fd033e53c8fab019e3cea6cfcd9f1b42036c06a8ef89b433d0c0678fae9b3f035c06f80d11dfd3666859876d2159365e7d7876d1f61094612884952ddd3646805876d2025363e0a781431fc9351e02780e301012ffe8d98bff1f7d332635a8d46998f332435e8cc6839f0524c7481ce9b1b43fc3b691029b1340a43b690249b0f096c130836694f3035c0688efa94ef12b42e34a7394ee29cc41d8a7896db2db4420919293ab1d8c4ea4d8598c217ac6464a778ec635344208a76908b21145084d818de2593a6bdc7cd10924b0c36c4d3b8d362c5a690cb2705ea2d924eacd511a9a20ec65e45b393aa0bd44e543af875e16ca5b6cca1108e32f25b5c51f18e50bdea7682f695d71d8c5b58aeb16d9340e0698fae9a03340458b851f163134063b182f50d36147c5ab4c338db264140404c0580aa128c0404bd58292073a422c84514552f2e0238f9c96ff034c06c8ef882bf05240af4b5f8d46032a5a6cb2105ea2d7a50bca170d6a288a5a3cb1f05ea2d7254ac101027929d63b98f8a944f03dc51349c78ec616cc6bd888490731dcc828479795062da237ac729270d03160628d848d0f18643088ae48c93171c2be8061930a54f403042ed894a16540ad85c6818b031431e82ec870f12b43ba42ed818a0e1c3278eed0c5a0bb4a0e43878c923602176c8090e0e1bd4402860f0abe533210bc7a90f3e055c0b285a0818b18b47718a95018a186430a82ed0276085a176cee31012201c38386fd1016253461d93610a2a2dfc0dc93ee842f3b8c0628a9510121ea43cf87070dfa201431685a70b42085c28a8838842f12940b287ab0372039442889bf2699031654a8ee31012201c3d5879f0e0e1bf440580c51866312c3098c390276143c28a821708ea0e641cf80e505d903167718807018a3aec10b81b31c2a361c3098a74842f1c1c37e95cc818b2a5440387ab0f3e1c1c37e86f50f2e104c062850f0a2a03949b081b507320e7c0b18257137e0e1c4de8217094611d476e8ee703ca3b1c34395651ca619e469042ed82c626fa062cee30c5a340c54a879f0f56104c7ca8809100e1ea438486fd10a204ec9a681630b4e168412b84a5070e271cc8580e51cfe0bb411a8db305961a440628d3a952b34046c481b11c2a06d40dc8ebb1dc62024403870726c22d1c5a68bcb180a05b454a4bcb900e10545b44b4d9dc62d1c6f78809100e)) (q (ReplayFast.packedGroup 6 0x21d65c787710d6e1dfc5ea88388acb218c2064099810e218c29c85312ab220ac37885570f9a205c04c455790d61f142064539810e12a42af85390aae17eca4f948d080a37822abc5650abe155c40b86f1106210ac4354557810e14e42af85568bf719845b64557b02e33a4ae39935092a607a29cc55f0952021cae3955901325234230802b005e383c06584958cc20bba04cc6611c69021e043816f0a6220bc0d9808702de14c441586ff0e021bc441781b90a72527415985a90ec6556408c87cd0af2205c04c854911fa38ac5f58e250db6113c4208d01191105be32c9632823314c4417882b08561bc4c33840c810f157c25485570aca56fc24a876317d2021c0d9882f10621e9437886ff1af6205c2078c471bbd021e5f4833b0c5a571ca4e876311862034a2498470da20c4453a8839168e2e3c0d0808701ea122408c887510fe22344a5816f0bf6172c26a92589187605cae3949d100e1d8c20788c3275e35ec3d289911055230e2ed8c4710f60bcc7158beb1c4a1b6c5df884111852fae5bf876d089e43c47c8818720ad2fa6ae38763065210142018d7b062221ea24ac165293a0accc0b95c70ec621ac215934f10c620c43d28a9507b605c40ba86f1102e05e40d888fd077221ec95a85291b8e2efc84b8fd91f0e41349229255092a495a5dfcbbf1c5617b45ee4bbf97d221045f5452996fe14a436d844f1a7514a66e9852d0a521db492f924d20ae3f8466890a096ff147c6e9487b94ea20e45a381a11c5521ae43d840c90c710ac426d34f10621e94a8f4345900e056cb019606849f10ac20640cf96fe033a054cd9f1b5644941a2824f109a218c4358d972b5e02a428f8bbe9c23147c54f4d738eda35ca1efce11030205fc787419f8ec638943b68773033e5dd4717433987be201c2188338891f482470a848f240538d671a8d289bdb37b471549b5936a374a733cfa11f763ecc0a186a89ccb0fd41fc8b289cc721a41b44e5f9c562bec66b451389520874bab851288af374410384569cbb395c3bf4d999b3241b272bca75032620e272aca750efe20e40c98d2491fb12b436c88fd1b6e01a412c81ed08ad394e3b687732351394626884d50eda3e0a727c65516d5392606d80e101aa3bea6e5cdcb18d50cd60ba8335006535f642e8c1895d706840d28e49208507460e893d515d635f2726d0eb1f4e13f48724225895a1b6412f82249c97068c1d8818b215108ce0f482329c931db481d4e318e6e0a8c386403d807a49da3b8c77f171e38c40bf87709c8f159c2744989931211c40c2819b1e092dfe06e8b7e9c5341343b990269b5b06840d18f2c833f38a46d68fff033e3cda6d6c189031a36b215fc737057d3916207840d054a15ac1b34e37a84a2db2681c6f12c5d2ffe5ff8d029b4f46fc6d380d31fb12dae5b58c6081ff1db43b98655236e46f407f8fc49ba7374c4208c6a90cb03ac4324e2b9a762ab270ec6db089e210428f8c6a9c03387471b4df99bba380488c4da79c5646fa6d0c7731b4d333e17d8b4681fb049407e8df894eb36843b78a7485f70bec6674d998ede426a6c8cdab1b32061c6c84e4380d6019c2e34e3f8f4a042a71ac2fb08e13626af288399b121dbc41c4d3b90822aba1b5d4cf06d62d1a4dac77313692d1e69d8b469c3b38d470e900a81ff134c07f4e3b85565dc269dc7731a7538d671a8e369c733efc3b78fdc9a771db48e44b47a37e1dbc92b496f84be526a2f2c763168e644c2f28d3a8ee336243b8883888e325bc2384e37a1ce41340bf91329c6b065c0c28ff89c632e3c3bf8e3102fe1dbc8284cc3ad0a330c3b78e7c9c675f7c2074e31a17640940bf90fe9c4b41347c3818721cd363655c8d608eff4b146c6436b85f60daa1d8c197033a06147f9435186a2526a1b5c3b106d61dfa70bce171c6206747124e319e7606948804e17a34a43f40cd8f58833338c470b8f0d0332408a718d0fd1e76067c80149598eba104420787cd085660bc961870b12b104160ad813d0b8e04145694e2f9ec246940c690bc9c57425c8f491871fb200360a2800c9c2f064c0ca8f5880831be40204e13a43e435490e86291fa122a692190a123ea22a49264e0f8386385c0e34ddd9bba383c7bb818121a1380e0c881a51e4937760c1819d1c0535e66ee905703263e42579cd7915e500f6709803d03023c32714d0d52086061c7bd44d989b238a478b81811ff138a60bf81931e6113668568f43030e1362142c2850195389e379870309d535865548aa3153e24745504d35897a34d45334337aca60cdc6b04e2583323d82711c3d5081d333e1d8836b15bd2adec8989b5156d13ce53d82f514fd0bee17d84f30bee17bc66749c18f5e1eb44e04e21831242ba70ec18b2159386607c98869c2f056cb034e159f9a484c904908319a240ea00ad2e506c21ebc00a400d86e6003216cc2d9062d2f2e0248bca95d7074457593d49ab309146d9885a99d3056c54a41e799d2079a4b7c9891ff6060478c445392de114c6ac98031fd5384e01e8fee9c233cac0c98ff09af35e147bd8193208535de03f95d69ae705fc0c08f1c93231bc438086fb19d20af227cc9911af213e46b9817f1aed383e0cd81851e59382670481d89c1b1cc4b274e0986a6379a702c26317dd380e0cc8f329c033d140c690ae9bf75bb471d8e2b032237ea5dbcbb71bff) (q (ReplayFast.packedGroup 6 0x20e43bf84a9032e14c4417939d16be06f45ff80fe868b040c04180e9027b056cc0b96bd02790ac63038de2840f12b49d741f78a8a17820f1d53925e602ca096c55f0259073e1128677016104b66db86d10ac252d2081c083293a1d8cae38103025a08940f181cf23460c446f182ab1ba22bf43038e5e83c7059c0968103302e0efc0fb8d76839f04b408194250ec652741128e2b039e0ac43b841cf825a040c0f194251c56020c3b1949d044a571c15994af040e13945ff877f039e20e2103d4251c561d8ca4e822519ae513457d41e3825a020c08c810303c6081ca12824e85635da43ae84b7037e1452127c40f081a0ac41b34207a8aa56a208cd5c70856046457b41e3825a040cae38083100e070c02794af011627043ae84b71c62535a0ccc2070d1d04b60418199010605bc07481650206571ca4e8763284a093c0d9882f0f2a1e943d18531044a2b4c22f83450a36468c18b8daf04c2361c11e8e2b15f604b485091f520ae48d4ac781e2825b2bec0969043204241247cb880f0d760b4459f412d83464804845915723b204b40f14345849e06cc41781030a62117ca4e976905661d8c112808302de20e457d83451c72492492c909b0b0e140c63743458ee64c3c6d191bd20e203546a9424f82065094041816f2b8e52744108763044a51343b181fb06220aac0cfce2b15f637c4709819f0322068c7ff41fb820a38aa0e7c1951ca6123a0cfc76d1c26415c0c490f08207020c4fc819f0abe1d8c08198172b8e020ca4e81c30d7e5664b8082b300ee033417780eb0cee5e54b3082390c5a20e43bf8acf0b6e00dc6ac93dc833f020c4fc808302061254acc81c28207020c0b7810303331964adc416fab8e06e408cd769295d040e04180e902ca52743b186bf0566040c08c85c310ca1b44a3f8bc12b325124c6f886302be38a46d387731ba614b42358fc082bf38ac3b186db089e21045bf922b320262ac8704119a93a1afc159808301d2040cacc953f31be2bf471581051c760a9c6e88afb0a5237c2082c839168e062c5c74103ab72020e08195c70ec6527404182250232378ca12944d0c0e52747158afb020904663b1949d010608940818e5d284a38aa082cd79227e376c8094103ab8e1d8ca4e8083044a05bcae284e92bd220ac41884a90f2a1e9421595bf2932077443d83170622361c12d840d2c9903fe5ea8b8e817f1db43b9930f0c523f12054c5cb261e496204ccb7f09aa2aca041c0832b8e52742d48763013205bc05480bf293e631430481bf299e378c35f8e5d1b1902fe3b18099302e02a4674808302de15842af8281293a16a405f84ad299e4ebc6db86d128fe17f435b83612c9e109437886f712ae20c4b3d81bf1c5606643b98bb7091d02fe3b18099010605bc2af95c7293a02fc18896611c562bec57940bf813205bc08c40a9810602640b7876308a602a43048d248153020c04c816f08a638aa04cc0832e6a03fcc0b80a919d2020cb9a82812b8e52743b18165036606c441788312ed21e543d287a30a621bfc15980bf15a617641dc95bf03ba109423080990db24ebc6db825911f638ac3b199011baa3994420943d135a31ea04cc6f10ec60264a7b86888153020cb9a949d0ec65564054867701fe527408180872ed1040eae38e2b033e22e436d844f1082322430e8c948153020cb9a949d01525da404380fe8153020cb9a80a901ff329471540bfa5ca520c1b440a9ab8e527415980832ab25cd43b180a9037206dc04c831101da0c5c12d8dd10a5238ac57d8df08153059404197352b8e1d8c41788312c8a1e543d186f10e022b4cadf81dd01020264ade8310813329d45a38aeb1c55020ea4e876301064e74bb487950f4a1e8c2158099017e02a40df86be817f157c2568dbb1af61032054c08330ee0264a4e9769010e10ac9ce87a5302e571c3b180a9067602fc3048de30d6e20e472e8b8f1eda1dfa05fc33b0c1e223431686b7107239740af877e8153020c04c949d2ed2021cae38763015218246f18e548153020c127976881331d8c041875d293a4e74298939130ea1e8c3ca8ad32ed2021c3d298170cc21afc2878e43299e04140df86f72eae12fc085881708ae2562043c1b90d7d020eae3949d0ec6021c08180ff0676020c30494cf1bc61adc3bf88391cba073a041ce2b0132040c0438539302e33a43b1856101fe0d141c2840f05125274368833b0566571c72e8db9256a2234c6b832d037e020c2fe8de281071d8c6cf8db30da239742db86c30c1e18b42e29765159e05f40548083017e37cc3548afb231502fe5bf876d1cce07ec05f43858ec6527436895c70856635c08c4345ab8e5274a1a8e23303e20c403c8d8081ff026408187630ac2605c6748539010e527415995c70b520d14a4f860914f20bbca678de30b6e607c35b877f14ea06fc72b80ff1ac10d16ae3949d0ec664d4c0f98d70cee04663bf8e571c55040e29c80870a6220ac37881030f9a205c2fd41038a72046204cc539010e52741598863013221fc2b281030bfa2db2081c763293a103ca1a86d10b6e0cec2b085e30d86605c30785c50b86040c71584f90ee222343d2882f068a13643b88d911ae63324bb292b917de363c6d483df1b6608f49bf819311c60e1479b4103b02e070c7078103111a1dc4715488d9b0e391243fc7632b8e527430494cf1bc6) (ReplayFast.packedGroup 6 0x26ac5ca430186022b14563862315ad0c0656e8ae50c3a2b52082c6b502090ac615897268567111c00182e505c21382158c2b10c42187c67742b199f2188c68a4251832e05fc70d420d841a37420e7c1cf04a206140cd8f3484a342c40c78f46848b0c0c1808080808f413c8f590e91fb64964923814b01ea011c1284225844a2bc43438adc844b2b643438d4e833b089412290b1033a43ba122c183032244f2112d11b21a6061490d41fb83f60894122900f03063fea122c3b103223faa112c1fb1c96065471041fb83f6401c1d8903e83f7392c88c817f21a1078e0f181fb2162062c80841fb9812065c7fe41e3a1de41540bf913c83a3390477981851c3d073e7c790ef030244f20d2c1a50306067470d41a59d620614705419fa96e08ec195836282df14ac5b5415f90f23d1209ec471131204f479281a11fd504f60c7818b1e0d0466a8d89df2e35040e26183a281532ac441f8aa481333e4c78081871f45020e0c58dac80bf00a40f492be8087026404185630ec6571c02186611bc5010e02f97690856571c04c80830ac658242b3939d0fd21e543ae819f293a1d8c05484ad044a19dc6db86d128fe36ec70681e30826040c20781bf1c56583c6fc89af00850416b718cd882074bcc0e180fb02f902a604c805f0106158cb04939d0f2a1d740b086610b8e4a9c37b84b7102e02a204cc05f2ed25274043405f827a020c0cf809901d6017c08c8105023d017e041819f0ace158c09e95b9013203ac3b1949d040e0acc0b088212b8e605c0b78311062e057cbb282ab15fa08f402f84cb2ede20c40d98e2b15f637c470981030322203c7268c7a820722a406a8fe080bf020c0cf85670ac604f404c8763293a081c0af816f01d60accacc810300bd067ec0b8e18827b04f404185630cc21d8c04c95c71bc5057eb30978f0add04f604c8763293a081c04198171c32159c2b184e90ad20264a4e82b302c204f40d988310de21bfc40b946328a65d940af413daab2605cae384e901da52743b1831103be5d94b308afd10c604f40dc815f95f6057c92b8f912486134c6e9415f833e39446e9413d89d2057c02fcafb24ae49347f090a124be490c02f90f0823f571cc0e40bf903620743ca86028133026404185632b8e605ca578e19017e12540e18af7020b023407d83ef2b3102fe04c80830ad2159ca4e8763017e12b411286d11c1a54fa05fc0990106571ca5785630ace52741598821168e040ca2a944d2ede20c40d98b8f15f602fc92492591fba172c2818c70820703a40418563293a0accacc953f2b7255644318afd02bd02a63308cce8133026437888312b8e020c2b1949d0ec602a40d98103044a1ccca2687371c4638ac6f58e171a421af45a6410381321bc441880a9037e06cc04185630dee514cae38567293a0acc3b18661299e2d1c53a877f05f622b40cd87350bca2402054c0830ac6159c27480830ac6026437b94532b8e159ca4e876302061984054836a8207026437888310856020c2b186f728a6571c2b3949d05661d8c054810528fe040a054d49d0ec6523439a86d1168e29d45c7818f156e1224054410381321bc441881b90856020c2b186f728a6605c70c8567293a0acc0b08763020a12b433b8bc1136a057c6d340998106158c2b38763293a15a40969463102e04f404c842b0366040c6f64099827a020c2b1811f0dfe514c2b38d030ec652742b4812d28c6205c0e78b4714ea4b3c04c8afb1c56069490a41cf8106158c08f86ff28a6159c6818763293a15a40969463102e605c70c8b4714ea02640cfcafb1b9a2efa04cce1d013104f60418563023e1bfca2985671a061d8ca4e8569025a205c5a38a75171e1b6c0c78d3a823f20c421581030106159c3b1949d0ad204b4a318563102e047c0d98dec823f020c2b1856709d210ac3b1949d0106159c2b4812d0ac6205c159811e825b12b4b2786d0823f5564082c15f168d040e041949d0566158c2b488170ace1d8c206840f02420d74a1a82bd15761b4413d827728a605f453389b701ff2d1c53a818f171d02ce1fb82d28107527408180832ed2070435f408381fe040cae3815b01061d8c082819f2c0e009c05980eb056202c2059c11f0ec6020c07f81032b8e52bc082819f037a52740ad9607004e02cc5ff8b8f10721dfc7b6833b029200dc2af802d0566605c096823b077251846e182450b6e4e02059c225016504b60418103020a067cc0b811f2b8e52bc5ff81bd171e20e43bf813d30623db2059c677025a02ca09ec1032b8e020ca57949d0566056c082819f2c0e00b4c0b823b1b86047c07f8bff0abe20e43bf8245006e05240e8862d16d9047e081815b010604140cf9607004e06f43b1949d039e1dc2082c103010603fc0ad80e9023d03feae38763010603fc09e9959020a5094a4e8225289a397a0cfd5b3289e33a4c27413d820606dcbb4949d020606bc3b18105044a03fc0418821105e56cc418944f0f2a16c437894af102e009ca2680af033d041604180ff01d604f408140ff8ec603fca4e8225020620e40fd81bd020a52740ad9607005e255c078802d2b8e605c0db81c1047619843bf8bff1b8635dc2e38149077e123412296ee83f71d8c07f949d044a040c41795b310621e5467486f1102e07ea1a2cb5b0bd62d9a07fc10302b6020ca4e8763068a1984a6785c7168e)))) (q (q (ReplayFast.packedGroup 6 0xa74b7b46458c661912326c1712efa081450146458c8a193489d40a7a786029c5f2481d8fba2f6a35ac6b51549203e82391df0686456a3cbc72b2695192e31f864b24651dfea6b80b50122145235dc6bb196d1dc6c1c85f08edb2f7c3b28c208d8732dc629876518211afe3db94468d7b38f40c08d928d772a6c57f8a928d6f309c0b68c908d6b32342f78ca08d6732dc5f083a517551a366268765180d1a2613a875505d60af43bc81e51a3e4c0cc3c92ba8d0f504c60f8bdd06f2324a33bd04521b6061c7be4649863a106ca6e4643963e2e9464d8c6119322d743a395f88c07180c8088f47030e42c2036c64100d918a67c4904f030e43a2301c6031ffa060478d4603832605fc79a45fb8e9e12b497f428d8df61bcc14687748be3190c65b45d7865e175c1cc45eb8ea25bda2f2c1672711175e0b383b92d8a5b044df88728b6f372c2f385f118bd12b6256877c8b2b2f641d28b9e8b1f35bc62c8765182d15be1d289228acb1fbcc114561966e31549ec8c128a7300fc65c42ed8e520bb2296c70313c649c2295c6ff0ee913b626c841086130c1c184808089b30c2c1868080891329241cc44718dee1bfc3bd442f83920f540e1435188e21bdca0642ed89da1dea161c47b07dd081e613841916c50216165808481df49ec45e40118ec60044077820716da1334188991d0f421ebc1609343085e158c20597b506cd081e17681f481df0b0c1038b6d01de1f1419cd8cf102d081e5b687c50b7a150c2dd880500221d8c2f1895b102a18342b1855f0c0a38ec103946101de1f9ca289631134e36e4188840927120ce41a8816f09b10d46a4e8ab909123e2c89b8bc321d6414406b8f6c840f098c103868d0fd61a3c3d982a506a114a6b828ca289ab1354610412d88f600ca036c63d226500460368cc30ec60044036855f0f321bcc338812c80db00442af856100da12b43b18b6d01de52746dd44e7950639843cb44d596ba326c1698bde892b125c354448f82fe40ba176c83b107e2b42036c0110a5a15842af85630a52165c1768839091e06bc0db81b500da56e45c79631089e29d40c384d4891f113c09b80510a8614ac4fc8511092a139c046848f02fa299c30296370656103224ac8390efe05245c78771092a03d440f8ab91c7114ae2278e5d10ea06ec0de85112c62135626a860516d914a600885630a5a14a429c95b913f215f441c8529130a22040a08bff0efe226429545398022158c41c85bd0b76192453a8e5d030e2e3c0d9963101dd14b629680108a63061c5c7444da9ae11340e5452d8c1a2db2295c1d70c82113a294cda11b31144e07b96b689f312dc4ae44f58b1e371222bc1d90f3a115a0cfd4cb033d0cd60b8833485b3095416c4439829210e2272c8012fe5123e04b85d688e31d4cb5644618c6621c222fc14109e911463939844887b19c453e43ef8ea651621c2c72308a10dae39694c8869b19bc21e42fb84ea4ff2128c05130b503fe6eb82511c7902deba584708023004405b835701fd0b0ea1880ee816f004405b854301fe1f341a689a701dd03fe1dc93650aad011e0e49733020200ca008c0472b72011c00880ff05860bea07fc0ff0ad22db440282c11c110bee2cb81c285872db4a1289f881ff2db42dd8543008e5094a4687c5102e15e415b8461005602d2066cca318e61884646409981ba037c8df404796da004402380cd0ace15a42dd92f90ec6201440b948d05821bc437b93451c121fac2c98dbb0a1e0262077d8fb30c62b42066ce47008d026607f848909aa2ae492c404781de004471b85bd25f2077c03b80cd01ca011c17d8098808f150c97c87630f8a523440b85792a261bc410e851301fe4d1455c84d5008d03be5b687c5102e1bc49a280ee820b2ab441d8ab081df004409e80a8819f03940ef4099891e34a2036c5110b2a072a00cce2509fe0262008c011037e58c400c89f9284a271a00cc01908be60f42dd949f00d9006600881bf2c62024c00c816101f64b4c0be8405138d006600881b1037e06ec3b180b7019e20143e29425291a205c00c86f10dee5cc43f5850f0da20fbc3bf8afb1c9e0b0a067c011037e58c44e34011802260d4a4f89c680db155c3e6836a802300445b687c5284a205c15b970080232db440287c5284a523440b86f10de61bdc00c851916da20143e29425291a205c37980190e6a1bc43b18011035e06ccb9893452cc61fac3f786d1168e29d40678567283a179403b86b30472041403691c2819f0e1426a844e8033150c2c9821d1c1215e2008c0cf16da1f1440b86f3291a509440285bb0b7a1d8c07784e501f6159c9698e09080a1f9c3f585930b2e05f43688bcb00322d1c3bf8a750b6e08f46aa819b115a004426a923c89cb2db4a1280ef291a1f142dd85bd0a8615e447c846100d210941ea84f909c91296252848489f3165c0e444e7901653ca272c80b07b228643d944e19b16138226ac4d509ca2b5430a8ac689cb184c30d8ae489c3629c63e44d595e22b243108ade892b36245c7448f9c5238943b984e688e338c495e435f896e0d7a235c70b03da271222fd559293e514c0bc964b081e0d7455d44578f561ebc704444fa61e2dcc92c43ef870a2d1a161c8391b9a0b0a1d8c83b28250e1641c81a114e90daea2981791bee1bdc38585572532103a181c9ab0606315c20a8c148607) (q (ReplayFast.packedGroup 6 0x1a4a2d6c16b31bd14f64c6893f13261ff429d85ef2f6d0ea629d816d0c3a2e3c5b940ef87e203ba1bdc53b02da18745bf8b7283e72a940b7c1f30a7a10ac9ad81f30a7a10acbb48c9f03e60dec29e890908564e6ca128c8d193a31cc6408c9b075264540b7862a8a7b0dec0f985ad0e4e4bac29e939d293a571c64f879510320fb4a4f8c21167e3234a1298471571190e18293a1314257ac4fc92bb157514f60f9837b0b5a52749758727293e14f41d487c5284a62b4c1c83ed0bc6360c574453d8a7a32022d6cc210c8616b40f9837b122e327ca4b8c8d193a2f7c64d816d30e261aa321cc81184216b43368c8d193e32740b6853b193631cc1d486428d6b1874321c4b50c8519b6a4f837a8c8717549ef94ea8b5b52740f9453d875230846468c7317be2d740b6853b096a60844b941ebb20a1f943e285450c0a498c961855303d6120a1bdcca103e616b43d2837b07da2b3c21594b110e9131ebf6939107dd0dee0f984c708564d6c1bd44c783e616b464f87b70fd21f3c263837b0a7a190cbb4841317be308435a8c8d19020c8c5a3464383e60dec26385ad0fd2327c3db853d0ffa2f7c6108c8d1936320463983a9064614ecad68a9a8a7b1d4441895c717be3084209853d16ba5824a2a832304e2178c630871f272d04661978f9513de04643e697e48b5b0dec9b581f28a7b308464d8c7316ba5154335919518c1131e1bd890503e512262f784518a761f5430e846927da34444a289630fe649ba20ec66d0a7a25f21e1c12102150ea657d8c8086f72db464e41f383e62a9214ac7bf07fe204434f898d0dd25eea0f9cca330fa50945df84c7091261f4b1c872715ea1ffc0f98295193e1f14c568c81191a2c7c5d28c6107da14ec2f687bb0e46028c2598791128a250c48a88d309be111c1bd8bdf074a22dc2d6831d069219ac2288d5c86f7284421189ef2a620464bf887ed0422190a14acaf5279d07ce5df84c7091261f4b1c872715ea1d8c1e1816b279e327c47198ad1902283c5058c8d163e2e946308a9307da14ec2f687bb01461e444a289431292245445d88d3112e0dec0d581a90222037c0eb8899113a227c479885b12160ea40f98537052a0d249518269063a10725dfc4c7091261f4393840731592eee25a9323052514fe3df853e95eb12240bc8af4976f106c4144451993607bc2284ae7943e07f42138e972ca60d3c25e495382f2254c3d69588910b03545dd956c898f221464e439fae920e7a262c4c7098a0d3c01949e982f259144f44ae58b9a06142ea44899842122465148f9a7824c92244d87d15ba1c9ca7f987d284a1222412c5ed29c5122656e987d0e4e1f1440b8ae530fa23e42f198471902323458f8c61091205b429d826d09661c8c4128cdb0f1e2b9a5cad4350ada53e247cc8f907e22e9247cd87d15ba1c9c47c840b315923e6572987d15ba1c9c3e288170bc6360c47c4b8f863e1eec5bfc80331812dce0b6979696d714ecc4e4b4d92c6539a5a3c53b2559252e3d0894a966f086c992447788ee5f8a55ccc6102da12cc59b43df87be2ae259fcc21174a2f7c64d856f16b92cde5ef8b1f18c2326c5ae83230e46582a574cc81191a30846398b1f18c2326c3a28ae895ff63f439582ab08e202da57dcc8d0c3a31ca57bc327073d2bd6411987c95e7617c8ca48e38fa2238a578c27f31092bb611687f095d71d54a574ae595ba62dcc3e4adf8bf61dea56ecc9f30c6327256cc22d13892a6e6468ca118422a6c5ef4ad7a266439c0c08f86952732345498c8095ab10340fd40ef883203bc4c342f7849a0bda569c8e90bf2014c1844ad186162a22567cca107f23082559cab330952b2657691d6958f33546188f4102fe3c4a562c40d081e0cac102836693c71eb43d089e29573401479e8187214d2ade7c4904f032644d2559d27b15f12a4e6308b8d163d1dce3b9931491f329f4244cc8119463234a718c208377477c54990908127024c07381bb11f2032a0fbd73309110246a2a9599016202440fb49e38f5e278cbf54a9b86464972549c3732301034e7eb91df235a42448c0800d81a60032541c2cb05a245b253ecc21194610645ae4a7982de3272295c6f70a5529d63e8929694cf1c1c28a4a4981462f224e3d0cb2072061c7b849c1acc64dba4dac9c514cd20e67b3902b030e4302298c8390a6229d24d7c8090dee1bfc25d977e935b2db429c49ab82de264663b851d18cd04e60018447027126264ef83ea92bb2bec6539649196d00de01b80351e21252e3cc87af0f5a2bd2106c21d041a3012329c95d0ca6252a4aec653227618f4898495b8d9e1b340404925811224923b8d87d31f61dc24acc32725c917c6c7d85f0818b0314271494b8c9e18e489a486590ca322c30b8c7c92030dc409448fd938652f401948f985b60e52398cf3f031e42a20ccc7310331238e3ea8d1a8c8f37bca6b45718f4615c2317c62f0c8d230e3e696188c6b3dac79083731ea918be31a863b0c5e448231ad22f0c6a447a119c257046522b630c99249153352c2f985e918bd2236aa89553161521fe1f88b9e8c8f448c9188647246521ee60f9457183121e65d19457173921d66508aa508022c7a322c645249d21ce3608aaf16520fec5d7487190e239945898401185521c654b8a7b07ee2aba432c61b0c3231ba40fc27700650a76433980b0e02) (ReplayFast.packedGroup 6 0x31b42fb871f0f6e4aac1fc8811131a24fc5b58c9688ef11dc4584135a6c2032473b90a304a604d42914477812607cc080847707f24aac17588350bde05b44718be3082e251a23bc09303e6094c25d8477019204d49b090a31cee148e148935c8977094c3a9872907de12dc303892b25b64e1c9c88229147a02042e2865c88ef4aac1fc883505d631a45b28c870c3e14ec25986d486f71b2423b422d84e21d1c11641019a9a354205ec10115c1024e0f980bd01264dacae392eb293a1f3c1bd8c2b19122d9c63d8be51b9232cc3a6821f0d32257c4a0927910b616b44b9437ba6b6104c9b587cf293a4bacae3875106f630741fc8b5917b6320c2a983f918de2d64293873b18b90dee9ad8413293a4bacae3875106f61514291853b07f205b425d84b50c3a25d4371932689770fe45ab8bd918ea12ec2a9d3b705a5151660f83f918e20f265ad8bdd0ac2323a1bdd36b0f46527497595c728160dec60d8c250e8a19ac5a589ff178e30a460c821f0f6e1c7c2fb84b1264a257c42789612fb220445898b9b07da067cb3385fd0aa50dee9b587a328164d6c20987cf293a4bacae3854507f2149c3db837b0cd60f245eb8b550ac3087c47c940287930fe438f85f7232a20445a1898d06464a942d683c886f72d841bd8c648a4f1ff45f18c690e3e149a2a2d40b09770fe45ab8bd918f2316c13883230f6e19b2049c0bd03e6024c2a284bb19821584615462388d219ac29d93ed12e22eec4a280b904ce258c59b82f08ac332542b080a7991205b40534561992a32240b693a30eaa31ec3a484b516e625144a4933912c64e646c18b291cca09b443083cd19561e3cad88a35245632cc6358a4b130512ee04986230ac212ec6458c7d12264ce4c208d83165515862b084bb897617bc3708c6f15c64ce4c208d8316351b860b685ef106a25e499c98411b062c9a2a2c545185615140f980bd0126330437093a319121f6c63d86932672268c45e8b668dc34e8c68b86e117111ba62e294688dc31f6c45e899d1282216a2a2c1f3017a024c2a286239162312c6228c3918ae4cec2f782932672265c3de8c4f281e122461242d1a64a0b44a7a45458a8a188c3708c8a8ba71e343c4878f16fe174a370c5ef07f231f41499339132e61043de8cbf0faa1edc1d4928917624a6c59546238a8a15860498c968a8b0fe425d85ef02da151431088350dc22be45b245458f0e0fe43ed861f106a4a5c5bc44bb81260bae41a8c9284fb500c5ee422d8e3e1bba049c6e918561ba466086e919121ba4311809312764f0cc25899d24f24f0c13e98df0bfa240c2a2816b296608b45878e6506f21582116c7030e161bdc0bb875510120c14a168553097606fc175822d03ca1fc4b878a130819024e13e98df0bfa024c481496d97ca266465946238dd230ac3748cc1191225b463d98df12061bdc3858b6702d6188c3ed84b1099622f442f89a107da0fc473293372efa2ebc1078caa92db5154635493baa2a342a374c6e9124330b4458c83518511ba645886e904fa637c2fe89030126238c698876517f9238e5ed8379190d22c649086e904fa637c2fe89030126504a25dd8a1045a190a049c70b02e610b42628755085a024c11596eb31420bc44b6840f2e02238a13ec75510121ca4a0584bb0bfe22c43d695eb09e209f4a538065131d248637483f90bfa240c2a294550ed2188c48285f7106a486c511840f081a154cb338a132dea2bb2482c83518d1238e0d88ca48dd31ba4645886f906a321a3c3c83519dd1ba62c6878707f2637c481816b095e217ca0988e310de32d438f83f90cd61ba4b05486fa8aa637c0b583f918da217e20c8ab28f0f31f43b4c83518f11cee3db837a8dd31e1c8ca458d96d220d45b2437b87f217dc57940bd83e6227c1bd86e9017a310c61b8c5118921cfc021853b0c3a12d439d8b5308661a8c9cd87cf184a315423494eb12be25944a0892112621754284858d02d602e409381ca8e775274c0b8c2517a6087c992895f1282029414940bd8dd202f46838d2b1a7a1a4c4a493990e76571c5c9473b82da25ccc0b8c0e817b571ca4e9817017a34bc68b8b831a4e217c5fd40bd8ed221bc05e890529d6257c4a0869314b61cea482cd39181a05b434988f112e502f65388d41017a3592437cd0b19f634145f9885f82da61c23b4cb8916f6279405e8b908e77325465980bd18f51ba66158c891972571ca4e98170e7651544018cb318f62d9c5f28c6b0cd609c410f87150962217c994932486f70dec35ccc851082321a1bdc37b3201148e6128bc718362d2c374821f31e50dee44f83f90a46605c35c8cb718ee1f543db8be106460dec64846b9b02e571c420949d0e260fe43fe8a1d0d721f8c29346b998022fc405e8c0a8a47227c291949d2b8e32dc3db8caf18ee2d8c3359455232a319a291c3f9293a148c3f195c70e261ff4420852798f22d946588271082a62fca014523b02e09ce4208be2817b11a43a287df0cd614ec30e84b50d2625144a1891f12c624bc28485050a4e49bc2c4858d0ed2148c35c9191127613944378273017923ce907920b0b024202104c2092dd5024e11582e901260bc244fc89f1aa1238e48186ff0fda5f5c3f698df0bfa240c2a2817313ee08bc241489f9a9a21d64ea8cb890b731ec3498c948dd3306c4898c1e8d2718745b9466d8e3e))) (q (ReplayFast.packedGroup 6 0x1ca427844e5af364d8a262c469123e258c284985d264912ee38f8b1688fb01040f9847d0446325a23ec04103e6088c17544778c3a20043a2862282330ca4211991702321a2cbf889891a6a0484c9142cd82f227744f342098e9e1fb438682cd0d4901060f9804100ba08241e58afd0d3a1d7441587952932527441884132b8e525ca0493172e6e1c3c1f68c251852309c60f8bc7162630645a58cc7100212cc134896a879708246168209183a07cc020805d04122bf42628c191626028c48b8609262e307c378861f0bda11f21ddcd95264508260f9805d00820824a04875d1056571c3ca949907762bf434e8c7f16362d6462e8c8507ea0bd425d43bb8eba20ac3ca94991062104ca4e95c7292e2bf434e83bb02da0f2c1fa8b25164e2c14586987116450f2e0b683cb08ee2dac4a493990dca5344586447798ce2f5c5aa87d318c90f2e5938c6908ee32da1ddd49d2b8e525ca0483bb17ba2d6c6478c930d3a1f4c6484209808207cc34e83cb0412322a25dc26d2f4e22d449f92a5256108261e581f300820174499820915fa131465d8b2b18da11de38b826d02da2dac2f684b301461d9a1e5c1f300821a740f9804100ba08241e58afd098a12ec23b44c5b176102c94344bb8412187c57e883b18ce2c9430493170bda028c378847d8efe3e3a23bc16d190a317458d873d0bda01c62598a3507ea01c21e5c1f3008201741048afd196e321c39e816d0b92509463484bb164e12cc23e420984124aac34e8c9087770fd458e4209922e324c41d8c9680bb01040f9805d0412571ca4e9817184a0ea41dd869d186a30fc5a78bcf08d218743ef853b043e4c944af8965128224c414985890bc654b21ddd409183d0ea60218a848413017402081f30d3a309c0f9804100ba306c1d49425262e1cd46168621107608221d4d3170dee240c60f4209988230bc1048b1480bb01040f9805d293a571ca048609262e1a7457e97370de21c3c1f688310826196c02198af192205b417d83cb11da23bc27293390d26348a17dc26d04e22c1a104c53b19c9024e1f882fa80bb07cc0208093100a182434e805d0776342469683a9073a1b0c59a8cb708821f546b1866b08d21d141048d3f096a1a4c51a8945267233844b188610d2a58546ad42098c120e7434e8823120605cc10443a98d3a0eec6968d09178a0fc465b87d50752527c69f43bb8d3a18243e283bb073a509498b86f7120631dc3a48b250a8232445d98c6684131bfc385842d04125c7c23b42b182da14ec5c78b6a80bb07cc020860905620eec1ce98b9262e1bdc4818c7d0e7e017439f8d431a622ce40b684b508fa1a4a23bc42d2dd61312158c04103e61824a4f8477073a509441d8c9318f231a459382b10a3e24a429d8c86898720ec6434441a4d2579c2208cf488ef07cc02083bb8c121f144359736841310b410484c4863320ec6494291907631e2049d4250f8a182434e80930632527c1488cba86330fb41fa98f916490a46103829117022dbc4128b86852331dc64286b710bd024ea12809280bb31f46458c97063205b425a8693073a25144a4805d1655024e30487c5293e0a440498cbf07762df45c28b711716147c3ea853b0c3a0ea44948b41073a2c221ddc8df04e231b438a9449192e32b433486ee8633322c64b8bb105f71f541d4429187da206a049c8df012509f641d8b64812720ec57e944919522c9c6348bb3192501c63c185d28083010461580712b8e01040498071292e07cc9558477315632245b38c9518d62dac4788cfc845b1d4cc7e89f914cd07e64b48d68826b0fc4491407183e6024c0208070820314440fc81c2817b28dc15e40a783922a540e34071a55601c4bb980a7026a02f40ee83b7085a1d84064825326c215ec73b85112b821c1c25f836505224e4449389572efe2b8403f9543063236f417d40a78b1e029c08040bd885a0324b9981c7017a0722038c0710c0e08b443a83ef27221bd2116c07104a6181c25b8759125621d44688660820335046018d4480e34aacc558cc119122d9c64a8c6b083217b44dd404183e6024c08088070eba525c13e936b04a6571ca4e87a50f9e1e841168041010e01c461487b7184a19ac2f188070ffa30745e38c191696307c38f87470a7612cc34f8b9b0a46257c4a08911109e25841dd978110222c4c13383ed031a1cac2f58797172a067ca97935d0616130c14886d72cce111c4da85c32a85148eafb88e70a46308a043d49d26b6196c043866080830fbc25b941710ce510c9c88647008108b69ad978d27cd01c613e935b08264dac3e7949d2b8e525c955847700e21edc29e822d18ba2d642938c7e845b1edc1fc822d0a8a2d5438f85f710211516191940311da23ac477896311b24ce4c398c8f16d6319229ecbd716862f74293c71f0bee553a116c32307f2263429e92a528062d6a038c3f900e22d946348c931962617c116427db202525c95584772b8e09f225dcc6916d6324a23bc75d100e572c303892b28b2094c063835f088e11549c880030fca4e6c0dc81bf0cba56ac2b3886915a909f635c84770f6e0fe425d871f0bee20444c6893f254a2dac13e8b5a897721046334477996e01c438983f90ffa31a45b28be319262dac1388741082a12cc4a2985f12cd040623b8c2d08ee024c0f984bb0201148e356972a8977504c64584bb197e) (q (ReplayFast.packedGroup 6 0x353411782cc84631d4c337972b0e4a503c36786cd281a08c4bd28e0506c90b36135883516ca321c5f1874b08364aac175861f105226744a0941b18d2181c42a426f86323242117c0c90bf24d8485192c90a55088ebcc8a190445029e21380c911d2029c2fc42238ea6202c13c84032f321cac9a3864c814f1b4c12a8955014d06ae488895e835306ac0f9806f0082088c0d4832f08465f940b8816b13d227bc6448a2b192a14ec30f88750ea6154c9ae940d0d5a098c11884af0e1627142ea931f128a10441528963066211ac4cd8cb2835309ac1dc87ff19122ebc65e8be5074a4aac64a853b0c3e3a8443a88b7133e06a45b383352a6d088e66081ab80de01040d588351a9a04546438a230ea60ffc3df826f05d6199463484b70e52639c9b883ef04c6129c14682308357354412981ab0ea607d45d88c8b282614ec211832f0aa65f949ae940d02d6098c1178231096e31b20d4c25303fa17e40d48222852b2e8c5ee83a5192509be4a98411059909ae3ed881c8463145496c9352845f6324bec4223884e5c5447485f908220c1c936947283df1d4ca0b84c7268e535a0d5cc9713e2504a0d4cad926c101be020806f085624249cd81a9109a4d6c0b58c89197232f46598c950a761ad463d41a980de571c037804108564e6c0d481ab26b61ae42f781ef2956210438987fd18f22c9c5b28cb1096a1874134891a8357010403781a908564e6c4269817269e4d6c0b587cf0d7217bc0d581ef996e31dc2288cae83572104389853b0ffa06ac25a861d1226251408c8cb0835717bc5da829517e106a6215890926b605266488841192501be1188cc1046232240378041044608c411788750eaa0ca4b89817502d65dac1f68427295617249d181fd04fe202c29d87db18f612d43a485d5128a4fcc2628cb3088228ac5948cbd029231ac48693710066503c35697b1195607bc38e87b90cf905262f684b50baa252444b89451176245499c8943100228a45128b29197a2f94051872312520e140d484df035614846558449029219a435387b903ae09ac137897d064a2262117c23104460104037846f191208bc2f68d8308222b9c635422f8fb614ec213827f143e20042e48c7b0526250c6c184112fbe51cc5738175063608bc65585df175d08be392834d09924d8a104ccdf1076338a08cc4690e5d01be1188223008207cc0378cc110ea08246448b670bda0b3c63d84b50a76178c2e493a314562ca463582d130960cd41178119128a47ba168ca2b096a14ec40089a1133a541c4a08cab0baa503c0b5811912d90b3e2f194ab2f3206cc330420990ea3224c4685c9274614ec3ed82cf29565e64209816b127901be1188cc1046232241188223008207cc237820916ce17249d1853b18f612d4168841100de08bc19a894523de4d62037c4110bda14ec63d8c6b096a612c4ce89410baa2b940b5818f03224d645f28999196628ac3a7806f31ce4dc4bd28263147a28c479f42d18b924e8c63d85e304f20b442f68c7b18d62f944cc8cb314561d3c03798e70616136451e86e885a312d43ed853b08465c6c0b5865b0baa16a44a1892f26ee1624093922b0fda175a104c46f0fb6088c29d82310b924e8c0208209059f31ec14992a3128a2d9c117c963123e12d44008b2905a2541ca078caa841331ec5b382931292225c4a28963123e4fcc3ed853b2546104c99c8943096a1cac13c988d0b924e8c400880b14562ebc19a89ef322e57b4b8d83ed02d605c416887ed0e9e32f496c87bb090608bc6798c6b04121ab43638cab0e361a9c2ef867d29160b3c19e850709a606aa168ccb324560b42237c23110e90cd65b3841b17c908c6111804108fa0cd42378c8b06525c4c0ba976b07da109ca5587cd143e17bc2e48c7d12264ce44cb87bd1aa21d54595872131de11dc3db8d5f1ace1c9411898dd09c911be437804106525c4c0b5976b07da109c13f85ef0c3e20d44bc89452672265c3de8c79096a1d246a68755098a32a4a078cb0866b010423e842704fe088c19a851f2fbe10440b58c8b28e60c6c23785ef100214ec293891326722ec44cb852329b61f8c58845278a7617bc5dc8b2f17ea1c843f182948a3f088c23e8335191631f46c189132672265c2f78bb129221c4c65d4335808211f4213827f044617bc28f97df08221b040b594730a4e4b8441b9339132e1ef429e94db13962c8419a8b248a7b109ca3989eb174e2eac19ac34d0669149e637861f0a8a2b9c5cf853f18b5147e6c18d4c88fb088c02085270a3e14f46458b6918fa244c99c89970c3a11f4595453d808252ac21194128a3f17bc28f8c6f0c42163c5ac8b1b0a7a11f625a85ef10021c84c77847d0f0a25149f6453d8c4212d44008995131a24fc2e6878d0a7a2c6a2c7c2792956100cbcc931f082605ac970933913462074c4a451f8bde200429d87db106a1da425a89132546251499c8413132e52ac5b2851f164d149e11185270b1e322c5d88c7d07fe17bc4899339132e1ef46568cbf281e122465a458f9aa2149e1118d4d10de17bc29d87db0c3e20d43b492a30a4e04522a9c6f90e56643a293c9132672265c4a28963123e17bc1ff87bd16ca32a4a0785271961151641b8c768a7b1c849c9452788d20b42291c9970f7e524436f87928a3f1c8423ed8ef0f064e4a111c04103e611f41118c9489e3) (ReplayFast.packedGroup 6 0x29ca4b81ef293a571cbb4841308564e743e783430f2a211c09a872710320fb41b28bdb19062d642b78c1c86cb029ca4b81ef293a571cbb4841308564e743e783430f2a211c09a872710320fb43dd8917067a0c741d2834d06ca2d2c1148b5a86cb19ac10f892306ee307c46b880112f50d366128229191d04d66578c270d662d8c09a8be086630cc4643434386862ebc1a3c84317590d0e6ff8343197a321c5f18b65196230a43df831d0e8e087c138837d0bea5414956895f0b090d0e4218be519662d9c2b78c2a867b2f745e383f104510cc60f7949717c60c7419e8b2707f628bc614826d06620f1c1e6841302d605b4b968c930f46562219ed49717c60c6461483f10662500c19ad5c716c90cc64779339122e5a946494319885658d43d297fc85630fd413680a30e464a52114c5e904510a3e3168630845314ec18f816d0451029e053828f191620f4643428f814e17c4316987d0e4e1d4c1588319107a1f6c30c8bad164e245c649828f06375094634428f8a7617a41fd9457014624a44a289490caa22ec44b877b035a0bccbd3828f0dd60cf41a383a68633029c2f8862d30fa1c9c3a982b1165632fc5d88319192e09ac308853b0bd21eec2d587d507f6515c0518929128a250c4a486551176254444b877b0eea06b417986ad051e0d0c3fd4319814e18b448b987c859f55444468b9a859b644c64842b1859a1d4c053862d30fa201426682b1107a2eb464387db0c320c6464980ef096e580499782ce81df18643ed883d0c5a61f4634945726721084209938f185203bc6c18b64863313044a989a5059f30a40778b648563029c65f8bb11916504c3ea830b185a0fc41588c6d28aa325c2f482ce85632ec4a09830b185a0fc46458cbf0faa245c1588c968617108cc0242cf8a7605b45c796a2859b17c405342918bea17a464a426f9bfe2e6c1fc8bae84d75094636422f8afe161c842422996fe5a8a111c5f50bd2351205ac22303e61a7411182cf014e01040f98229066a0b3411787c5284a09bc148826b322e02d4185831b0bda4d9a135d48d063209ac2f6831b98ce20ec634426b84d652343ff8331069a2eac642854106362f821a6cce50a76130a198c7ff173a31746318bd70fb60c6e29d868105250c6618c8b0c86172c9c41d8b2485230a4463b42cf844618240f942cd98fa322c5958c970c3a14eca128c6d19ca1a7465d422f845e188430f8c6e83370b34167819b030a3ca2167d0bd03023d82166d0a52202063c79d4231af0e08c40cd81851e5508c611890a684fb09f41668197030a3fc2166d7b9206509f6853910d03164012118c18f1e7908bec4c8c70814f088c02081f3014e080e2029736814f07cc11180a70081040634d8b2c814f1a741018331066a0b340538423322e02d4117831104fa325c6488b1d18be644c0518f63104e3d6a053c203066a0b3419880a7062204041a6823116d22c145b18b5916aa1c5c051861f0a7617b43b98f628463200418882310e860b3c259831b190a32bc592861f0a7619ac134872306150b3e3ec8bd7162e317463282cf0d36087c134861f26150c6e18d8b0d28920c621a6c34d16b50406a9f94d72e0204043314231900232d45d88c6d165632ec33583fb04610d365d18c9719222c745ee8c8f18be0fec20d86ae866b101cb9b42cd8e66182c48397ad2722535c28842038d3a1d64198880b04060d343bf8335076e0d9413ec2cd16d209f45b142cd90020c44166874b06f632145928c670c3e14ec13484b301461c8c1dd879086f720ec593831b18d10d961378c96866b029c19a8b6307622d9219ac3110772504c3bf8365066a1acc6428b2518ce187c0518f6e866b504c19a83b1164d0d9664883b11925080e3ac86711016101c13c87352a5653a467592af0e1a1e540b881752efa489498184bf04050b364008bb118da2cac65d96b907f60b321a6c7590e66182ca0a92d729ae57a219ac3b906360bd45eb8b9d18ba31a41d2861f232d080e019974f0d56080cb7d43318c0205e4be6431b85ea20040518d7f1ec608c430f83fb17410c663ee880116162c6c58b8b21063a187c29d86690f8252143c842cf98da106c5eb42298c0205e4a2d4223835201bc0f7ca2f008106a60f9806f008206a40f78223084627a4a55942910ea08a418d82cf1982508c6448b29192a32cc6358b670c3e14ec3358723096609a4185d3230f210b3e12989ef10160c62117c27f11d21d84453831103fa17e411582ce844707cc020806f035207bc185825304460c9418d833113d233046448b2918d63254051861f1efe08bc19a4331998209ac213841304a6088c6448b670e964aac64a861f0a7620a44ce89410f2231ac18dc6071c0d0c2e0f78874859b028c6bf8231814612cc46641ef835201bc020880b059a27bc1858d4d04a60c64020806f03e627bc11481ef084652ac4f4831b080220d41758231195231a434b8c868453202c11443258ea6535ca0b877e863720d4593430b808201bc16689ef10163544129830b063309fc0fe80c90bf208ac73b8a02861701bc0f9804103520b341858d508453094c114430b84a6108ca5589e913de202c5958cbf192e2da439082690f6e17bcc778995061608a6114837b19ea28f433085550cc50c2e0f78cb518da0b46335874714d90b3e4e29360859b07cc03780412826))))) (q (q (q (ReplayFast.packedGroup 6 0x47341a5919a898749c429689ae897f45e48cd82c91f950b9e17398a129ad052e0a9814b2079123e0a5848e8943167c2d087eb0909126e405980e891f05147f3437786ee2e920c9c1931e71120e15182b70e1911f66908cb6866f591419b83e708f624d2129c0330a9e3a6a096c253025a144223bc59f00aa27221e6c47b018e5ca413b83cc88df1e543cd85a083e33ddc0f890d088cb47548198189219111260158484815713a425e80aa888322e40cb81a1aeaa06840c7818b1e1d068679581a11fe10ede13a83b7057910e613e8197832e0a5220ecdf91bba380c3984401a156062c80443ff8b26133a0cbc2910c42504a0c2c3ff032e06147fb43ffa09605fc87141f782761fbc0fb43b18392071c09b97c287530ec41d49253093648ea1fdc5430a2e4dd20c9c1931e1606047f64193832605fc79343b1893a0ec21f7d0c5091e44221dbd501260e0b9a0a6c439029a0eda1e7c07701950f362a789d31c7e00ca1e4c031005a121403e812486cb1fbc1b243bb983631e43b28bd8876f442c0a5814f20190ec624b849f24810ea624c84a1247d011e21287cb086a011a066c4e101990e9e21a81ca8747444c865817f20710e165d28529194631cc6468c21019a0d1a1bed4af2c2d0dde1f88c2086d7072c09b83a300650d9609d955b10a10d368678f75030e40f21a0c49d092e481219fc341202a0cfc816434b9f9641fc006917885970b2c7da4349a19a40ec0c38f72868f12d436e405f83ca017a1a1c3a517bd0cf603185430fce201c0fd8bcd038616845af85691bf6379a198c5432a2e5fd218fd10f03263dba18ecbcd0ac61682185c9ab14f10a4e24e96648523165463c40a1893a16d203cc0790141099e8ea90c1031640aa0eac1d526d5092e90b8583211108a6b2a8fbc840f434c82081871ef1074e07581d309c507c60c3903e83d7218c020411182ba4c043bd410f82ba51ba068d0231eb2061c85c40bb80ca2a02053c18720a5024ebd2930080df155cb9a406380de024c031869d02dd018e053806318de024c03780d101762424215938f18fe343c4168b1b0c2617a464187a50e8a509462e851d0e46028c94f933f121e099c49f81f107d502ee053806318de2e84049806f01a24bac39388050f8a4c64a1298ad18fe102c05d84cd16b21a8c3f2830a81df23c4c6840d180c6321c031883d1915024e0318093190d02eea95951d183a0fb405ac31f0661024e049816f00c6321403783a90169024e03188471909018e148822900de03bc03181eb17460a4c4a18949125e4e645d6867b17521f944238bab105a10ac5cd872725d662b43518b9907da5172031c1eb01de0a44114862d00de029c3e280630856024c05d89ab01a231a4649885d273632c2068c5ab108e4e6c648891d195d02ee30b8d0f2a560d0c29d8293128624bc05d867b10ba31a205dcc65164614744944093a84a01ba031c1eb01de0a44114861700de509445480630126211c6148c6919260fc442e83648127081c64840639152185c40287630e4e1d44c56980707da102c266834706ca16ac3ea87bb069a0cf43f2939b074a0c74351841300c6200429d82930126250c1b585df1845018e3dd87d50b5622a430b8a05183e282462f8b5b100612c428e874d130e23b447588ef123e234c4a8841d10a6141428383490696043c3fd865708ca034405d824b0222018a1b2cc29192632c418f853b02da4e6c209852e868f1a441b2830b079221740498c68861710cc3214207984e024c65b41eb81de0a44114806f014e185c31687c50c0a514c0f594553072499c4d59255248e17cc9f040ef852203bc5d8883d175903be148862d00de1f141a3830b045203bc64b8cbf012630b2077c30b052208a403780a7284a0ddc10380ef107a324a1b2cd7d183d081e45487db0c5a185c4d5883f19221adc6138c670a764a8c874885d082e081c2128caf2bce2f82185c06f0f8a08a41488365061654aca1283778c2e20f46348b27192614745c6430b8c2e32fca098c970faa16ac18584230bd214ec1498d11165625144a18469122a24bc65a929f0b161fb463681270c1a175c92d43658f8a18b41a3c6050ee10d0e62f8b1d1232323a114c291014e2e7c63c87d50f760d1c6388343183621fc114434380de1f1414880a7068e31c4308853b173e31e43dd8343085654ac9cd9425163231d462d8ccb0cd631dc3fc898b063a2f621a3d49f00dd0d0e05382910c5a5632148c0b5008207cc037842b10621bc498b406f85222ebc053806f05220d1a198c16d31a223c4c244291814e0a440378c891086321a148c0a700de0df41b28343052237fc61598172b8e52745f28b670ac232ca148c617085624249cd8291192a48ac65987df06610d0e1be8365014e01bc2fa884306ee00fc3a892eb17c61f8cae38831293a104c1a143778c2e10ac484939b19260ddc658437d814e31ec053806f108631e20f8c16b2cd1018e0318857129e212c0f886c486f717a437643778fbe11a4198c74506610a4e2f4829286cb029c037862d30f90cc625a82931a222514327961c826b31f42348cb4814f029ca4b81ef2ed252749ce95c7082610ac3e78343026a2e845cc891716762e6c5d18271284a0f3c4788878826b029cbb4842b273a1e54a4b81ef293a571c20987cf06860d942f1813506610d9643580be826b) (q (ReplayFast.packedGroup 6 0x5fc4042841100b60f5c04484410cb24bbc44f84ed08e6129c295836a8113507c0964085806e009c2e981b713d206d40d7800101da018c4c08bcd02760cdc2a283e7069a133a01bc063004e174c0db9631035e09bc2068bcd027600dc1038439138d00de03180270ba606dcb1881b5035e0004076826f081a17245e6813b00a215f42618085006e00a4a0982952786209c2f7921a810b03b43168659010a43048eb91d1239a3f1c06a808909fe0e5a042c89f282604540898607045a5dc40cb82a71591009e01380630bbe0004042802700c656eca2883ae810b018c04280bd004e227ca18989e810b009c0318085004e018c0688981075d0346013800105e6018c13783af28a25274c0b8b3109a902f60318027010a018c0138341004e02f444f80630a861f9c2d0964b067902f6031802706960c72013c5b500c616e4013403788ca099c0c881a31fe1009e01b80270a42018a01bc027000202f42da80630cb2167c02a803708ea28f413198972e5608741fd403780c616d4c4f8027800202f407685b503b60734031862d2c4a1d8c2be810d26ea05ec09287a50f9e1fbc2dc98df004203c42cf84633162178c2b68027006e0fb4206841109da03f4b898289055a123425384750afe104c3ba873901a2045c0a5931d218e479c8f08fc91ed6134c27f886c829741dc83a8f1f1f3613fca924117a3ee47c41e0907a81a3504c14a8197052212d48fb8829254626844ce8785123e250442788910a0a142497081ad0112549c26b8811197900de2da80bd03b6049401080630b724dd43f5817b000203b4068853f006e01fc13186f926ba1392068c0bd0ada16d403185b90b3e076c09280f1004205ecc6f93750fde1fac3169625000215f4137814b08ea28f41848263086a0ea406884e7219641fc08b91fa829705ec2be84e5091a03440cb90c123a6045c83940d1a42e4c7484440bd80c6160c2da4007861a2b42000c0630b9262c4000840d082209e403189810b92174c0ee81db0cb2001c05e81af01a102f600385d30b921964000840d082209e4031898103ba076c0a581b72fca02f4977414b800e174c2e4865900021034208827900c626040ee81db01a3167c05ec89f0e5602f43be4007800e174cc3286070b91001e0008063081a260444f85c90ba619640318001081a001c0db97e525de014409b81e10f5e1044bf8858503b6009c15b940d0e9e1622003c00100c6001c042c3e30819001e03185c90ba6076c013800108220adca06989e800317242e981dd00c6000409d8bcd035e06d40db96310a8a001c44f89d5010a1384014844909cd00a681c90cb031647f2003c5d3000206bc0db8545179a1724031857d0052196441c80d10296001a224c34d07cd00a603185c90ba607740008051036e58c40ed889f0efa256c303877d2f0654fc01496a725950f8e4c0889e869b09e4a5340018002018c2ef85c886971f9c44f4341a862227a013c1250c0e009cbc14001868200021a4ccbd175e0e945f243418b92174c03198b10cb2158401b81b302ea594c1f187a508ed00de2cf80550a3d000622485230b92174c0318001036606c4c58962503ba076c32c859f06ca1df44e084a71782139c1a540018892148c2e980630b9215f4000883901a2123c00392f903e222bc28e4007849a00dc3168659069a0d243fb849d01c2288400340018b72196c2dc859f03b6049400080f126ea1fac457962503ba18b42be856d08e21df42538bc1146e26f42728b3d047a4d8421a82b50682430483991d302a247421a0c43509ce3dc483f91f901b205141a08650889317242e981dd03b6018c224806331621722224c5cd0cb2167c3be85610aae28dc4de84a7257e1b2c2244439904e504a0f1c06325f210e40f145df913e175e3f393748ba7018c2c185c88b9b535c4fc8b51288652ba2e5c08d2826185430d829525020a422e4c5b50b8b2db44d68c9c8b8727e4a218aeb0ef516d603185adac4a61f22a2c26f2a8a21ca15ac545056a41fc1b991788b530c7c4138f688b2b150c23794d30b3d163e2a1859f043a1d6a2c4c79d0a86545c977410f8ce21fac08743b7acc60eda11cc239047601ec5fc4585856e5d2c241843f0065034e06986390c7a489a2c1c5b90cc515fe09285bb004e167c23a80ca8adf186c30a8bec8ad345648d5828b1ef9158637c94008aaf1d4c73b877a89eb164c27a455383023e3229fcaf10a3f583428f40eb81d614fa18ec5430639151615a837106de41822a0c03b0072457229fc1d32efd0ec622b935e810b06844e380850762034229ec40b0d1210d2297c3b9039e0d0c11845278a4e430a294c5430af1149e14a85e90119021604298f68a4709bc4398279309902168ea91a51f9e3ddc12680848a4311bca60451f8b4211bc3d889d08a3b0ee404181a1040e3fcc2e58294876309341d880831fe513869d094a7273d0ec60c789251df908fe06e823e86870a54a098615011b327c1a18ba4808f1334c3289f9011a1c9c21283b1008e26a43aa84e08a2f1f443ee8be28a0f152c2cf85a10fd64002225cbcd0ac6070c0e2859f094e584c9af879f0fd650bc242870d005600bc170844b019513965e685632ca252042cf44e3a216431c0bf903089c353f496c8434863f0c7c81a44cf840e065c41c44c989ce271a165c2c7059513162af98f08697) (ReplayFast.packedGroup 6 0x102c3e586430476011c3b68c9e808f139c03782a501a5001e1038047004e018ca18805b0ea600040f68089100a1f142dd85bd000e0f541ec97331432126c1ff80c30102604423840078002018c0f680470b7a16eca4f82070112009ca18805b0816001ca06406fa8261a1c273883d0c2a203c5d64047840e000403181ed004e50c4c3385e300b6047c3a9808902d6150ca12949f008e101c1ea819702261d6c24d8447095e504c2d4808d052a0d0c41e85d1164e31a44a287230f69011ea4f94250a861d4c402840b099a5084bd5813701f6167c0b4875b0b1e11d41ad86cf0419009e000806303da619c0318001008e02240f698ad036658c402d81b102d6178c03a963f0ac227043be8471284a527c21e86ad004e101c037808d28262e945ae8bdf0c92326a03ac0630002011c04481af02f6167c2a198a50eb5011e044800100c607b41038047293a4d14b1889810df606f403a9835102e109423784a5255101d63f38813100a150ca4f8b76808f018c00081ed0f8a205c10380010bc60224023964b02d65094a4f8027080e5c0407e4027819a009a023c063000202240f6820700b6619c03a80470bc605aca12949f01a2101c07ec0fd00df5634037941281fb0234066831e81a30004031808903da081c02d986700ea044ca4f9425100a102c21289a92bd610d406680fc80eb2f34969831d0b3e527c03e80750f421fac242942f005610949b180cb085d011e02d8813284a527cb80952b008d02260008063022a0224a1881ed00b6081c068810fac7e0d44a0e40d1822e0344087840a822f04cc0da93010aad043ea068093084e4a82068c7530222047ca1880bb100a1334a74942103be04cc2cf83cd029610d418286888113018c0008115022e081c03c8107100a07b404487e728a252749a296252c62260438086fb2b761b640db840b076214c42a682bd0d6650740d0975b0f8a1314b3081e68113018c00081ed022a045c10380bb00f2041c402805b0f8a205c044810f2c7e50742af877b01ca5d6c146877d293e17ec3aa868f024a25bc1ff958d28260334781862901a213f404691e4824b1dec3a78471100a53a40cc84f50a7a11141b5408980b6018c00081ed022a081c03c8805102e043c044840b024a04cc0db93010ac211c41f5843d0b110496031935f00c6045403c859f000220140f68817021e1e8c3f593050eb502260318001100a045403c81ed102e043c02d811729d2049409981b7036a4c041db847124e20222092c00129d2018c402811500f207b440b810f0b3e141c9af84cd00b620143f5942f2bd610d4044c0cd0111045e05d8079020e56e4b97813308de167c0f68819022e03a402d812508165de422684270056024c0424125900a1334a7482ab15fe170c3aa83a6822b00044028063022a50c494081ed00b6047c2978125029a0f7c1a18602829b2f3418e8563038a070c3d0859f2af60f4cb9441258002018c22988190f2a0c7208fc753100a0c9426694212efe510c0e9829c822b018c08f8bcd022a053408f8bcd0002201403181e10b22081c0f681250816535c4c081c700b6078c1e888130f661bec1c3828c824b081c000806303c2004408f8bcd024a589435983ef284a0c2a092c12500b5081e0318001315a07b63788727268a016a0f0c14d023e2f34000880500c607840f6840b29ae26040e381e307a2204c2a181130f6507b60f0811f179a00040f6881304fa191404641ed80c6000439a81e1055653a40a6811f179a20140f685991b82021402d949d066107b6031814d0a8616720f0c00100c6053408f8bcd0f8a4abca1f85430eb608742ce414d823e2f3400080630afa1e543f385970b36078402d814d0ec61c9c40c812529ae194c04683ef09c65d0c24e85af127224dc485889d0a6e075c14d41258e4e53a4155936f06f9047e0008063023e04940f6811587be180c2e59843022907b64028543063a168416084572e6904960318001023e1e543f387eb00b61c9c40b81e10ac604942cf41e18fce0f7c2e58602824b4c1439388171032070c0e283c903c2102c108842703da5e9407398cb024907b63be8085094e1b5c01583ce83c31c9c0e181c529d210d4172844b0641047e0e181c511fe047c1be89f9251e1ccc2e1805a835b1824c584197a93e150c4028bcd2c964b4c07d989b0b3e168403d806708f61e943d081972f920724c2a817d00661434285823905061c340f6872d0431065e0df81971cee62b20cbc3d50815052eb2281cb079a167a08bc7e7293a1532087c10f09c9045614a808d0c260a4207ed38f004d03be0778376816b02d4ac640ef81fa20f407740fd975a0fc4614406f907a324c5938c6925c24c4c94f402780de009a077c933185902d605e8a7d01de325c5b48bb1016a30b2077c83d185210645b2406f8bc601ba068c7490a2e20f40688be3176e2d9206ac27f273d03464d08915107a2c9c94f831a817b563405e8c9f18422d746518a75191902f605e883d175a324c61485e9068d02f664b8b69176230b407789868113009c2738526810b1df43bd84a70e9e121202dc5f115b900de3f7813b255e1c9c3be877b10321e6c3ce93bd04b24dcc2fd85a2804f56343439413070a12d441e8bad18522fdc5f1400180c600dc4c085c9004e2f3409981370276014400085d3035e06d40db89e92fca))) (q (ReplayFast.packedGroup 6 0x1c8c59240b58ea202d4c1f424b87da5424167422f91e608bc12541258cd609c426d40038006049205ac0030169034600180d083a7000c0e940eb800603aa12fc0030905031600180c484a7000c6f742518006230a11dc0030c8d08e60018456816f000c05b422d80065dfa114c003053d088600197aa8433000c38c421180060aa2106c0030701082600189a683b3000c0ec420780060e220ffc0032c6d07e600188b283ef000cc0c41f5800657aa0f6c0030ab907a6001886683cf000c42c41e180060ef20d6c0032e5106ae001837e834b000cb2e419980064c320cbc0032b8505ce00192f682a7000c966414d80064b620a5c0030e19051e00187b2827311a4554411f972e2a3208dca8f06f22afa08cc6f90e021dd2038c16d00e1044e54b87651519043e55781ab1561028665e8be50eca30aa046c08d01424862085c153052503ce3ef8119128903068fc84ff1f9501b6157977080af18cc03640458276159200dc1471515002630e8d108007000c00481728007006c00480030f421bec38187ad0cde1bcc338804500ae176441582c10eea1b6c0fa80c109a23b9441a81f8803703cc00487a10df61bcc41582c10eea006c0fa40f380ae01163d380091295006e338866f0da200240798ef480131e843d6801b00d60024022865931fe56fa022c045001202ec00d40458c12006c03587a10df620ac1468a730089002600d8009021e015402980510f421eb4337867131fe390c2998a57149e294452986b12daa58ea004c6090df6006c027870300aa14643d687a131fe18b4035882b051a17f451d8009035226e2022ca5d021e0154028866f0ce229545318a6932822b3200dc04500361e8437d86f30f3220ac08f4045808a042c00d8883008a042c0d2991d029604e400d96af193e1bec3d0882b03ea000c223866f0226046c6ae414b808a119c25387a102721eb42ce807d00364c04b4c81f28273158c085411b8c825442089c6fb0f4220ac0fa80030cde3bdc72d86791ab9042e022801b02161e8437d86f310561dd402d410b945a044a022c01b0df61bcc3bd86fb0f4220ac02d4037955a210c552401b803600dc02240f39a9a07e2060cd4d041100de37d8a2d0f4220ac37d86f30eea00da022c7a10df620ac379877b006f182444f401b8c12198c00d8037022606bc11040378c5a178c3d087ad0b42044c01b81ff0bfa15ec37d87a1105603ca01bc5e30cc6006c08980450c5a1c143d783e9006e01143d687030bc21e842d0862d0cea19cca81812100661bec3d0882b0e0a06a4a0f81e0808b1eb43d085a10df620ac31687030e0a1ebc33886730f3205340d2993113c606a40f093610af6143c0d881b92f260facb5781ac806f011409c86fb0f4220ac0fa8003088e21c47568eab112a3acc6f28c6b13aa051c2c08835006d006e37d86630f4220ac31685e30e061eb408580c102ae0be42f0811300362f340a5808b023615ec1289765115e03ce0d481e08183198c37d87a1105618b42f187ad0b420304c3296750bfe28540d4857b03c1030633187ad0f42168408586fb105618b42f187030f5e1e9c37986710ce61e642f080f30296046c0d481e126c2143cbc980c12875052e303953e82371c1437996d90331042e0898607032d03ce3d687a10b421bec41581f5029618b43d786710ce6042c08d857b091614cc0f380091b6a36746cd81a901e64ed20f3c78719e1078e1fc8c2883c319c45508aa915462ab42288a9e835b04e455f83030f8506ae41a8aac834b0984ab7414d83320d5c0a641998df619bc37986710ef61b4466196c2832f1bec33786f30ce238ec3bd86d1198632dcb5783572d8a3aa20bbc3f707f905ce00184471c4d05a62d98a1a829b1c1437996811365052e001849709323b6a099c25f06c5049610282991405047e40c987c822f069471e8dfd032238b208ac081311208da087c06b00d2614a069c32725e2034c1ca41038ea2020a07ec40f1c660ca4b89828481df54f422f40d38fda5f441b340d18f9a1e941939604819b06047ab40c3938615d2053cf8d014e43b205ec39f073102d639587512d3e5dfa050c08d0fee4762046c7f50fe6474a044c5532271020e3be95df0ef501d60418f11031e3fca037c0110085018e16582288003018c03785b900ea605c000806f040217943be805a80eb0ee4000406f80c600043eb83b8808f04ec3f7936525261f2c23b4037893a4eb405040078b7e167a000c063000206b400340278eaa0c243bd400780c6001cc0b8001100a07b402d80270ea6047c01b87ef0276152c94084c1263663fc0b9817708f614b412989fd0e1a07a49de4037a6ca1fbc09d88050a861f14c56973131fe102c23d84cd141a5ef40638102804f018c003981700b600040f69365008e01bcb1f80370ef6527c1f68755004d01be000949f00c6001c9b2813b00de11fc0fb406f80c6001cc0b9365082610b406680ef0179011e031800103da001c09d981726ca0d94949846f085a20641f68027819a02d2003c00700c6009ca18805b021e000403181ed0112001c0d7846f102e178c013859f0902118c0d8943100b6505c08f8753315a05ec0d988050a86527c089875b088e011c203849b095e1dd4356868500de504c58f8c9b18c2260c39180a30356137a037d413107a324c5d68c69164e1854524404780b6) (q (ReplayFast.packedGroup 6 0x9c40f1939707da0d8c97280038242000c3bd41e38bc65824137417794fe104c0bb8a7f01720fb454b8323037e51ac55388c7155106fe39595612d1a0a04a5f856b041e198cba881f30eee191410884c10c1d02e60008a7f01720dac0bb419f853601cc0ea8319308e5274ae383ed000229fc05c8177952e248c5544101955a078c65e40b9955a0e945434073817201cc05fd49d04a502e602c942500e5021e0cf82b480e7021c039837d00e602e43ae80bf26a2306205fd5c7122e0a6c3ae8a2f1626307c5a58723100212cc134949d10623094209896a80e7571c05f80870172245c635829b16522d9c0398aae817f50c4ae38101017202fc14d81bf02ee2c745ad8073154506fe6338b5503aa52741f682d318c905de40180bf053612cc0bb8b6304ce0bec20a896b293a32ba0bbc4b305361d749b581d50e4e1a74a4e88310f2a0fb440b84130bc605dc4779339037e2dac4bb8aa4837f320c1698b5882ef0c8ca0198d5078d040604380b918d632549ff81012b8e2d9a080c803165209b439184b3053625acbbb40b39aee0bbc18740878172040414d8323101a01643ae949d106250c4ae38413037e1edc42181ef0166021c2f1817714f502ce5ae8b1f0166326a0dfcb27196202cc5b24101901a28bc6148101145e0164316962503de2a5a05cd769070228bc43880b88203210c61040b98866104c1c08a2f053602e45b38b6516962d5458282950f6e0c8c13693970bc658241a240b98866104c51780b9037e0a5408084c130ee514c955816b154a178c64f86bf184106fe1c08a2f0536525c3ae8b2918d661fc207877f155e32cc00080a3043e067c7a9410181720e0408081bf10862c9a0dfc29b280623b44b183230982104cc3f987728a606fc2f198a902ee0e14231878115dd040651782d481730e04517829b017204042db82d1070e263449f92a505990e1e14a881110861e0ca4e8c691852324c65884b30e8e0b3a168cc2b18d63254a0188f128ad040605c857d070228bc080829b03de0b445568387155d0b464ca898d254a500c6158c191626307c14a8269293a0b4461240b9870228bc080829b01720e241cb8387131a4a94a01962518390e5e9b587e7190d0e26b128c88870f0a543db88110bc6021c6c240b988260e04517810105361d74a4e80b918560b564218c2881730bcca01827111da23144b183850fc21d1c473821f0d5a1a6416a846301725c5a1c2ccb3108632c21c0c10105e61d74393877a859b500c43d4101817e1d7402c88312862571c209842b190a040448b82cd070207bc5554381a8ae25249cc8aab164a1b94613437997a2071205fd431293a571c1bc80430ec6016414d875d105620c405f879508560fb440b86f7070207bc53f8a97155a1f4c5544381ab9a19121bcc763070a0e040f9875d00b20a6c1c383ed108e0de465843878dee62b21c0c76307020e1630480588703010c3ae81f3106214540dc865286f31d8c41895c708562d9423e82d318510a6e14d949717c6211c1c0429ba92e2f84c3f829b04a7505c25b875d100e625c41894432862098caa68253098d0a6ea4b875d26d61e543f3829b30720754418842b122e18240f98bc7151a2f5c5ee800105621024586429b8536525c5f2429ba92e09cc1c04087a862021a139c84317c50166a4e8a2f04e6309ca4b8be12b8e2d8c20a8271064632e46579431196e32143db837900b2257414d8b2507ee1fd449140598646200c02c986f0a7605acc3b8c9086f32f845d586b306f10a6e65c927f1556319c14d871f2c3d0dfe3e68869028d0dde39b8277029509ce2e2949d04e60ddc1bf8385197a2abc65992ab053662aca28987116cd0e161bb875d10822ab49a2829a84e7525c1398be48703525ca1881ef15190dfe517990086fb28bc615437987e6248a182c61106090d2607d8220855335dc2b5426f93622a720e9c5fd04de20242a881d3293a60d4245837f191237241be804319724dac9ad87950f461fa4154834906f10df61be865e86ff17742ed86ff31010df60d7840d045d0de6137886b239d0dde31685c484df09bc1b5caaf04de0dac1f98a9686d709bc54343658b3e11bc2a198a529290d465528ab1069b20f455640718bda01c21a5c1a50b490d1e3ca85708687090c1b986508683050cab941518b0218dc0a8433d8676000219bc041035261a40004331805610fc6f441e183c25f0a192c9f9032e535a190c26513790c7e43b8f9e863b171c322431b80022a1a186c28d15090c160b685e92d410c0e0b1947c83d7000431686590b3e01040f58d1903510abe0f5829c84ab42648f583732311074e3ae9881250503ae12a82ae80db03ac0e9806c81df03bc4c242f980a2509a172c5430f8a0822167c80326410b2e0e381c3027610d214ec29d03510b060d99798857b051423683ac856f05744ac424b849621c2157d4b715790ab600083cb064e5fba154c1ab07710a3614687c50c12206c154840500010aa614685b9053f18b4020428d8d3a16e4146869d04f90a76000867f07950a6e0f781a8853309ec40f40cb8386071421980ca852b1c8425d42939b0e0c3a148c4ad02050a360218aaa850b11a400442818f9a59b20a6c72b029900ce4e2945f006504964b5876f0249044e0898aac8237046c54c427d95622aac41d8aac84f3101414042678e2a) (ReplayFast.packedGroup 6 0x7bc14e418d86860a720c3c661025706e40164129979a06640ec83931c3103d6124824d030e199c0cd40d98f3e1ea42d0402d800203d404d8f7d030244840da908f01ee06348fe835d06a60d5c8ee812906da0dcc8bf809b1d7e06d48478145009205740729233057a04ac06c93011aea0b6c316802d256a002c06740d9a2b209247be91ab0ad2036215ec57d055e18f491440d981b2222444388cf156a0bfc246876f178248d2094c0f501363df40c09121036a423c0c691fd06ae47740a2835d22b2092419d80f71ae204a2066c0cd21f1068689481811f01061e87a81811e9d058e791818120bd03d607a81cf038a209c0b18057055d058e09d9631282503d604d80e502ba00040da81df0c5a033cb1880f5104e22bca09415782ba03940ef81b52fe2139c2dc80c906c903d619d8f8f213e063490d835d06ae458c8f9824901ee0dc40a28d711201029e8e38a2723e5026e04d813d01ca06d4053836d01ea06e433b837106ea06840b1836b1eae061c80f40cf8002033c6b5804081eb3fa40c38f22819f0004020829d0d065e640f780fc814f04f405381b90ced029e04d813d01ca03d405381df0c5a06d415788b91fd215f441380f7019e04c2053c13d02ae058c0b28fe90342029c07b82bc81eb026c09e80f5030e0df40ab816302ca3c8c0d080a7057b1fdc19e82bc86fb026c0c3813d01ca077c31681b5055e22e4791857d104e5bf4067c889111623d447b862702da107a04dc13d1e663fec067862d036a416c04d80a70b720aba067c37d019e04f21becffb1e6604f40ab816520b6029c04dc10d0136000445c833b0b0203ba1b5d68d137d0c4e07b804901be57f2006d18d1fbe42748e2800d23e106662cb81988103098c04041958626060c0ca8ff485a7150c2d085a70b76121215fd88328a22d7455280010fce0afc610854303cd0afe55280010f9a5274c0b94312c624d1420986f1057e09c44018c9b17be31cc169821f0fc2500c3b58500857f0fb41fc8819194109162798aaa815b091413a8737057e0aec056820b00490cce3f68333028d0ce67158339155a5cdc68e43398f8a2ab468e8609153e12c47088aad020a0daca4e8339155218ac550436b953e04141be8aa328122a9403786170c8a2a841b5843686fb187419c8aa086d706bc0db98f4827304e454f429988aa0a621b1c7530e524f6ca21435583721912154cd770552586c9884345979a4dd218fccd327161002189d0ab03124022184d84700010bee1da820b001d09463f7825085f30c8c1e3419780aa065a17ac5fd0cb5007e00f837e8533007c14c4033803e00ca013c01f004d045600f81148187007c06140ab803e02aa16ac01f14790b3600f895a8537007c47e4295803e0c22137c01f09b1091600f824484cf007c2354253803e398a101c01f114507de00f845a83c7007c50941c3803e281a0b4c01f10d102ee00f89de8103007c9c2406b803e275a034c01f0a9d019e00f844280cb007c4bf405d803e271202ac01f0979014600f89c2809f007c9764025803e0202011d2290c964482010c10700f21b6200fc06b320a019c02780550a22070c4db8021003e008c0128051148228fc00082fb2b8e09e4c2389f313b228044e682f500a70fd41694051817626dc028805d02dd014603580bb00a6185c133804300a1014e035990500ce02ec0e189b700ca014c0348a5500020becae38525308e0c4c4ed829b139e0bd48b4406b90fa01764db800100ce013c02a8511017618b4101805c80cf02ec4db81e30352019c137804f00aa14441668a4680cf64144db80bb03c609bc02780550a22070c033806500d201ac000805d068607dc61994ab062e05a450b8d5680a3015402780510a4a094c18f4267809e015428881c31486014418f89b7000202ec029990505f6099c53489fb230a0dd410f8fa5086627820f1c1c30c5a0b520b4c1c302d102ee0f181c300aa014405d82f900225cc452f8cb70fce20f453740bb83860b544db802300d21f14957951d042602ec14a835500010a563e28055103601441a240bb803e26dc03287c5287e02c402a98ad0dee206c05d8051052a114c1a2c5630b3d0a56033806500d201ac9318a8884df070c50d4267838629541338a42838709bc14a81c284df26dc02a804f04de18b4b1290a326b60d0e215805c84df09bc0e1ca2b038618144db80010f9a60e20e1c9b700021f34c1c806500ce01a41a1806b1512013c028834503850d3e3a8814a868b26dc033806500aa01440f581de868726dc18cd63900010bee02980510fd210c457b41f7885207da16ac84514350b460a2834283ef0d3c5a481f6859b2104522429b93ea276c10f8a52852b28cc41a8a2284df288c4218a1084cf11a45344253871a491a0f1c5b905f106fe30993ec82ef1f8457740b9920a31b2001d5c7033e28bc039829b0eba000c0808c2916ca32c4169940305e623b45a68d488007525c14d819f145e571c05c833b0eba20ac3d187a5286202fc0398289100e05dc0f78003037e210c3fa8c2b319a32245b3986f2c860b420dfc00301720cec1448843185663344918b66800702e41f681bf06c64b9400188431855000e39583f91456000a0bbd4970536067c51795c701721d74418841310561e940399431017e1cac4038a7f02ee0e8454e89b7155e2a5c38f87b70646)))) (q (q (ReplayFast.packedGroup 6 0x9d43e6808b01c60c940cb84b9065a00ec0ae817303be02b4316807f019e1fac11b8281054e0ba201dc001065a094c972820b297d006e00894d700020e7400289f901c61bfc3af8755002606d400381db075d001e000873703be02b431692db000e033a009c0130002003c00894d7000a5514890801b03f5004e000800f0022535c0029545039a07ec009801b8036071201ad4a505b6599a00dd4d701c627e470c81550a86006c05694af2eda139a00dc07f0b76070a009d0db030647f2007c0050022535c04580e313f2003c0e681fb00020bec00981550276351c22c819d1b7e033c1af8864801f001400880e3003642bc0da800e80370044a6b80052a8a038c00981b5224207ec88c8bcd078a04ec1ce8091033a36fc067933b0c5a30ea009c011000a038c0e2800f8002003c0ef95d1056d003e31680cf0fde4dd2002c01129ae27e404580e3001e00040dc81c1073a5e64028809b007652bc21a8035227a417c00d81fb002643e417d905f064e0db425b87372792001456592db009e0e6a002d13301ee44f427b8a6b2a32143c2c38491062e04c447d9101110e0d6412080e1000a0514886401b81ee0db44fc84b729ae1cdc071995705460aac05b90f5035a4404bb791330072091c89780e10b0e006c24891390ca212a409f81451a8e0ed488640358022003c00089f901c6022c0dc94d7073a07040289799007610d419394af096e026c39b817f006a02dcbb7804b00be01241c881ec80bf093c1c1901e8097004401d94af29ae27e439b809b006a12dc07180b72ede0a8c0d682ab32ae003c0bf808b037200041ce81c100a25e6421a836d043601245329759030a38047f482410922050c189404980020d5c156856706a900d60078183002227e4071808b0372535c000839d03820144bcc803b086a0db404d96b506760a240fd819d013e0d0444488ab002645eca9d915306b20a9c8ea80352349004ea6b82fb295e1f344fc873701c60e441c1801300be2af411a8173054201aa01dc09b002227e4071808b001e06e4a6b8001073a070402896b50e6e10b406482e305be0b8415996670156026415d81fb033a0d64105811d06b6123404f804b009200ec87c404b809600ec886837301bd00ee0c191a5240e48445de91d50076228204fd0870306417a04cc011001e06e44fc81c101360acc16f82e3058a0004a6b828932ae150404f804b0132417c84b909f212641bc0bf863f092e3fa4450835720f10266000833b01324404894913321ea125c07086a9028a05048868357201d0266000833b0132050c0658241017e2324a9d91628197451c8df8495236902fe0bf804b0a82000419d8241119254ec8af915d203618fc24b83571142453204fd14322d6419c87c9183231e461c12380dd0092050c04f863f110e055c2be8512813700444fc80e3011606e4a6b8001073a070402896b52f320cec08b80ff1c7a07446fa82ab06ae3a1474f803506da0dcc21a82e31cdd003e00894d70116038c4fc8001037207041ce800f00a3032c05f8058801f003c0088e1b037242bc0e0905b0286012487794d700025e644fc8435251e0b8c15990bd013242dcb3390df0156439c12080f10c7e027c0ab88870a69003e0088e1b0382416c4fc96b521de06e485780010f9a535c0458dbf001e43240d583832cce0142007c36d06760e8401a90bd054e0aac00740358286037412683ab11ba2384440889d025e22b40eb401393f210b4a5784b701c608ec3a982d8802300d407581570022026c70d81c120b603348578001083a0d5c864814f06ba42d412483531e66035c19d81d71132226c44e8881114a23841d583b306da0dcc85b812b002607643314157853a0632009c57d0fd65adc95c80131196066a095c00106a61f340b7854304121db465184052b2903ae00890ef019a04aa01ac011019a42bc04d8001083a0d5c864814f06ba42d412483531e66035c3e6833b006a436c07583ab11c222740eb90ef025742bc31f90e681d70db40a78e1b06e20dbc82d90b71c32069409490ef0afa438c876804d0c760852066c09b01ca057406681de81130cec1d08145025e222447292d107560a5c85e8089216e0b6c07540cd813600440da81b901ca0004799862d019e033485e812b2eda03d2095c12b01ca386c0da81b921b6150c12880db20b601240ab84e71ad61014bcc835706220c3c07e90c90ea608f413180c70066051487390f101e257c424f95ee8257039470d81b50372436c2a1825101b6556487780c928a2037a07ac5b906c9037e06f8bdc819b026c00880e51c3606d40dc90db0c5a033c000854304a2036caac90ef17ba0334064945101bf2f643108be681b7416c0ae837106ea43241b590b6819b004400081b921b60bcc70d862d01ca033c2a182511e662d0c16390b7296e42d41458b0d0572100cb1884e68113090c124824d216e42d433390bc8023026c095841d002200b61ab8000802304ac0088089005a070456b816302a2073a008c09b02561af420e8239030e00440c08593057a073a008c12b013600b40e08163030e08c40088587039d004656b841d0ace068424b84e90076051407b804901be3d140af80db18ba0b4400880cd039e03d454840df892e00ec0a280f70092107406f851305a2221c06680f5013d0af602b816e830344bc0c08f84853b) (q (ReplayFast.packedGroup 6 0x10c4208be30e261ff43b185c5113e4d14a18963128a201d439c875718f2104c5b280bf196212d4138812480871d8c2e2889f00864d14a28875700962604c0b8cbd19662d9cc808be5315661c2021c763113e01643b1889f293a32f46598763113e010c2e282f518f61d8c644889f0086171405f80a508a1012e050820724fa012a05fc76302923252050c0a10b0502de2cb81e68143170403a80ef019a637c0bc80a124c218049e6865b00be1bfc2df8001081602fc35d40a1b1be06cc0d895e302f205ac07780cd039a227c9f394130776028441a87490142044c0808c2918d22f8c05b841709621c7cc2f94a1059e37649d08b6481df06bcc6f40cd886e1964c1a4075819a01d421b865b0c02275203ac5830cb260d4082807513a903363b195e30bfa4f3494292f9307a1bfc0de9591019a17f497c93cd035e04dc2a5800103c616c433140e18fde07fa031c063097d0136070804c81d70ca488240dd82ce29da067c0011a3206ccc3440a3814617b4259892909ba14ec4878c3f127e4a941fa8a38819b033c06686ba81770fd41bd407780d21672033c21d03d24c12027c067009e03aa033c0670ac210ac97a404f80ce1df419487cd095a013c0b08559017601dc06e92c30205037602785630cc2037205dc02503ee04ca027c067095a0ca42b092f50efa1f3440592e51092059c012804f2eb603c2027c0670ac24bd440580bb01ee013a05dc32900ce1df4424856b25c9019e03380bb0ac658e433085ad0cc2019c05d81610652035cb1c82ef14ee14acc3e87512ff6053418740bb949a03aa033c32925ca035c3e680bb0ea25fec4c580ef077e5a34bd28a610e56019c3ba92c30dad03be19492e501ae5e64bd283be81770ca497280d70f9a202c07794ab25ea5bc4bd2830f01ce0efc05d820d039103de2aa866081e306ac2b540ef81d60ca497280d7084615aa075d6390cc661f2033c3290f9a053403382052ad2599a070ca831f720b1c7e140df81ae2bc206ed63930f9036e4568c7f0c2a322a06bc2610f15034e972836904ba15aa068c6630ca607ca067c6bb0672046a066c3391585032e08f8ab081932084aca880531462a940f98001080a08643b640bf84de5bda030c0ef067a018205cc4ff09f63f4a05bccbd0bee31a205acc7d0ed231ea022c045192d02b622a86070af102ae8fb844f196d029e39484ee813f201c1a7409b813633dc3088cec8137185c3098d12813302e4635409184de352201bc60d155e181c01b408990862ab2001d39d0fca000a03ac00100bf017c146865a80bf1f3440b872700be01ae011805a80bf1f3440b87270dee1bc43e3948d00b620aca4e87a30da225742ec88a924be18f492b405183620012027c7cd03562562026d181235a0b247eb404ba812074a024c807016901161758c94807706541d140398c5a1dc2009c7c9002500d60f7834280470afc0f94019800a006200fc0b70459005612f801480371ca4275401388ba0b34c2840118406196a007c33f1601001e03a81f0800b0044a6b80070556655c002828901c627e4000833b2956003c0da96b50026006c40380ff1c7a074472c8e8506ae03741238e9f029e007c09d84e7058a032417b823f0ade005a00fc641019d006e0098011001e535c0038001000a52ac3e680e30036007c067862d006a008c6df8770806b535c0da839d049e03440ad8644804718b40da81592d1a0c7200fc011000e000400780050026006c04589f90f9a14a4a60854308aa165c00f401ba9ae0004a5587cd0116038c4fc80f906a6006c09d8543033208240e1829b09ce089cb33401b80020d4c07c94d7036a038c4fc80cf0c8a04a42b396670155004e00889f9001e5ad4a6b8007000206d400294ab0556655c0719121063e45648d580dd06ae0d4c01c824723ba053c0098023019d004e9198ebf0f9a132c09d85430332069410494130d0e18bc91792230c42013424997672451003e008800501c6071401a800f21b6423c919801b019e18b4009401ba466423c06480f50027006c914400f806a032400281c5002227e4b5a94d7000e0004a55839d06760aac151808b01c600ec31681db019e51440078013008a01244df85bf08ee08ac0ed836a80931f34b3382e900d21bf40a340458fde0efc12b82e7113d004e00880e30116000400281c5000e535c155833b073a52ac4fc96b5006a032401d862d019e003ca28857d32ae01141b394130026416c86480db0111004e4138012801f1e943d88169001e169a01dd5b903be57440ae824f158a1e943518477129a004c8774035800a071400894d7000e0004a55839d13f21cdc07194af006a00ec0ef95d1020e057412780d30f4a5cb4273403b838a000431681db270e033cbb684e7064e58a49a683b5137e3014254859e806b001400894d7000e00041ce82a313f21cdc75f81ad03d213e444f401bab7205449174013814e427a007c43b0661001e007801129ae0014aa28013000e00d400d880709ce3afa01ac0110026001ca5794d700020e743a9875d113d006e4fc94af096e535c00087370116038c1bb801b0c5a4e1ca2c80cf087600cc090803a8037077cae8815d0029001e00d801113f25ad4a6b8001073a003c002954501c606d401a8707100e386c75f8eb11de6001c1e2933b03b6085c61d4035a9ae27e439b8001006a) (ReplayFast.packedGroup 6 0x44a294101885601beb18882f26b601bc021862d00822aaa07fc265297d012e025866281fb10ac03740ef8ac20c5408c406faed203bc3f28909149a010c65b8c9100de32bc63b848900a50226044807281f361b495a989081df1f9c52680ee81ef0cb41e140f3858252aa078c62d0cb20aba077c0431909036eb188016816b005cb1280be8013002405a409980120262067c00902010336004810e8193002407e40c5801221ca05fc0090b8902ee00481a88173002411140b3801221c2057c0090a7102ae0048e328153002444f40a380125f7a04fc009081d026e0048be4811f00245b3407380122aba038c009185501be0048cb880d70024208405f8012183a02dc0090b06183a02cc009015e0aac0478e32809706dc2eb40498ea2639c13198bc808b158404795da807300240224037a9565e6420181b3009d008e004828f05fa179c56d40218b7e11d445f81b50b3d000e004800300b1005ec3e800980d600dc13c804900d61f9c1868009004603fc039804b036606dc00b810712aa01e401b949f00be52749a280210a9a1ce4adc85630c1a14c401c80cd184e01c4648404b8092005cb1880f680930124186802300f256fc0f98017020e03fc4aa949f00d65274c0b8021300202ac05488470135012600b80ff00e603da011c017061a016c18680230ca603fc186809f293e0124025949d102a01cc01184250f9600dc3e6880500de158c051882f037a0b4c0f080170012527c186809b284a0c2c55b40a3806e005c07f830d0f4a1e8c3f382a91aee533c1b3855f22cd027e07f806b00e60c3401180370f9a2064a1f86f10e1e4d1400b8009293e010c01c80cd013632444c880a280d7005c07b404b80be00da024c0430012005ca4f830d0d6e03ca01cc01701fe010c59240378002002200bc0090632002400b80370226000201bc30d002e008c3a8872726d607543ca9839006e0124aee80c4806f005c004936b0f2a60e4025962500d600dc301856301a100de00b830d0012008c01b804b00d61d4439380390caa2ada01bc04b00d6005c01b800926d61e54c1c80ff03aa102c3a88727293e2014ae380b30c061f2c11081f9050e027ca12943281670d5c2b1910f0fee44ea035c0172c4a0c34011806b0c261844637406b802e58941868023293e5b4c63f404b823a005a01cd49f100a0d2200bc06b0012000401c8037100a086400b4039807258e405c40398012000402580b3006e002407f949f100a1f345958017192e30b406d8c8b060a02ec29d87d50b56252449693990b1655dc372812708260de415881c502120ccc636803901f102ce1868ca2809700dc004830d100a0004025806b01661a3410c816e816702cc035800901fe527c5958c97056209aa059c06b009630b2035c037061a20f4064404b819e002201bc037197e0c3407f962526b6012c035843301260342054c11b19f21844677404ba6b658940358433015100e63a980ff304e24ac1b140379042045c3e680370012527c1868c9f192600e4b1c8c2905621834634403781fe2c9a004c04b006e03fc0048aa1150e2ac41728b03284a01cc05f404b869a03c201bc30d293e2a8c0048a87006e104c55280ff00be178c077939b15521f7c55685ab050a01cc54f4037a93e2a8c01b805301660c340258aa4816702cc1868009150e1f34552894926724e642108ab1271a1d441f6840524ca2a5c17c8a8c816703fc53d8009150e09b41348a971a6629fc2029472806f0c3455280370166108499c804ba8ae012a059d49f154500dea4f8037154502a607f830d016500de01b8ab102d600245438d19061a03fc53d853b154a200454b8073086610c454f8a7f151a12d405485e3037e25144a4950727322a9ca01872d049502a6004805f150d00de1868aa5293e00dca1288a8806f00dc558853b061a2a9430885cf12924e6407f8a9714f62dd42188a8c806f02a453f803700122a1cb1c8aaa815310a455840378ec60c34552861101fe0b141228311006e02a408ec0ff00e500de8e38037017d03fe18480fe8237185c3098d14822f00245d640ffb08e03fa089c30d308e01acae3809281ff002454340f9826a322a05cc009176102967d280b91faa140c91040918e9e00943658090807f210c01f80f90226589400180ff280623b44b18c79190e1c4405240ff81fe09ca089c843265503fe01f92eb01f318b4406987c81ef0c3402d40f3999a3272004c0090676000455640f1861a2a92004c33b00020c3455280f3067603c40008aa10faa16ac0218aab316e1b9c0cf8aa30bc62a7c004949d027103ce19d80f100021f9c9b5805281e30cec00080ef861a0d42066c04318cd00463308471002214aa05fc3391539020e132856a80eb1df425386a104b244ac0418031071501ae23885610e4e027a029c0431555012ea128a9c8087012c3b18043108e0c34035404b8ec6012c02d804304fa0004304805e8097010c5568763014a571c000984716ca11f40009847164e605c13c8be300a630a2021c763113e010c420804b00b231e2025c04b0ec6227c4c0804b00861c4c42087fd0ec6227c643890910c6527405f816b196214ec30e84b501e61752025c763113e605c021884118521c4c3fe8763113e012c643833500b231e403a80a5a93a32c203acbe3043e30a413884150fc6140408094028097))) (q (ReplayFast.packedGroup 6 0xc8c0b694ad0872434a020c043008101f68fd91ff1f9647e4865849d0182221203dc0430c5a00cc2dc80ba8083061c020407380ba62c401a405d808601740244013828a0494009406f8b0600d2014c02901c606440d18ff4802316e40084003886a139c00140658b72150c25040358c5a02ec01a806e80c335ac059405780ae18b4c0b88af0175012600b80418086015c01f8133026e1e943d1804100c20194024807325c90196030804302661e8c3d28137007e027c032807b0093194c2b1804880f70d9c039c2a90ca501960218121100e08a4152815a80c3010c09a843302661e94a4e8121007e600403c810700c20d9c882809f1582083c36b814080c3041c03c804302ba4c0408d40578086062400b40479cba0382008d5c926e9003e00788210199003e0218ab100660042005c1b3001600fc023832f0606003c029c0e7002d003e005803f0366011c19783e12ca605ec0d88179001e02448a2400f83b60c6c000806f007e594c076800f1592032c082812700ae040417881150601011e01f965302f603b4a3994b1303604244608093228a00cc00081af001e0e54065400b836603b4005832901be4bd2005c1b300e601bc31681af0016020c13080532aba0364023835904320a02023c07303b603b40058053035e18b40d9806f0106167c1908065094611e406c955d04c203243e587cd06d20efc02387ef0696025c05e82dd0422053c0304073836603b40ef95d102ba4b943d2882f002d002e0d9862d00de03243e580830b7206bc0d9962903b603b4aae859f01b24b9406b89bd01f6002c11b808c80c3051c10940519b0e2124070404b80e6441201bd41317c620d404d4033830e04dc316811300dd008e09581290049006e090813301fa1f9c3f28135003610cc01f81f3004603bc1779633030a0124187855f023e50d4b5980f0804704cc3f3801b03e603f401f813508661f943f487a5004601f403d81230206194c882806515820d9a011c1330fce006c3f280d100f2041c9808102800707140e580e50afa000c05a806f0cb211bcaae80a10072010c06680010c0e022c0578099004605b403897f1006e0f9401980a88047416461e80610ada3fd2009c0130439000e00180db3162000e01190dd246607140e580e50006063c0c58f7f208e11340ae8091053e077a011c0230c5a01bc02580bb0007043c001404bb162008e06d804b00a2556401181f280a307140e58051044a27a40014023844a008c30c80b8823752740814055823601541028aba823713bc14c814a8123024400080e70199045e08d8038809b198c0d8804c812303cc2018043009d007608f801d0121012e0218134807f000454b800300960334000945114fe00fc2dc8aa48097000454b8003031a514453f804b022d063600080cc822700d400140f78b7252541a385730f9a0d12009c0130226058401288d504b603da064c0430037032400d40898112006a063c0c7003500ce019801a80bb017400d40f981f2006a0c4d2eb00350246048801a806f00dc00d4045808a006a03ac0750035019e033801a814f029c00d404f809e006a08cc1190035004e009801a803b007400d4187949a006a013c02700350616148801a8307584400d41819b06006a0bfc4f10035040e081801a82e762cc00d4115822a006a0b7cadf003505a62ab801a810b021400d40d581aa006a0b3c56100350446088801a82cb14ac00d416395a6006a0b0c2cd0035057ec48801a82b711c400d4159a73e006a0abc2c30035055614a801a82a70bb400d415184de006a0a7c76312a905366b6801a8293189400d4147b0a2006a0a2d0a30035050e0fa801a8283352400d413fa81e006a09dc82d003504e6a06801a826f589400d4135a6b6006a099d36b003504c60a9801a825f1b3400d412b8d96006a094c6c90035049e3aa801a824b1d4c00d41218ea2006a08fc72b00350476394801a82271c9400d41098ec60c42080c307003503fe3bd801a81ef1de400d40f18eea006a070c77d003503262fe8108811f032402e808f02021632064c0430035028607080a0804718b401140598a360162056c5470159012e025806e815f152407b401380fa004a01ac035017502a6064806a803702bc054862d00de040400d8035000502be05a80af03e503be3f38d76801f003c1b08a8681c700a4822818921b5022e071808b0c0e02c203bd2bb03ca1fac4f6807681cf03f49a740c781de039c2b0405d949a005a019c753018e00ca02bc1fd00ba4d82024c0570091037666291e2817f18b416a85bf0175020e05d800280a702fc2dc80bf02ca037407f9765010606cc078805281ff605c06e80bf0c5a02ec211800281bb02fc06e806f0c5a02ec08940dd82ca5d9404180bf00de02a2041c0830ef902fe0b28017017e201c08e80ff0402086406e411d8ea21df43ba93952ec902361ca808d056a2f8a038c92100e10386aae80e0823717b404c40898652013c06b8cfe80e70a941b3404988c244f432a9254803701bc2dc804a80072a8400180cc80230224552400380a6000c0398a9710064bac0088a9f151a2a7438f84b12b8e527453f8aa904e21d34388866b26d900463a88aad02362a9402493710c0e527425580110035046e4218072822f2a9401fc03f00e5044e066985700a5043e42680cd109a0cdc31680168213) (q (ReplayFast.packedGroup 6 0x3437b870b0dfe4bd4088835d006a181c00492e3117e058c07c8266801b05742b68043001a0474303838e801b000c0d8804303060026001800701ce05e4006808d0012188401c400d8006158c0bd800702f2017c02b81af006a167c231815d25c6039c0ee855b03ce1f3c2f181b129560ca408681cd02d6010c00697650022049c0aa827f28e6129c17883ed23ee086c0d38893111e258c49f80150d3260243a28d0c802b000c0b58d3729463372008c00701ce015c047981b006e06ec20d9412801b001c001804301aa01d4026808e800f00fc001804300ae001c006880700660484ae78079020e60043d287e5002205741b39105013e0a9410782290dae057a008c0030086003400d87cb000e00cc08380572b9e1f9411b8079084a1f9c2439633036660040d881af007e4c046e780110166027c1178063010e2d12008c0070086003401993010006573c3f287a500ae600408380790242006c403803f023e050411086d701f6548a006c04900f601240018007001a05740d880fb00ae06bc021862d019202ec21287cb02fa06cc0ee8097012a060c032836500fe178c08a801109ce049c1784011801a04340168006801b015c0018007035e00fc02180490c5a02ec0ed81dd0b3e5574882809f00a252fc4de804b01c1001e0378048800b01bc00b4003800e010c0c0800100ba001c02180032f3200cc08f8057004a004421a8139309d000e0038001008601740068057006a076c0ee80730cb2007400181512eca00842c4804a8007017402b8035008600cc00380012f32060400181b5086a139c002811f0272021400a40058002010c02e8033000e5e6400280350192006402d818102ae0b2ca5780248033017401a87cd001a530a002c0072f321f34018802b00860174019800d00ae00d403480050cb206042bb859509ce10d421d81b5028a00560528008800b017401a80c9002a077401580b1004e001400688b9006200bc00c812d003d009e021805d0066045a00fc05d008600cc004401580ba1f3400680ac8023001c006804300ae05cc01284e700b200ea003c027000e027c0358329002a02ac00f800d006a5c4c0db81dd052600440ed81dd001a010c0f58051137a0382013c00700a6027a00fc007002a0034021805700d6027c055832901ce009c09e80170192198c01a805b003e014408e954d0ad605bc0238a5902a5009e003809f01ce005ca6b800700d6027c00fc42f0cc600d42c880b6800f005400094e1009200d406480430066005400094e1001a001c0fd84530cc6016ca6b85c10b7e047401382ca800f005400094e10166010c019862d001a015c0ee91050f56001ca6b953f0262132c21a84e70052196403e40078002010c02b800d220a0cac0ed81dd002a538405980350066007c00381270cb255740db81b502b20bc46d28114804b003402b843509ce2b1a00fc00d00ae10d405984c8802b1c2c3808709001a010c02b804100ce007c012809104ee09ec0a1803f09ce1f34019801b3002564400a9633007a44141b0821100aa030a01ec091007e1c2c3808709045260b41b34025803e00f404f805303ba003401e806b013e0f5c13f82930506007c02181db004a21240a640258086015ca5f8025029a0d9c097982a807b007c01e8041001a010c0308007008a03b40b3406180c20312022c01f0082003402b8001220a1ec43d287010df2010c419801701fe00d432c81db1b4a04644de859c807b03a4a53401f80820034038801f08a6535c0e3401f80e20104033800d0086015c04f806b07ae09fc00f8367296e0114006805707be064c1b780e7006d007e038809f04fe0104033870b0e021c2437c800d00ae5e54bcf8233003e064c01e82c7011d01c602080670e161c2402180570122050c09a84e6808301c4020808080ab0cb438087090df2015402f4081802e01c6006804300ae00cc038808107ba000407580d30cc5020602180330e021be402b843505ae03fa038c05707a610d413a809e80cf019c036c043026a005a033c00d00ce00a418f804300661c2c38087090df203240ee801f0cee05fc08b40678e021c2437c800d008603fc0368119158e098c000803503b6077416a87cd0102339a006c04300ae043403985e300ba00cc0648001010600340b3806700e2139c0458663005b0734016407182ce0464131809115e2031c07681c680cf010c0198057086a0f4c0488088801b020c039805d0086032401985e3021a015c0458663039a0034273802d80ae01c401b8039064605b43b280cf29590036039805d0116198c0ee800101e6589c02e80730116198c00080f3014606dc0f584630372104c19483e906ba00b41f680350a86079c3f587cf0106023c40581dd039a1f3402180c90bc60434006830f04c605940a4818300ce029c021803300ae00dc01c80090132024cc4a8621134226748fb8963112205dcaa08b32801b0174039866303d6077404180350b8215f40218033019218b402b815b01c205a4c3689bd260a36c411e80a7167a00dc01c800901320034049862104aa0374724810a8127010c049400d808600cc00686350c420272049c033011b015ca09408b8ac601ca041c07300ba00d42e080c90086020c331805b0b7e04740134083808601cc02e818100025f6c06480330bc6043402b81cd013e02cc03880370072) (ReplayFast.packedGroup 3 0x3c0008009000a001c07e80090006010c02783d50275002600181b3000e000c02180570012003400880ed001606c4083800101e62bc4187832906ce049c17892bb027e4ba2005c01101da003400480070006010c02b80330122002c19488db05260d9c02883db024e05d40b881b1006a02fc03b82f080170044001806b018a002a008c06d008603840068009000606bc003800103b6077401a8329004605841b380512d6628dc2cf400d8012015c003804300020ca402894be8013000c0ae80070362039c0048017000606bc021803503ba03d407b8125282a004a004c007000605740d8817b065203ec02b81af0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40309 : (runProg 6 (evenMask 217) (s40309,get4 s40309 0) p40309).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40309 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u57 (R u53 Z3122 53) 57),Z7069,(R u1 Z4 1)⟩,⟨Z890,Z4380,Z7739,Z890⟩,⟨Z1520,(R Z5485 u124 124),Z1520,Z1520⟩,⟨Z2377,Z6242,Z2377,Z2377⟩⟩,⟨⟨(R u68 Z174 68),Z3422,Z7250,(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),(R Z4773 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1808,(R (R Z5618 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2599,Z6474,Z2599,Z2599⟩⟩,⟨⟨(R u65 Z424 65),Z3637,Z7430,(R u65 Z424 65)⟩,⟨Z1209,(R (R Z4901 u78 78) u124 124),Z1209,Z1209⟩,⟨Z1990,Z5736,Z1990,Z1990⟩,⟨(R u117 Z2745 117),Z6727,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z654,Z3840,(R Z7602 u111 111),Z654⟩,⟨Z1370,Z5281,Z1370,Z1370⟩,⟨Z2196,Z5986,Z2196,Z2196⟩,⟨(R u57 Z2914 57),Z6859,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3211,Z7105,(R u65 Z25 65)⟩,⟨Z938,(R (R (R Z4459 u32 32) u96 96) u124 124),(R Z7776 u104 104),Z938⟩,⟨Z1590,(R (R Z5514 u32 32) u96 96),Z1590,Z1590⟩,⟨Z2415,Z6286,Z2415,Z2415⟩⟩,⟨⟨Z243,Z3475,Z7288,Z243⟩,⟨Z1108,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1108,Z1108⟩,⟨(R u4 Z1838 4),(R (R Z5636 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2649,(R Z6521 u111 111),Z2649,Z2649⟩⟩,⟨⟨(R u106 Z476 106),Z3686,Z7457,(R u106 Z476 106)⟩,⟨(R u57 Z1245 57),(R (R Z5121 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2034,Z5806,Z2034,Z2034⟩,⟨(R u53 Z2762 53),Z6759,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z670,Z3884,(R Z7646 u104 104),Z670⟩,⟨Z1394,(R (R Z5343 u32 32) u96 96),Z1394,Z1394⟩,⟨(R Z2238 u111 111),Z6042,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2936 121),Z6915,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u64 Z3275 64),(R Z7134 u111 111),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z976 4),Z4538,Z7810,(R u4 Z976 4)⟩,⟨(R u65 Z1700 65),(R Z5556 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2464 64),(R Z6340 u111 111),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R Z306 u15 15),Z3538,Z7343,(R Z306 u15 15)⟩,⟨Z1127,(R Z4847 u78 78),Z1127,Z1127⟩,⟨(R u117 Z1911 117),(R (R Z5652 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2681,(R Z6590 u111 111),Z2681,Z2681⟩⟩,⟨⟨(R u4 Z548 4),Z3735,Z7490,(R u4 Z548 4)⟩,⟨Z1300,Z5207,Z1300,Z1300⟩,⟨(R u57 Z2102 57),(R Z5835 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2810 53),Z6784,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4032 u78 78),(R (R Z7675 u104 104) u111 111),(R u79 Z748 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5403,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2275,Z6114,Z2275,Z2275⟩,⟨(R u57 Z2955 57),Z6978,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3359,Z7217,(R u4 Z157 4)⟩,⟨(R u68 Z1013 68),Z4676,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1761,(R (R Z5591 u32 32) u96 96),Z1761,Z1761⟩,⟨(R (R (R Z2504 u104 104) u111 111) u128 128),Z6410,(R (R (R Z2504 u104 104) u111 111) u128 128),(R (R (R Z2504 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z353 4),Z3583,(R Z7377 u104 104),(R u4 Z353 4)⟩,⟨Z1169,(R (R Z4880 u78 78) u124 124),Z1169,Z1169⟩,⟨Z1957,Z5704,Z1957,Z1957⟩,⟨(R u53 Z2724 53),(R (R Z6662 u104 104) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3787,(R Z7555 u104 104),(R u68 Z587 68)⟩,⟨Z1335,(R (R Z5242 u32 32) u96 96),Z1335,Z1335⟩,⟨(R u106 Z2174 106),Z5864,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2848 117),Z6825,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z814 1),Z4240,Z7707,(R u1 Z814 1)⟩,⟨Z1490,(R (R Z5439 u32 32) u96 96),Z1490,Z1490⟩,⟨(R Z2347 u111 111),Z6178,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u57 Z3014 57),Z7032,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 (R u117 Z3148 117) 121),Z7073,(R u1 Z9 1)⟩,⟨Z899,(R (R Z4439 u32 32) u96 96),(R Z7748 u104 104),Z899⟩,⟨Z1544,(R Z5496 u124 124),Z1544,Z1544⟩,⟨(R u106 Z2386 106),Z6254,(R u106 Z2386 106),(R u106 Z2386 106)⟩⟩,⟨⟨(R u1 Z186 1),Z3428,(R Z7254 u111 111),(R u1 Z186 1)⟩,⟨Z1076,(R Z4794 u78 78),Z1076,Z1076⟩,⟨Z1816,(R (R Z5623 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2608,Z6486,Z2608,Z2608⟩⟩,⟨⟨(R u65 Z431 65),Z3645,(R Z7438 u104 104),(R u65 Z431 65)⟩,⟨Z1218,Z5072,Z1218,Z1218⟩,⟨Z2003,Z5749,Z2003,Z2003⟩,⟨(R u117 Z2750 117),Z6734,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z658,Z3866,(R (R Z7620 u104 104) u111 111),Z658⟩,⟨Z1375,Z5290,Z1375,Z1375⟩,⟨Z2210,Z5998,Z2210,Z2210⟩,⟨(R u57 Z2920 57),(R (R Z6871 u104 104) u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3237,Z7116,(R u65 Z29 65)⟩,⟨Z952,(R (R Z4463 u32 32) u96 96),(R Z7783 u104 104),Z952⟩,⟨Z1594,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1594,Z1594⟩,⟨(R Z2425 u15 15),Z6306,(R Z2425 u15 15),(R Z2425 u15 15)⟩⟩,⟨⟨Z251,Z3493,Z7297,Z251⟩,⟨Z1115,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨(R u68 Z1859 68),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2662,Z6542,Z2662,Z2662⟩⟩,⟨⟨(R Z514 u15 15),Z3692,Z7464,(R Z514 u15 15)⟩,⟨(R u121 Z1268 121),(R (R Z5125 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2042,(R Z5811 u124 124),Z2042,Z2042⟩,⟨(R u117 Z2782 117),Z6767,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z676,Z3950,Z7650,Z676⟩,⟨Z1409,(R (R Z5347 u32 32) u96 96),Z1409,Z1409⟩,⟨Z2242,Z6058,Z2242,Z2242⟩,⟨(R u121 Z2940 121),Z6933,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3317,Z7143,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z984 4),Z4552,(R Z7821 u104 104),(R u4 Z984 4)⟩,⟨Z1718,Z5564,Z1718,Z1718⟩,⟨(R u64 Z2468 64),Z6358,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u79 Z327 79),Z3546,Z7349,(R u79 Z327 79)⟩,⟨Z1135,(R Z4852 u78 78),Z1135,Z1135⟩,⟨Z1919,(R Z5660 u124 124),Z1919,Z1919⟩,⟨Z2698,Z6610,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z557 4),Z3741,Z7510,(R u4 Z557 4)⟩,⟨Z1310,(R Z5219 u124 124),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5839,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2820 53),Z6791,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R (R Z4138 u32 32) u96 96),Z7683,(R (R u79 Z756 79) u111 111)⟩,⟨Z1470,Z5422,Z1470,Z1470⟩,⟨Z2295,Z6130,Z2295,Z2295⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6987,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3380,Z7227,(R u68 Z162 68)⟩,⟨(R u53 Z1027 53),Z4696,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6428 u104 104),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3591,(R (R Z7385 u104 104) u111 111),(R u68 Z371 68)⟩,⟨Z1177,(R Z4884 u78 78),Z1177,Z1177⟩,⟨Z1970,Z5719,Z1970,Z1970⟩,⟨(R u53 Z2731 53),Z6674,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z595,Z3801,(R Z7572 u104 104),Z595⟩,⟨Z1339,(R (R Z5246 u32 32) u96 96),Z1339,Z1339⟩,⟨(R u106 Z2178 106),(R Z5869 u124 124),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z2871,Z6830,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4262 u32 32) u96 96),(R Z7719 u104 104),(R u65 Z849 65)⟩,⟨Z1498,(R Z5451 u124 124),Z1498,Z1498⟩,⟨Z2352,Z6202,Z2352,Z2352⟩,⟨(R u121 Z3038 121),Z7049,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3183,(R Z7079 u111 111),(R u1 Z14 1)⟩,⟨Z911,(R (R Z4444 u32 32) u96 96),(R Z7755 u104 104),Z911⟩,⟨(R (R Z1552 u78 78) u96 96),Z5505,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2402,Z6266,Z2402,Z2402⟩⟩,⟨⟨(R u65 Z208 65),Z3452,(R Z7262 u111 111),(R u65 Z208 65)⟩,⟨Z1098,(R Z4806 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1825 4),(R (R Z5628 u32 32) u96 96),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2613,Z6506,Z2613,Z2613⟩⟩,⟨⟨Z452,Z3672,Z7442,Z452⟩,⟨(R Z1230 u96 96),Z5101,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5790,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u53 Z2754 53),Z6738,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z662,Z3875,Z7633,Z662⟩,⟨Z1385,Z5305,Z1385,Z1385⟩,⟨Z2219,Z6014,Z2219,Z2219⟩,⟨(R u57 Z2928 57),Z6879,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3261 u111 111) u128 128),Z7123,(R u65 Z33 65)⟩,⟨Z961,(R (R Z4467 u32 32) u96 96),(R Z7788 u111 111),Z961⟩,⟨(R u79 Z1598 79),Z5533,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2456,Z6318,Z2456,Z2456⟩⟩,⟨⟨(R Z276 u78 78),Z3503,(R Z7304 u111 111),(R Z276 u78 78)⟩,⟨Z1119,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1119,Z1119⟩,⟨(R u53 Z1874 53),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2668,Z6556,Z2668,Z2668⟩⟩,⟨⟨(R Z519 u15 15),Z3722,(R Z7474 u104 104),(R Z519 u15 15)⟩,⟨(R u121 Z1276 121),Z5158,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2052,(R Z5815 u124 124),Z2052,Z2052⟩,⟨(R u117 Z2786 117),(R Z6773 u104 104),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z733 79),(R Z3984 u78 78),(R Z7661 u104 104),(R u79 Z733 79)⟩,⟨(R Z1419 u32 32),(R (R Z5351 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R Z2265 u42 42),(R Z6078 u104 104),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u121 Z2944 121),Z6944,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3335,(R Z7161 u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z990 4),Z4600,(R (R Z7834 u104 104) u111 111),(R u4 Z990 4)⟩,⟨(R Z1736 u42 42),Z5582,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2472,(R Z6378 u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u4 Z339 4),Z3563,Z7358,(R u4 Z339 4)⟩,⟨Z1146,(R (R Z4856 u78 78) u124 124),Z1146,Z1146⟩,⟨Z1935,(R Z5684 u124 124),Z1935,Z1935⟩,⟨(R Z2713 u124 124),(R Z6630 u104 104),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z564 4),Z3757,Z7522,(R u4 Z564 4)⟩,⟨Z1319,(R Z5232 u124 124),Z1319,Z1319⟩,⟨(R u121 Z2126 121),Z5849,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2834 117),(R Z6803 u111 111),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4178 u124 124),(R Z7691 u104 104),(R Z780 u15 15)⟩,⟨Z1474,(R Z5428 u124 124),Z1474,Z1474⟩,⟨Z2319,(R Z6146 u104 104),Z2319,Z2319⟩,⟨(R u57 Z3000 57),Z6999,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3386,Z7236,(R u68 Z166 68)⟩,⟨(R u53 Z1038 53),(R Z4721 u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1790,(R (R Z5600 u32 32) u96 96),Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6442,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z387,Z3596,Z7393,Z387⟩,⟨Z1181,(R Z4888 u78 78),Z1181,Z1181⟩,⟨(R Z1974 u104 104),Z5723,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u117 Z2737 117),(R Z6690 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u79 Z637 79),Z3808,Z7578,(R u79 Z637 79)⟩,⟨Z1347,Z5257,Z1347,Z1347⟩,⟨(R u106 Z2183 106),Z5954,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2878,Z6839,Z2878,Z2878⟩⟩,⟨⟨Z873,(R (R Z4318 u32 32) u96 96),(R Z7724 u111 111),Z873⟩,⟨Z1506,(R Z5461 u124 124),Z1506,Z1506⟩,⟨Z2362,Z6214,Z2362,Z2362⟩,⟨(R Z3050 u124 124),Z7057,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3206 u128 128),(R Z7089 u104 104),(R u65 Z20 65)⟩,⟨Z916,(R (R Z4454 u32 32) u96 96),Z7761,Z916⟩,⟨Z1568,(R (R Z5509 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2407,Z6278,Z2407,Z2407⟩⟩,⟨⟨Z225,Z3469,(R (R Z7280 u104 104) u111 111),Z225⟩,⟨Z1103,(R Z4814 u78 78),Z1103,Z1103⟩,⟨(R u4 Z1833 4),(R (R Z5632 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2639,Z6514,Z2639,Z2639⟩⟩,⟨⟨(R Z465 u42 42),Z3680,Z7449,(R Z465 u42 42)⟩,⟨(R Z1234 u96 96),(R (R Z5116 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2029 u111 111),Z5795,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2758 53),Z6744,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z666,Z3879,Z7641,Z666⟩,⟨Z1390,(R (R Z5314 u32 32) u96 96),Z1390,Z1390⟩,⟨Z2230,Z6022,Z2230,Z2230⟩,⟨(R u121 Z2932 121),Z6904,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u64 Z3267 64),Z7128,(R u4 (R u1 Z38 1) 4)⟩,⟨Z968,Z4520,Z7801,Z968⟩,⟨(R u1 Z1663 1),Z5541,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u64 Z2460 64),Z6330,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨Z281,Z3530,Z7333,Z281⟩,⟨Z1123,(R Z4842 u78 78),Z1123,Z1123⟩,⟨(R u117 Z1903 117),(R (R Z5648 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2673,(R Z6578 u104 104),Z2673,Z2673⟩⟩,⟨⟨Z535,Z3729,Z7479,Z535⟩,⟨Z1282,(R Z5191 u124 124),Z1282,Z1282⟩,⟨Z2056,Z5830,Z2056,Z2056⟩,⟨Z2806,Z6780,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z739 79),(R Z4008 u78 78),(R Z7667 u104 104),(R u79 Z739 79)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5372,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u106 Z2269 106),Z6094,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u57 Z2948 57),(R Z6968 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3352,Z7179,(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R Z4638 u124 124),(R (R Z7840 u104 104) u111 111),(R u68 Z1006 68)⟩,⟨(R u106 Z1749 106),Z5586,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2493,Z6388,Z2493,Z2493⟩⟩,⟨⟨(R u4 Z346 4),Z3575,(R Z7364 u104 104),(R u4 Z346 4)⟩,⟨Z1160,(R Z4869 u78 78),Z1160,Z1160⟩,⟨Z1942,(R Z5695 u124 124),Z1942,Z1942⟩,⟨(R Z2717 u124 124),Z6646,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z580 68),Z3778,Z7535,(R u68 Z580 68)⟩,⟨Z1328,(R (R Z5238 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u106 Z2166 106),Z5858,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2844 117),Z6819,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z784 u32 32),Z4212,Z7695,(R Z784 u32 32)⟩,⟨Z1479,(R (R Z5432 u32 32) u96 96),Z1479,Z1479⟩,⟨(R Z2342 u111 111),(R Z6158 u111 111),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u57 Z3010 57),(R Z7023 u104 104),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3415,Z7244,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z4732,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1799,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1799,Z1799⟩,⟨Z2576,Z6462,Z2576,Z2576⟩⟩,⟨⟨(R u65 Z415 65),Z3620,Z7419,(R u65 Z415 65)⟩,⟨Z1205,(R Z4894 u78 78),Z1205,Z1205⟩,⟨Z1978,(R Z5729 u124 124),Z1978,Z1978⟩,⟨(R u117 Z2741 117),Z6716,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z641 79),Z3833,Z7588,(R u79 Z641 79)⟩,⟨Z1364,(R Z5265 u124 124),Z1364,Z1364⟩,⟨(R u106 Z2187 106),Z5970,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2908 u104 104),(R Z6845 u111 111),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨Z882,Z4340,(R Z7735 u104 104),Z882⟩,⟨Z1510,Z5476,Z1510,Z1510⟩,⟨(R Z2370 u42 42),Z6226,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3072,(R Z7062 u104 104),Z3072,Z3072⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 (R u53 Z3123 53) 57),Z7070,(R u1 Z6 1)⟩,⟨Z891,(R (R Z4422 u32 32) u96 96),(R Z7742 u104 104),Z891⟩,⟨Z1531,Z5486,Z1531,Z1531⟩,⟨(R u106 Z2379 106),Z6246,(R u106 Z2379 106),(R u106 Z2379 106)⟩⟩,⟨⟨Z175,Z3424,(R Z7251 u104 104),Z175⟩,⟨(R u117 Z1067 117),(R Z4780 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1813,(R (R Z5620 u32 32) u96 96),Z1813,Z1813⟩,⟨Z2601,Z6478,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z427 65),Z3639,Z7432,(R u65 Z427 65)⟩,⟨Z1211,(R (R Z4902 u78 78) u124 124),Z1211,Z1211⟩,⟨Z1995,Z5737,Z1995,Z1995⟩,⟨(R u117 Z2747 117),(R Z6728 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z655,Z3854,Z7608,Z655⟩,⟨Z1372,Z5283,Z1372,Z1372⟩,⟨Z2198,Z5989,Z2198,Z2198⟩,⟨(R u57 Z2916 57),Z6861,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u64 Z3219 64),Z7108,(R u65 Z26 65)⟩,⟨Z941,(R (R (R Z4460 u32 32) u96 96) u124 124),Z7778,Z941⟩,⟨(R u79 Z1591 79),(R (R Z5515 u32 32) u96 96),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2418,Z6294,Z2418,Z2418⟩⟩,⟨⟨Z248,Z3488,Z7294,Z248⟩,⟨Z1110,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1110,Z1110⟩,⟨(R u68 Z1848 68),(R (R Z5637 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2659,(R Z6522 u111 111),Z2659,Z2659⟩⟩,⟨⟨(R u106 Z482 106),Z3689,(R Z7458 u111 111),(R u106 Z482 106)⟩,⟨(R u57 Z1248 57),(R (R Z5122 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,Z5807,Z2036,Z2036⟩,⟨(R u53 Z2763 53),Z6760,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z671,Z3885,Z7647,Z671⟩,⟨Z1396,(R (R Z5344 u32 32) u96 96),Z1396,Z1396⟩,⟨Z2239,Z6046,Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z6928,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u64 Z3276 64),Z7135,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z978 4),Z4540,Z7813,(R u4 Z978 4)⟩,⟨(R u65 Z1703 65),Z5557,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2465,Z6342,Z2465,Z2465⟩⟩,⟨⟨(R u79 Z316 79),Z3539,Z7344,(R u79 Z316 79)⟩,⟨Z1128,(R Z4848 u78 78),Z1128,Z1128⟩,⟨(R u117 Z1913 117),Z5655,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2683,Z6602,Z2683,Z2683⟩⟩,⟨⟨(R u4 Z551 4),Z3737,Z7497,(R u4 Z551 4)⟩,⟨Z1302,(R (R Z5209 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5836 u124 124),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2817 53),(R Z6787 u104 104),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4038 u78 78) u124 124),(R Z7676 u104 104),(R (R u79 Z753 79) u111 111)⟩,⟨Z1447,Z5410,Z1447,Z1447⟩,⟨(R u106 Z2279 106),Z6118,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z2977 121),(R Z6979 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3373,Z7220,(R u4 Z158 4)⟩,⟨(R u68 Z1015 68),Z4680,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1765,(R (R Z5592 u32 32) u96 96),Z1765,Z1765⟩,⟨(R (R (R Z2505 u104 104) u111 111) u128 128),Z6418,(R (R (R Z2505 u104 104) u111 111) u128 128),(R (R (R Z2505 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u68 Z361 68),Z3585,Z7379,(R u68 Z361 68)⟩,⟨Z1172,(R Z4881 u78 78),Z1172,Z1172⟩,⟨Z1959,(R Z5705 u124 124),Z1959,Z1959⟩,⟨(R u53 Z2725 53),(R (R Z6664 u104 104) u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3789,(R Z7561 u111 111),(R u68 Z589 68)⟩,⟨Z1336,(R (R Z5243 u32 32) u96 96),Z1336,Z1336⟩,⟨(R u106 Z2175 106),Z5865,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2859,(R Z6826 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z817 1),(R Z4242 u124 124),(R Z7709 u111 111),(R u1 Z817 1)⟩,⟨Z1495,(R (R (R Z5440 u32 32) u96 96) u124 124),Z1495,Z1495⟩,⟨Z2348,Z6190,Z2348,Z2348⟩,⟨(R u57 Z3015 57),Z7038,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u121 (R u117 Z3149 117) 121),(R Z7076 u104 104),(R u1 Z11 1)⟩,⟨Z901,(R (R Z4441 u32 32) u96 96),Z7749,Z901⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5500 u124 124),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2388,Z6256,Z2388,Z2388⟩⟩,⟨⟨(R u65 Z202 65),Z3430,Z7255,(R u65 Z202 65)⟩,⟨Z1088,(R Z4799 u78 78),Z1088,Z1088⟩,⟨Z1817,(R (R Z5624 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2609,Z6493,Z2609,Z2609⟩⟩,⟨⟨Z436,Z3647,Z7439,Z436⟩,⟨Z1221,(R (R Z5075 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2016,(R Z5750 u124 124),Z2016,Z2016⟩,⟨(R u117 Z2751 117),Z6735,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z659,Z3868,(R Z7621 u104 104),Z659⟩,⟨Z1376,Z5291,Z1376,Z1376⟩,⟨Z2212,Z6002,Z2212,Z2212⟩,⟨(R u57 Z2922 57),(R Z6872 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3258 u111 111) u128 128),Z7118,(R u65 Z30 65)⟩,⟨Z954,(R (R Z4464 u32 32) u96 96),(R (R Z7784 u104 104) u111 111),Z954⟩,⟨(R u79 Z1595 79),(R (R Z5519 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R Z2426 u15 15),Z6310,(R Z2426 u15 15),(R Z2426 u15 15)⟩⟩,⟨⟨Z264,Z3495,Z7298,Z264⟩,⟨Z1116,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨(R u68 Z1860 68),(R (R Z5641 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2665,(R Z6546 u104 104),Z2665,Z2665⟩⟩,⟨⟨(R Z515 u15 15),Z3696,Z7466,(R Z515 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5126 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2044,Z5812,Z2044,Z2044⟩,⟨(R u117 Z2783 117),Z6768,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z677,Z3954,Z7656,Z677⟩,⟨(R Z1415 u32 32),(R (R Z5348 u32 32) u96 96),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2248,Z6062,Z2248,Z2248⟩,⟨(R u121 Z2941 121),Z6934,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3319,Z7154,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z986 4),Z4590,(R Z7824 u111 111),(R u4 Z986 4)⟩,⟨Z1724,Z5565,Z1724,Z1724⟩,⟨Z2469,Z6362,Z2469,Z2469⟩⟩,⟨⟨Z330,Z3547,Z7353,Z330⟩,⟨Z1137,(R Z4853 u78 78),Z1137,Z1137⟩,⟨Z1924,Z5661,Z1924,Z1924⟩,⟨Z2699,Z6614,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z560 4),Z3749,Z7513,(R u4 Z560 4)⟩,⟨Z1311,(R (R Z5222 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u121 Z2121 121),Z5843,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2821 53),Z6798,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R (R Z4140 u32 32) u96 96),(R Z7685 u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1471,Z5423,Z1471,Z1471⟩,⟨Z2299,Z6134,Z2299,Z2299⟩,⟨(R u121 Z2981 121),Z6992,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3382,Z7228,(R u68 Z163 68)⟩,⟨(R u53 Z1030 53),(R Z4697 u124 124),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1787,(R (R Z5596 u32 32) u96 96),Z1787,Z1787⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6430,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3593,(R Z7386 u104 104),(R u68 Z372 68)⟩,⟨Z1178,(R Z4885 u78 78),Z1178,Z1178⟩,⟨(R Z1971 u104 104),Z5720,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u53 Z2732 53),(R Z6678 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z599,Z3803,Z7574,Z599⟩,⟨Z1340,Z5247,Z1340,Z1340⟩,⟨(R u106 Z2179 106),(R Z5870 u124 124),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u64 Z2874 64),Z6834,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4264 u32 32) u96 96),(R (R Z7720 u104 104) u111 111),(R u65 Z851 65)⟩,⟨Z1499,Z5452,Z1499,Z1499⟩,⟨Z2356,Z6206,Z2356,Z2356⟩,⟨(R u121 Z3039 121),Z7053,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3203,Z7080,(R u1 Z15 1)⟩,⟨Z913,(R (R Z4446 u32 32) u96 96),(R (R Z7756 u104 104) u111 111),Z913⟩,⟨Z1553,(R Z5506 u124 124),Z1553,Z1553⟩,⟨Z2403,(R Z6270 u104 104),Z2403,Z2403⟩⟩,⟨⟨(R u65 Z212 65),Z3455,Z7268,(R u65 Z212 65)⟩,⟨Z1100,(R Z4809 u78 78),Z1100,Z1100⟩,⟨(R u4 Z1827 4),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2623,(R Z6510 u104 104),Z2623,Z2623⟩⟩,⟨⟨Z461,Z3674,Z7444,Z461⟩,⟨Z1231,(R (R Z5102 u32 32) u96 96),Z1231,Z1231⟩,⟨(R Z2026 u104 104),Z5792,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2755 53),Z6739,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z663,Z3876,Z7638,Z663⟩,⟨Z1387,Z5308,Z1387,Z1387⟩,⟨Z2223,Z6016,Z2223,Z2223⟩,⟨(R u57 Z2929 57),Z6897,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3263 u111 111),Z7124,(R u65 Z34 65)⟩,⟨Z964,(R (R Z4468 u32 32) u96 96),(R Z7791 u111 111),Z964⟩,⟨(R u79 Z1599 79),Z5534,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R u64 Z2457 64),Z6322,(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨Z277,Z3505,Z7305,Z277⟩,⟨Z1120,(R Z4838 u78 78),Z1120,Z1120⟩,⟨(R u53 Z1879 53),(R (R Z5645 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2669,(R Z6558 u111 111),Z2669,Z2669⟩⟩,⟨⟨(R u79 Z526 79),Z3725,(R Z7475 u104 104),(R u79 Z526 79)⟩,⟨(R u121 Z1277 121),(R Z5184 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2053,Z5821,Z2053,Z2053⟩,⟨(R u117 Z2787 117),Z6775,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z734 79),(R Z3987 u78 78),Z7662,(R u79 Z734 79)⟩,⟨(R Z1420 u32 32),Z5368,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2266 u42 42),(R Z6080 u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2945 121),Z6957,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3337,Z7163,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4604,(R Z7835 u104 104),(R u68 Z999 68)⟩,⟨(R Z1738 u42 42),Z5583,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u64 Z2473 64),(R Z6380 u104 104),(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u4 Z340 4),Z3566,(R Z7359 u111 111),(R u4 Z340 4)⟩,⟨Z1151,(R Z4857 u78 78),Z1151,Z1151⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R Z2714 u124 124),Z6634,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3762,Z7527,(R u4 Z566 4)⟩,⟨Z1320,Z5233,Z1320,Z1320⟩,⟨(R u121 Z2128 121),Z5852,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2835 117),Z6808,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z4202 u32 32) u96 96),Z7692,(R (R Z781 u15 15) u32 32)⟩,⟨Z1475,Z5429,Z1475,Z1475⟩,⟨Z2320,Z6150,Z2320,Z2320⟩,⟨(R u57 Z3001 57),Z7002,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3390,Z7238,(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R Z4724 u124 124),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1793,(R (R Z5601 u32 32) u96 96),Z1793,Z1793⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6450,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z3606,(R Z7405 u104 104),(R u1 Z389 1)⟩,⟨Z1182,(R Z4889 u78 78),Z1182,Z1182⟩,⟨Z1975,Z5724,Z1975,Z1975⟩,⟨(R u117 Z2738 117),(R Z6692 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u79 Z638 79),Z3809,Z7580,(R u79 Z638 79)⟩,⟨Z1349,Z5260,Z1349,Z1349⟩,⟨(R u106 Z2184 106),Z5958,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u64 Z2879 64),(R Z6842 u104 104),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z875,Z4328,(R Z7727 u111 111),Z875⟩,⟨Z1507,Z5462,Z1507,Z1507⟩,⟨Z2363,Z6218,Z2363,Z2363⟩,⟨(R u64 Z3069 64),Z7058,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3207 u128 128),Z7091,(R u65 Z21 65)⟩,⟨Z917,(R (R Z4456 u32 32) u96 96),(R Z7763 u111 111),Z917⟩,⟨Z1571,(R (R Z5510 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2409,Z6280,Z2409,Z2409⟩⟩,⟨⟨Z228,Z3470,(R Z7281 u104 104),Z228⟩,⟨Z1104,(R Z4822 u78 78),Z1104,Z1104⟩,⟨(R u4 Z1834 4),(R (R Z5633 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2646,Z6517,Z2646,Z2646⟩⟩,⟨⟨(R Z466 u42 42),Z3682,(R Z7450 u111 111),(R Z466 u42 42)⟩,⟨Z1235,(R (R Z5118 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2031,Z5801,Z2031,Z2031⟩,⟨(R u53 Z2759 53),(R Z6745 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z667,Z3881,Z7643,Z667⟩,⟨Z1391,(R (R Z5327 u32 32) u96 96),Z1391,Z1391⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u121 Z2933 121),Z6906,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u64 Z3269 64),(R Z7131 u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨Z969,Z4524,(R Z7803 u104 104),Z969⟩,⟨(R u65 Z1689 65),Z5551,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2461,Z6334,Z2461,Z2461⟩⟩,⟨⟨Z297,Z3531,(R Z7337 u104 104),Z297⟩,⟨Z1124,(R Z4843 u78 78),Z1124,Z1124⟩,⟨(R u117 Z1905 117),(R (R Z5649 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2675,(R Z6580 u104 104),Z2675,Z2675⟩⟩,⟨⟨(R u79 Z538 79),Z3730,(R Z7480 u111 111),(R u79 Z538 79)⟩,⟨Z1288,(R (R Z5195 u32 32) u96 96),Z1288,Z1288⟩,⟨(R u57 Z2095 57),Z5831,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2807 53),Z6781,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4016 u78 78),Z7669,(R u79 Z742 79)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5387 u124 124),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u106 Z2270 106),Z6102,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u57 Z2950 57),Z6969,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3353,Z7184,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),Z4641,(R Z7843 u111 111),(R u68 Z1008 68)⟩,⟨Z1750,(R (R Z5587 u32 32) u96 96),Z1750,Z1750⟩,⟨(R (R (R Z2501 u104 104) u111 111) u128 128),(R Z6390 u111 111),(R (R (R Z2501 u104 104) u111 111) u128 128),(R (R (R Z2501 u104 104) u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z347 4),Z3577,Z7366,(R u4 Z347 4)⟩,⟨Z1161,(R Z4874 u78 78),Z1161,Z1161⟩,⟨Z1945,Z5698,Z1945,Z1945⟩,⟨(R Z2718 u124 124),(R Z6654 u104 104),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z581 68),Z3780,(R Z7536 u111 111),(R u68 Z581 68)⟩,⟨Z1329,(R (R Z5239 u32 32) u96 96),Z1329,Z1329⟩,⟨(R u106 Z2169 106),Z5859,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u117 Z2845 117),Z6820,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u79 Z791 79),Z4220,(R Z7699 u104 104),(R u79 Z791 79)⟩,⟨Z1481,(R (R Z5434 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2344 u111 111),Z6162,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u57 Z3011 57),(R (R Z7024 u104 104) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3417,(R Z7245 u111 111),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1802,(R (R Z5606 u32 32) u96 96),Z1802,Z1802⟩,⟨Z2581,Z6466,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z418 65),Z3632,Z7421,(R u65 Z418 65)⟩,⟨(R Z1206 u32 32),(R (R Z4895 u78 78) u124 124),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z1982,Z5730,Z1982,Z1982⟩,⟨(R u117 Z2742 117),Z6719,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z644,Z3835,Z7593,Z644⟩,⟨Z1365,Z5266,Z1365,Z1365⟩,⟨(R u106 Z2188 106),Z5974,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z2909 u104 104) u128 128),Z6846,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z885,Z4356,Z7736,Z885⟩,⟨Z1517,Z5479,Z1517,Z1517⟩,⟨(R Z2374 u42 42),Z6234,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3076,Z7064,Z3076,Z3076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u121 (R u117 Z3136 117) 121),Z7071,(R u1 Z7 1)⟩,⟨Z895,(R (R Z4437 u32 32) u96 96),Z7743,Z895⟩,⟨Z1533,Z5487,Z1533,Z1533⟩,⟨(R u106 Z2380 106),Z6250,(R u106 Z2380 106),(R u106 Z2380 106)⟩⟩,⟨⟨(R u1 Z176 1),Z3425,Z7252,(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z4784 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1814,(R (R Z5621 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2602,Z6480,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z428 65),Z3641,Z7435,(R u65 Z428 65)⟩,⟨Z1212,(R (R Z5060 u32 32) u96 96),Z1212,Z1212⟩,⟨Z1998,Z5745,Z1998,Z1998⟩,⟨(R u117 Z2748 117),Z6732,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z656,Z3860,(R Z7615 u111 111),Z656⟩,⟨Z1373,Z5284,Z1373,Z1373⟩,⟨Z2204,Z5990,Z2204,Z2204⟩,⟨(R u57 Z2917 57),Z6865,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u64 Z3220 64),(R Z7112 u104 104),(R u65 Z27 65)⟩,⟨Z942,(R (R Z4461 u32 32) u96 96),(R Z7779 u111 111),Z942⟩,⟨Z1592,(R (R Z5516 u32 32) u96 96),Z1592,Z1592⟩,⟨(R Z2423 u15 15),Z6298,(R Z2423 u15 15),(R Z2423 u15 15)⟩⟩,⟨⟨Z249,Z3489,Z7295,Z249⟩,⟨Z1113,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u68 Z1853 68),(R (R Z5638 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2660,Z6526,Z2660,Z2660⟩⟩,⟨⟨(R Z487 u78 78),Z3690,Z7461,(R Z487 u78 78)⟩,⟨(R u57 Z1251 57),(R (R Z5123 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2038,(R Z5808 u124 124),Z2038,Z2038⟩,⟨(R u117 Z2780 117),Z6764,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z672,Z3886,Z7648,Z672⟩,⟨Z1398,(R (R Z5345 u32 32) u96 96),Z1398,Z1398⟩,⟨(R Z2240 u111 111),Z6050,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2938 121),(R Z6929 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3278 64),Z7141,Z88⟩,⟨(R u4 Z980 4),(R Z4544 u124 124),(R Z7819 u104 104),(R u4 Z980 4)⟩,⟨Z1706,Z5558,Z1706,Z1706⟩,⟨(R u64 Z2466 64),Z6350,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u79 Z321 79),Z3540,(R Z7347 u104 104),(R u79 Z321 79)⟩,⟨Z1129,(R Z4850 u78 78),Z1129,Z1129⟩,⟨(R u117 Z1914 117),Z5656,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2689,(R Z6606 u104 104),Z2689,Z2689⟩⟩,⟨⟨(R u4 Z554 4),Z3738,Z7502,(R u4 Z554 4)⟩,⟨Z1305,Z5213,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5837,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u53 Z2818 53),Z6789,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R (R Z4039 u78 78) u124 124),(R Z7679 u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1450,Z5414,Z1450,Z1450⟩,⟨(R u106 Z2281 106),Z6122,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6980,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3375,(R Z7221 u104 104),(R u68 Z160 68)⟩,⟨(R u68 Z1016 68),(R Z4681 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1770,(R (R Z5593 u32 32) u96 96),Z1770,Z1770⟩,⟨(R (R Z2506 u104 104) u128 128),Z6422,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u68 Z365 68),Z3586,Z7381,(R u68 Z365 68)⟩,⟨Z1175,(R Z4882 u78 78),Z1175,Z1175⟩,⟨Z1968,Z5717,Z1968,Z1968⟩,⟨(R u53 Z2728 53),(R Z6666 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3791,Z7567,(R u68 Z590 68)⟩,⟨Z1337,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1337,Z1337⟩,⟨(R u106 Z2176 106),(R Z5866 u124 124),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u64 Z2868 64),Z6827,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨(R u65 Z840 65),Z4245,(R Z7715 u111 111),(R u65 Z840 65)⟩,⟨Z1496,(R (R Z5441 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2350,Z6194,Z2350,Z2350⟩,⟨(R u121 Z3036 121),Z7042,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3158,Z7077,(R u1 Z12 1)⟩,⟨Z903,(R (R Z4442 u32 32) u96 96),Z7750,Z903⟩,⟨(R (R Z1549 u78 78) u96 96),Z5501,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),Z6258,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u65 Z206 65),Z3441,(R Z7259 u104 104),(R u65 Z206 65)⟩,⟨Z1093,(R (R (R Z4800 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1818,(R (R Z5625 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2610,Z6494,Z2610,Z2610⟩⟩,⟨⟨Z440,Z3651,Z7440,Z440⟩,⟨Z1224,(R (R Z5089 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2022,(R Z5751 u124 124),Z2022,Z2022⟩,⟨(R u117 Z2752 117),Z6736,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z660,Z3873,(R Z7624 u111 111),Z660⟩,⟨Z1377,Z5294,Z1377,Z1377⟩,⟨Z2215,(R Z6006 u104 104),Z2215,Z2215⟩,⟨(R u57 Z2926 57),Z6874,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3259 u128 128),Z7119,(R u65 Z31 65)⟩,⟨Z956,(R (R Z4465 u32 32) u96 96),(R Z7785 u104 104),Z956⟩,⟨(R u79 Z1596 79),(R (R Z5520 u32 32) u96 96),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2454,Z6312,Z2454,Z2454⟩⟩,⟨⟨Z270,Z3498,(R Z7301 u104 104),Z270⟩,⟨Z1117,(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),Z1117,Z1117⟩,⟨(R u68 Z1864 68),(R (R Z5642 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6550,Z2666,Z2666⟩⟩,⟨⟨Z517,Z3718,(R Z7468 u104 104),Z517⟩,⟨(R u121 Z1271 121),Z5134,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2046,Z5813,Z2046,Z2046⟩,⟨(R u117 Z2784 117),Z6769,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z678,Z3958,(R Z7657 u111 111),Z678⟩,⟨(R Z1417 u32 32),(R (R (R Z5349 u32 32) u96 96) u124 124),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R Z2263 u42 42),Z6070,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u121 Z2942 121),Z6935,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3321,(R Z7159 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z987 4),Z4592,Z7828,(R u4 Z987 4)⟩,⟨(R Z1734 u42 42),Z5571,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u64 Z2470 64),Z6370,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z334,Z3548,(R Z7356 u104 104),Z334⟩,⟨Z1141,(R Z4854 u78 78),Z1141,Z1141⟩,⟨Z1925,Z5673,Z1925,Z1925⟩,⟨Z2704,(R Z6618 u111 111),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z561 4),Z3754,Z7518,(R u4 Z561 4)⟩,⟨Z1315,Z5227,Z1315,Z1315⟩,⟨(R u121 Z2123 121),(R Z5847 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2822 53),(R Z6800 u104 104),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z758,Z4148,Z7688,Z758⟩,⟨Z1472,Z5424,Z1472,Z1472⟩,⟨Z2316,Z6138,Z2316,Z2316⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6995 u104 104),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3384,(R Z7232 u104 104),(R u68 Z164 68)⟩,⟨(R u53 Z1032 53),(R Z4699 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,(R (R Z5597 u32 32) u96 96),Z1788,Z1788⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6434,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),Z3594,Z7388,(R u68 Z377 68)⟩,⟨Z1179,(R (R Z4886 u78 78) u124 124),Z1179,Z1179⟩,⟨(R Z1972 u104 104),Z5721,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u53 Z2735 53),(R Z6680 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z609,Z3805,(R Z7575 u111 111),Z609⟩,⟨Z1341,Z5251,Z1341,Z1341⟩,⟨(R u106 Z2180 106),Z5871,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u64 Z2876 64),Z6835,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z859,Z4272,(R Z7721 u104 104),Z859⟩,⟨Z1500,Z5456,Z1500,Z1500⟩,⟨Z2357,(R Z6210 u104 104),Z2357,Z2357⟩,⟨(R u121 Z3040 121),Z7055,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3204,Z7086,(R u1 Z17 1)⟩,⟨Z914,(R (R Z4450 u32 32) u96 96),(R Z7757 u104 104),Z914⟩,⟨Z1564,(R Z5507 u124 124),Z1564,Z1564⟩,⟨Z2404,(R Z6272 u104 104),Z2404,Z2404⟩⟩,⟨⟨(R u65 Z218 65),Z3456,(R Z7275 u111 111),(R u65 Z218 65)⟩,⟨Z1101,(R Z4812 u78 78),Z1101,Z1101⟩,⟨(R u4 Z1828 4),(R (R Z5630 u32 32) u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2634,(R Z6512 u104 104),Z2634,Z2634⟩⟩,⟨⟨(R Z462 u42 42),Z3675,Z7446,(R Z462 u42 42)⟩,⟨(R Z1232 u96 96),(R Z5112 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5793 u124 124),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u53 Z2756 53),Z6740,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z664,Z3877,Z7639,Z664⟩,⟨Z1388,(R Z5311 u124 124),Z1388,Z1388⟩,⟨Z2224,(R Z6017 u111 111),Z2224,Z2224⟩,⟨(R u121 Z2930 121),(R Z6898 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u64 Z3265 64),(R Z7125 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨Z966,(R Z4502 u124 124),Z7792,Z966⟩,⟨(R Z1601 u96 96),Z5538,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2458,(R Z6326 u104 104),Z2458,Z2458⟩⟩,⟨⟨(R Z279 u78 78),Z3527,Z7316,(R Z279 u78 78)⟩,⟨Z1121,(R Z4840 u78 78),Z1121,Z1121⟩,⟨(R u53 Z1885 53),(R (R Z5646 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2671,Z6562,Z2671,Z2671⟩⟩,⟨⟨(R u79 Z531 79),Z3726,(R (R Z7476 u104 104) u111 111),(R u79 Z531 79)⟩,⟨(R u121 Z1279 121),Z5189,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2054,Z5822,Z2054,Z2054⟩,⟨(R u117 Z2788 117),(R Z6776 u111 111),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R Z3998 u32 32) u78 78) u96 96),Z7663,(R u79 Z736 79)⟩,⟨Z1422,(R Z5370 u124 124),Z1422,Z1422⟩,⟨Z2267,Z6082,Z2267,Z2267⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3341,(R Z7167 u111 111),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4608,(R (R Z7837 u104 104) u111 111),(R u68 Z1002 68)⟩,⟨(R u106 Z1743 106),(R Z5584 u124 124),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u64 Z2474 64),Z6382,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u4 Z341 4),Z3568,Z7360,(R u4 Z341 4)⟩,⟨Z1155,(R Z4858 u78 78),Z1155,Z1155⟩,⟨Z1939,Z5691,Z1939,Z1939⟩,⟨Z2715,Z6638,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z574 68),Z3763,(R Z7528 u111 111),(R u68 Z574 68)⟩,⟨Z1325,(R (R Z5235 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u106 Z2163 106),(R Z5854 u124 124),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2836 117),Z6813,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R Z4204 u32 32) u96 96),Z7693,(R (R Z782 u15 15) u32 32)⟩,⟨Z1476,Z5430,Z1476,Z1476⟩,⟨Z2321,Z6154,Z2321,Z2321⟩,⟨(R u57 Z3002 57),(R Z7003 u104 104),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3412,Z7240,(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R Z4726 u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1796,(R (R Z5603 u32 32) u96 96),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6454,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z3611,Z7407,(R u1 Z392 1)⟩,⟨Z1186,(R Z4890 u78 78),Z1186,Z1186⟩,⟨(R Z1976 u104 104),Z5725,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u117 Z2739 117),Z6694,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u79 Z639 79),Z3823,(R Z7582 u104 104),(R u79 Z639 79)⟩,⟨Z1358,Z5261,Z1358,Z1358⟩,⟨(R u106 Z2185 106),Z5962,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z2906 u104 104) u128 128),Z6843,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z877,Z4336,Z7728,Z877⟩,⟨Z1508,Z5463,Z1508,Z1508⟩,⟨Z2364,Z6220,Z2364,Z2364⟩,⟨(R u64 Z3070 64),Z7059,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3208 u128 128),Z7093,(R u65 Z22 65)⟩,⟨Z924,(R (R (R Z4457 u32 32) u96 96) u124 124),Z7764,Z924⟩,⟨(R (R Z1574 u15 15) u32 32),(R (R Z5512 u32 32) u96 96),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2412,(R Z6282 u111 111),Z2412,Z2412⟩⟩,⟨⟨Z237,Z3471,(R Z7284 u111 111),Z237⟩,⟨Z1105,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1105,Z1105⟩,⟨(R u4 Z1836 4),(R (R Z5634 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2647,Z6518,Z2647,Z2647⟩⟩,⟨⟨Z469,Z3683,Z7451,Z469⟩,⟨(R u57 Z1239 57),(R (R Z5119 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2032,(R Z5804 u124 124),Z2032,Z2032⟩,⟨(R u53 Z2760 53),Z6746,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z668,Z3882,Z7644,Z668⟩,⟨Z1392,(R (R Z5340 u32 32) u96 96),Z1392,Z1392⟩,⟨(R Z2236 u111 111),Z6034,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2934 121),Z6910,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u64 Z3270 64),Z7132,(R u68 (R u65 Z62 65) 68)⟩,⟨Z970,Z4528,(R (R Z7805 u104 104) u111 111),Z970⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u64 Z2462 64),Z6336,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨(R Z302 u15 15),Z3533,Z7339,(R Z302 u15 15)⟩,⟨Z1125,(R Z4844 u78 78),Z1125,Z1125⟩,⟨(R u117 Z1907 117),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2677,Z6586,Z2677,Z2677⟩⟩,⟨⟨Z543,Z3732,(R Z7483 u111 111),Z543⟩,⟨Z1296,Z5202,Z1296,Z1296⟩,⟨(R u57 Z2097 57),Z5833,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2808 53),Z6782,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4023 u78 78),Z7671,(R u79 Z743 79)⟩,⟨(R Z1444 u124 124),Z5388,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u106 Z2272 106),Z6106,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z2951 57),Z6972,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3355,Z7191,(R u4 Z155 4)⟩,⟨(R u68 Z1010 68),Z4656,(R Z7846 u111 111),(R u68 Z1010 68)⟩,⟨(R u106 Z1752 106),(R (R Z5589 u32 32) u96 96),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6394,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩⟩,⟨⟨(R u4 Z351 4),Z3581,(R Z7367 u111 111),(R u4 Z351 4)⟩,⟨Z1162,(R Z4875 u78 78),Z1162,Z1162⟩,⟨Z1948,(R Z5699 u124 124),Z1948,Z1948⟩,⟨(R u53 Z2721 53),(R Z6656 u104 104),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3784,Z7542,(R u68 Z583 68)⟩,⟨Z1331,(R (R Z5240 u32 32) u96 96),Z1331,Z1331⟩,⟨(R u106 Z2171 106),(R Z5860 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2846 117),Z6821,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u79 Z793 79),Z4222,Z7701,(R u79 Z793 79)⟩,⟨Z1484,(R (R Z5435 u32 32) u96 96),Z1484,Z1484⟩,⟨(R Z2345 u111 111),Z6170,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u57 Z3012 57),(R Z7025 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3418,Z7246,(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z4761 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1803,(R (R Z5607 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2582,(R Z6470 u104 104),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z421 65),Z3633,Z7424,(R u65 Z421 65)⟩,⟨(R Z1207 u32 32),(R (R Z4898 u78 78) u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z1984,Z5731,Z1984,Z1984⟩,⟨(R u117 Z2743 117),Z6721,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z650 u78 78),Z3837,(R Z7599 u104 104),(R Z650 u78 78)⟩,⟨Z1367,Z5267,Z1367,Z1367⟩,⟨Z2189,Z5978,Z2189,Z2189⟩,⟨(R (R Z2910 u104 104) u128 128),Z6852,(R (R Z2910 u104 104) u128 128),(R (R Z2910 u104 104) u128 128)⟩⟩,⟨⟨Z887,(R (R Z4370 u32 32) u96 96),Z7737,Z887⟩,⟨Z1518,Z5480,Z1518,Z1518⟩,⟨(R u106 Z2375 106),Z6236,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7065 u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u121 (R u117 Z3142 117) 121),Z7072,(R u1 Z8 1)⟩,⟨Z897,(R (R Z4438 u32 32) u96 96),Z7744,Z897⟩,⟨Z1535,Z5493,Z1535,Z1535⟩,⟨(R u106 Z2385 106),Z6253,(R u106 Z2385 106),(R u106 Z2385 106)⟩⟩,⟨⟨(R u1 Z180 1),Z3427,Z7253,(R u1 Z180 1)⟩,⟨Z1070,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1070,Z1070⟩,⟨Z1815,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1815,Z1815⟩,⟨Z2607,(R Z6482 u111 111),Z2607,Z2607⟩⟩,⟨⟨(R u65 Z430 65),Z3642,Z7437,(R u65 Z430 65)⟩,⟨Z1215,Z5069,Z1215,Z1215⟩,⟨Z2001,Z5748,Z2001,Z2001⟩,⟨(R u117 Z2749 117),Z6733,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z657,Z3861,(R Z7619 u104 104),Z657⟩,⟨Z1374,Z5288,Z1374,Z1374⟩,⟨Z2207,Z5994,Z2207,Z2207⟩,⟨(R u57 Z2918 57),(R Z6870 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3221 64),Z7114,(R u65 Z28 65)⟩,⟨Z944,(R (R Z4462 u32 32) u96 96),(R Z7782 u104 104),Z944⟩,⟨(R u79 Z1593 79),(R (R Z5517 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R Z2424 u15 15),Z6302,(R Z2424 u15 15),(R Z2424 u15 15)⟩⟩,⟨⟨Z250,Z3491,Z7296,Z250⟩,⟨Z1114,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨(R u68 Z1854 68),(R (R Z5639 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2661,Z6538,Z2661,Z2661⟩⟩,⟨⟨Z493,Z3691,(R Z7462 u104 104),Z493⟩,⟨(R u121 Z1265 121),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2040,Z5809,Z2040,Z2040⟩,⟨(R u117 Z2781 117),Z6766,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z675,Z3930,(R Z7649 u111 111),Z675⟩,⟨Z1404,(R (R Z5346 u32 32) u96 96),Z1404,Z1404⟩,⟨(R Z2241 u111 111),Z6054,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2939 121),Z6930,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u64 Z3281 64),(R Z7142 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z982 4),Z4548,(R (R Z7820 u104 104) u111 111),(R u4 Z982 4)⟩,⟨Z1712,Z5559,Z1712,Z1712⟩,⟨Z2467,Z6354,Z2467,Z2467⟩⟩,⟨⟨(R u79 Z322 79),Z3545,Z7348,(R u79 Z322 79)⟩,⟨Z1134,(R Z4851 u78 78),Z1134,Z1134⟩,⟨(R u117 Z1917 117),Z5657,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2693,(R Z6608 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u4 Z555 4),Z3739,Z7508,(R u4 Z555 4)⟩,⟨Z1308,Z5214,Z1308,Z1308⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5838,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2819 53),(R Z6790 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),Z4122,(R Z7682 u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1469,(R (R Z5418 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2293 u124 124),Z6126,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R u121 Z2979 121),Z6982,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3376,Z7223,(R u68 Z161 68)⟩,⟨Z1023,(R Z4683 u124 124),Z1023,Z1023⟩,⟨Z1777,(R (R Z5594 u32 32) u96 96),Z1777,Z1777⟩,⟨Z2507,(R Z6426 u104 104),Z2507,Z2507⟩⟩,⟨⟨(R u68 Z366 68),Z3589,(R Z7384 u104 104),(R u68 Z366 68)⟩,⟨Z1176,(R Z4883 u78 78),Z1176,Z1176⟩,⟨Z1969,Z5718,Z1969,Z1969⟩,⟨(R u53 Z2729 53),(R Z6668 u104 104),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3800,Z7568,(R u68 Z592 68)⟩,⟨Z1338,(R (R Z5245 u32 32) u96 96),Z1338,Z1338⟩,⟨(R u106 Z2177 106),(R Z5867 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z2869,Z6829,Z2869,Z2869⟩⟩,⟨⟨(R u65 Z845 65),Z4250,(R Z7718 u104 104),(R u65 Z845 65)⟩,⟨Z1497,(R (R Z5442 u32 32) u96 96),Z1497,Z1497⟩,⟨Z2351,Z6198,Z2351,Z2351⟩,⟨(R u121 Z3037 121),Z7043,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 Z3174 64),Z7078,(R u1 Z13 1)⟩,⟨Z908,(R (R Z4443 u32 32) u96 96),(R Z7751 u111 111),Z908⟩,⟨(R (R Z1550 u78 78) u96 96),Z5504,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2398 u78 78),Z6262,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3451,Z7261,(R u65 Z207 65)⟩,⟨Z1097,(R Z4801 u78 78),Z1097,Z1097⟩,⟨(R u4 Z1822 4),(R (R Z5627 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2611,Z6502,Z2611,Z2611⟩⟩,⟨⟨Z446,Z3671,(R Z7441 u111 111),Z446⟩,⟨(R Z1229 u96 96),Z5100,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2024 u104 104) u111 111),Z5789,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z2753,Z6737,Z2753,Z2753⟩⟩,⟨⟨Z661,Z3874,(R Z7627 u111 111),Z661⟩,⟨Z1384,Z5303,Z1384,Z1384⟩,⟨Z2217,Z6010,Z2217,Z2217⟩,⟨(R u57 Z2927 57),(R Z6878 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3260 u111 111) u128 128),(R Z7122 u104 104),(R u65 Z32 65)⟩,⟨Z958,(R (R Z4466 u32 32) u96 96),Z7787,Z958⟩,⟨Z1597,(R Z5529 u124 124),Z1597,Z1597⟩,⟨Z2455,Z6314,Z2455,Z2455⟩⟩,⟨⟨(R Z275 u78 78),Z3501,Z7303,(R Z275 u78 78)⟩,⟨Z1118,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1118,Z1118⟩,⟨Z1871,(R (R Z5643 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2667,Z6554,Z2667,Z2667⟩⟩,⟨⟨(R Z518 u15 15),Z3719,Z7470,(R Z518 u15 15)⟩,⟨(R u121 Z1274 121),Z5147,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2051,(R Z5814 u124 124),Z2051,Z2051⟩,⟨(R u117 Z2785 117),Z6770,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z732 79),(R Z3982 u78 78),Z7658,(R u79 Z732 79)⟩,⟨Z1418,(R (R Z5350 u32 32) u96 96),Z1418,Z1418⟩,⟨(R Z2264 u42 42),Z6074,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z2943 121),(R Z6940 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3331,(R (R Z7160 u104 104) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z989 4),Z4596,(R Z7833 u104 104),(R u4 Z989 4)⟩,⟨Z1735,Z5576,Z1735,Z1735⟩,⟨(R u64 Z2471 64),Z6374,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u4 Z335 4),Z3550,Z7357,(R u4 Z335 4)⟩,⟨Z1143,(R Z4855 u78 78),Z1143,Z1143⟩,⟨Z1931,Z5680,Z1931,Z1931⟩,⟨Z2705,Z6622,Z2705,Z2705⟩⟩,⟨⟨(R u4 Z563 4),Z3756,Z7520,(R u4 Z563 4)⟩,⟨Z1316,Z5231,Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z5848,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),Z6802,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4156,Z7690,(R (R Z779 u15 15) u32 32)⟩,⟨Z1473,Z5427,Z1473,Z1473⟩,⟨Z2318,Z6142,Z2318,Z2318⟩,⟨Z2999,Z6997,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3385,Z7234,(R u68 Z165 68)⟩,⟨(R u53 Z1033 53),Z4720,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1789,(R (R Z5599 u32 32) u96 96),Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6436,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z384 u104 104),Z3595,(R Z7392 u111 111),(R Z384 u104 104)⟩,⟨Z1180,(R Z4887 u78 78),Z1180,Z1180⟩,⟨(R Z1973 u104 104),(R Z5722 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2736 53),Z6682,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z621 u15 15),Z3806,Z7576,(R Z621 u15 15)⟩,⟨Z1346,Z5254,Z1346,Z1346⟩,⟨(R u106 Z2182 106),(R Z5872 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u64 Z2877 64),(R Z6836 u111 111),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z864,Z4296,Z7723,Z864⟩,⟨Z1505,Z5457,Z1505,Z1505⟩,⟨Z2358,(R Z6212 u104 104),Z2358,Z2358⟩,⟨(R u121 Z3041 121),Z7056,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3205 u128 128),Z7087,(R u1 Z18 1)⟩,⟨Z915,(R (R Z4452 u32 32) u96 96),(R Z7760 u111 111),Z915⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨Z2406,Z6274,Z2406,Z2406⟩⟩,⟨⟨(R u65 Z219 65),Z3458,(R Z7279 u104 104),(R u65 Z219 65)⟩,⟨Z1102,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1102,Z1102⟩,⟨(R u4 Z1831 4),(R (R Z5631 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2635,Z6513,Z2635,Z2635⟩⟩,⟨⟨(R Z464 u42 42),Z3679,(R Z7447 u104 104),(R Z464 u42 42)⟩,⟨(R Z1233 u96 96),(R (R Z5115 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5794,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u53 Z2757 53),(R Z6742 u104 104),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z665,Z3878,(R Z7640 u111 111),Z665⟩,⟨Z1389,Z5313,Z1389,Z1389⟩,⟨Z2225,(R Z6018 u111 111),Z2225,Z2225⟩,⟨(R u121 Z2931 121),Z6899,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u64 Z3266 64),Z7126,(R u4 (R u1 Z37 1) 4)⟩,⟨Z967,Z4510,(R Z7797 u104 104),Z967⟩,⟨Z1659,Z5540,Z1659,Z1659⟩,⟨Z2459,(R Z6328 u104 104),Z2459,Z2459⟩⟩,⟨⟨(R Z280 u78 78),Z3528,Z7328,(R Z280 u78 78)⟩,⟨Z1122,(R Z4841 u78 78),Z1122,Z1122⟩,⟨(R u117 Z1900 117),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2672,Z6570,Z2672,Z2672⟩⟩,⟨⟨(R u79 Z532 79),Z3727,(R Z7477 u104 104),(R u79 Z532 79)⟩,⟨(R u121 Z1280 121),(R Z5190 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2055,(R Z5829 u124 124),Z2055,Z2055⟩,⟨(R u117 Z2789 117),Z6777,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z4000 u32 32) u78 78) u96 96),Z7665,(R u79 Z737 79)⟩,⟨(R Z1441 u96 96),Z5371,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2268 u42 42),(R Z6090 u111 111),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z2947 57),Z6964,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3351,Z7168,(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z4612 u124 124),(R Z7838 u104 104),(R u68 Z1004 68)⟩,⟨(R u106 Z1746 106),(R Z5585 u124 124),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2476,Z6386,Z2476,Z2476⟩⟩,⟨⟨(R u4 Z345 4),Z3574,Z7362,(R u4 Z345 4)⟩,⟨Z1157,(R Z4868 u78 78),Z1157,Z1157⟩,⟨Z1940,Z5693,Z1940,Z1940⟩,⟨(R Z2716 u124 124),(R Z6642 u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z577 68),Z3775,Z7529,(R u68 Z577 68)⟩,⟨Z1326,(R (R Z5236 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u106 Z2164 106),Z5855,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2843 117),Z6814,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4206,(R Z7694 u111 111),(R (R Z783 u15 15) u32 32)⟩,⟨Z1478,(R (R Z5431 u32 32) u96 96),Z1478,Z1478⟩,⟨Z2330,Z6156,Z2330,Z2330⟩,⟨(R u57 Z3003 57),(R Z7006 u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3413,(R Z7242 u104 104),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z4728 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1797,(R (R Z5604 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2560,Z6456,Z2560,Z2560⟩⟩,⟨⟨(R u1 Z398 1),Z3613,Z7412,(R u1 Z398 1)⟩,⟨(R Z1203 u32 32),(R (R Z4891 u78 78) u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z1977,Z5728,Z1977,Z1977⟩,⟨(R u117 Z2740 117),(R Z6702 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z640 79),Z3830,Z7586,(R u79 Z640 79)⟩,⟨Z1363,Z5263,Z1363,Z1363⟩,⟨(R u106 Z2186 106),Z5966,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2907 u128 128),Z6844,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z879,Z4338,(R Z7730 u111 111),Z879⟩,⟨Z1509,Z5474,Z1509,Z1509⟩,⟨Z2368,(R Z6222 u111 111),Z2368,Z2368⟩,⟨(R u64 Z3071 64),Z7061,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3209,Z7103,(R u65 Z24 65)⟩,⟨Z935,(R (R (R Z4458 u32 32) u96 96) u124 124),(R Z7766 u111 111),Z935⟩,⟨(R (R Z1576 u15 15) u32 32),(R (R Z5513 u32 32) u96 96),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨Z2413,(R Z6284 u111 111),Z2413,Z2413⟩⟩,⟨⟨Z242,Z3472,(R Z7287 u111 111),Z242⟩,⟨Z1107,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1107,Z1107⟩,⟨(R u4 Z1837 4),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2648,Z6520,Z2648,Z2648⟩⟩,⟨⟨(R u106 Z470 106),Z3684,Z7456,(R u106 Z470 106)⟩,⟨(R u57 Z1242 57),(R (R Z5120 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2033,Z5805,Z2033,Z2033⟩,⟨(R u53 Z2761 53),Z6753,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z669,Z3883,Z7645,Z669⟩,⟨Z1393,(R (R Z5341 u32 32) u96 96),Z1393,Z1393⟩,⟨(R Z2237 u111 111),Z6038,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2935 121),(R Z6914 u111 111),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u64 Z3272 64),Z7133,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z973 4),Z4536,(R Z7806 u104 104),(R u4 Z973 4)⟩,⟨(R u65 Z1698 65),Z5555,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R Z6338 u111 111),Z2463,Z2463⟩⟩,⟨⟨(R Z303 u15 15),Z3536,Z7341,(R Z303 u15 15)⟩,⟨Z1126,(R (R Z4846 u78 78) u124 124),Z1126,Z1126⟩,⟨(R u117 Z1909 117),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2678,Z6588,Z2678,Z2678⟩⟩,⟨⟨Z546,Z3733,Z7484,Z546⟩,⟨Z1299,Z5206,Z1299,Z1299⟩,⟨(R u57 Z2100 57),Z5834,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2809 53),Z6783,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4028 u78 78),(R Z7674 u104 104),(R u79 Z745 79)⟩,⟨(R (R Z1445 u96 96) u124 124),Z5395,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2273,Z6110,Z2273,Z2273⟩,⟨(R u57 Z2953 57),(R Z6976 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3357,Z7198,(R u4 Z156 4)⟩,⟨(R u68 Z1012 68),Z4660,(R Z7849 u111 111),(R u68 Z1012 68)⟩,⟨(R u106 Z1755 106),(R (R Z5590 u32 32) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6402,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z3582,Z7373,(R u4 Z352 4)⟩,⟨Z1163,(R Z4876 u78 78),Z1163,Z1163⟩,⟨Z1949,Z5703,Z1949,Z1949⟩,⟨(R u53 Z2722 53),(R Z6658 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3786,(R Z7553 u104 104),(R u68 Z586 68)⟩,⟨Z1334,(R (R Z5241 u32 32) u96 96),Z1334,Z1334⟩,⟨(R u106 Z2173 106),(R Z5861 u124 124),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2847 117),(R Z6823 u104 104),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4238,(R Z7702 u111 111),(R (R Z810 u78 78) u96 96)⟩,⟨Z1485,(R (R Z5436 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2346,Z6174,Z2346,Z2346⟩,⟨(R u57 Z3013 57),(R Z7028 u111 111),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3420,Z7248,(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1805,(R (R Z5617 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2597,(R Z6472 u104 104),Z2597,Z2597⟩⟩,⟨⟨(R u65 Z422 65),Z3635,(R Z7428 u104 104),(R u65 Z422 65)⟩,⟨(R Z1208 u32 32),(R Z4900 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z1986,Z5733,Z1986,Z1986⟩,⟨(R u117 Z2744 117),(R Z6725 u104 104),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z653,Z3839,Z7601,Z653⟩,⟨Z1368,Z5277,Z1368,Z1368⟩,⟨Z2194,Z5981,Z2194,Z2194⟩,⟨(R (R Z2911 u104 104) u128 128),(R Z6853 u111 111),(R (R Z2911 u104 104) u128 128),(R (R Z2911 u104 104) u128 128)⟩⟩,⟨⟨Z888,(R (R Z4372 u32 32) u96 96),(R Z7738 u111 111),Z888⟩,⟨Z1519,Z5481,Z1519,Z1519⟩,⟨Z2376,Z6238,Z2376,Z2376⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7066,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40309 ok40309)
