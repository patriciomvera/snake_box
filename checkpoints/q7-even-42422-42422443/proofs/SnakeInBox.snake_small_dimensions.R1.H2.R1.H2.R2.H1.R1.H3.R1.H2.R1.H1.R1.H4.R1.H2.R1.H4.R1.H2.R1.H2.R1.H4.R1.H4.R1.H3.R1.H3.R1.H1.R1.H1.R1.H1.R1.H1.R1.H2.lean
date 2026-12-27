import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s19693 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359079) (lf 90117) (lf 90117)) (node (lf 11476983971) (lf 138550948364346) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 6789194534027151147028) (lf 14564270277) (lf 14564270277)) (lf 2056395)) (node (node (lf 11476787339) (lf 1134993975837704220) (lf 11476787339) (lf 11476787339)) (node (lf 90673421238057828838834188) (lf 963882476483821644) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353743) (lf 7674638252865355120666) (lf 132506252353743) (lf 132506252353743)) (lf 974947)) (node (node (lf 83417800140907063963435012) (lf 98966650126366) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337364) (lf 16845766704) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1117015867454570648) (lf 882806688343162936) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2089211)) (node (node (lf 33537051025421) (lf 125356003328046) (lf 33537051025421) (lf 33537051025421)) (node (lf 138551150198956) (lf 108861046964236) (lf 138551150198956) (lf 138551150198956)) (lf 1876069) (lf 3440941))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 139651667968076) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436448837) (lf 114359142055956) (lf 5436448837) (lf 5436448837)) (lf 16980484325)) (node (node (lf 81605370651179753903570950) (lf 102260219002908) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 26941189316623) (lf 1144027563506171982) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107619411) (lf 6494001599448057430048) (lf 6107619411) (lf 6107619411)) (lf 8389599349)) (node (node (lf 711652314142883974) (lf 9150503881753393463326) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 31339772698647) (lf 5682263784414951669772) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256205) (lf 108864805060676) (lf 6510256205) (lf 6510256205)) (lf 140204511707326)) (node (node (lf 34636831121435) (lf 123157382692916) (lf 34636831121435) (lf 34636831121435)) (node (lf 139650796044462) (lf 7010456380421731205134) (lf 139650796044462) (lf 139650796044462)) (lf 9076870068535266394310) (lf 3440955))) (node (node (node (lf 1171591) (lf 229381) (lf 1171591) (lf 1171591)) (node (lf 7046766631) (lf 16912449620) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 7231844335302459260950) (lf 1695823) (lf 1695823)) (lf 7449731119)) (node (node (lf 3288473613) (lf 112156226453532) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959233624260750) (lf 139646433181780) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587159) (lf 936836689732173856) (lf 48934106587159) (lf 48934106587159)) (lf 8121147479)) (node (node (lf 10805780631) (lf 9150620975343705309214) (lf 10805780631) (lf 10805780631)) (node (lf 1116994424494424216) (lf 8559982881516640485388) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 52232909938767) (lf 15570108510) (lf 52232909938767) (lf 52232909938767)) (lf 3211535)) (node (node (lf 88521357615255) (lf 1116991671688183860) (lf 88521357615255) (lf 88521357615255)) (node (lf 918844288368394372) (lf 103363622961166) (lf 918844288368394372) (lf 918844288368394372)) (lf 136905372803303) (lf 3457359))) (node (node (node (lf 1253521) (lf 737285) (lf 1253521) (lf 1253521)) (node (lf 1400875) (lf 126459138850916) (lf 1400875) (lf 1400875)) (node (lf 1071971074416623758) (lf 107762206408726) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 13577312605488510795824)) (node (node (lf 1543675923) (lf 1135024762163740700) (lf 1543675923) (lf 1543675923)) (node (lf 1080961229026295952) (lf 1144050653250650202) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108003719927611542) (lf 8560118009296671146032) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 13872496543863466164280)) (node (node (lf 85232590957989897477251082) (lf 1008900880974118956) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1548349) (lf 7231916387398939181068) (lf 1548349) (lf 1548349)) (lf 53332690018385) (lf 3195163)) (node (node (lf 10625473221738958618640) (lf 117653516222518) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1646665) (lf 6936669407425293664276) (lf 1646665) (lf 1646665)) (lf 909421) (lf 3440987)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 1008908577555513402) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638143177) (lf 7674674278363839266836) (lf 15638143177) (lf 15638143177)) (lf 7584194661)) (node (node (lf 7453250302387237781643) (lf 98959670804508) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511141) (lf 1135019264605634636) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353741) (lf 101165404979226) (lf 132506252353741) (lf 132506252353741)) (lf 2023669)) (node (node (lf 83572884127876) (lf 112160789856286) (lf 83572884127876) (lf 83572884127876)) (node (lf 103915996995749) (lf 15235334214) (lf 103915996995749) (lf 103915996995749)) (node (lf 6376087579) (lf 936849883871707192) (lf 6376087579) (lf 6376087579)) (lf 139105000128748)) (node (node (lf 33537319477269) (lf 927837186387722286) (lf 33537319477269) (lf 33537319477269)) (node (lf 34638576148511) (lf 5682263785514463297550) (lf 34638576148511) (lf 34638576148511)) (lf 130307766132933) (lf 3457327))) (node (node (node (lf 106501) (lf 3449251) (lf 106501) (lf 106501)) (node (lf 88858040197222780681601030) (lf 123159127523406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 127553281785876) (lf 114912724082829) (lf 114912724082829)) (lf 16980484269)) (node (node (lf 113811198828687) (lf 688156) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 1117005965339344974) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973385299) (lf 7674638256163890004000) (lf 5973385299) (lf 5973385299)) (lf 8389566565)) (node (node (lf 1253401) (lf 9371873817837565493278) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 6789068428839538032652) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510190621) (lf 8560262135479863541828) (lf 6510190621) (lf 6510190621)) (lf 3383707)) (node (node (lf 52229017165847) (lf 136351522422836) (lf 52229017165847) (lf 52229017165847)) (node (lf 1597507) (lf 6493974567954688507918) (lf 1597507) (lf 1597507)) (lf 1908841) (lf 3350935))) (node (node (node (lf 204817) (lf 10604306462) (lf 204817) (lf 204817)) (node (lf 7046897705) (lf 139652339056726) (lf 7046897705) (lf 7046897705)) (node (lf 52232104501263) (lf 87970996813846) (lf 52232104501263) (lf 52232104501263)) (lf 16175194287)) (node (node (lf 5436219409) (lf 1008919572671741980) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672337) (lf 1080989262411497556) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 10738188320) (lf 52232641372183) (lf 52232641372183)) (lf 8523800631)) (node (node (lf 12416393365) (lf 102266124582956) (lf 12416393365) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 6493974566855176880140) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 52232909873183) (lf 3178773)) (node (node (lf 105014166282391) (lf 688182) (lf 105014166282391) (lf 105014166282391)) (node (lf 1630279) (lf 108861181181966) (lf 1630279) (lf 1630279)) (lf 136904835915945) (lf 3260753))) (node (node (node (lf 1646745) (lf 16912539772) (lf 1646745) (lf 1646745)) (node (lf 3959775243) (lf 139653278580836) (lf 3959775243) (lf 3959775243)) (node (lf 62127843434573) (lf 127553416003606) (lf 62127843434573) (lf 62127843434573)) (lf 132507192074417)) (node (node (lf 10403094675) (lf 1080987063388209180) (lf 10403094675) (lf 10403094675)) (node (lf 3959857203) (lf 9298276031209849946212) (lf 3959857203) (lf 3959857203)) (node (lf 103971162662587912732344344) (lf 104465416306736) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 136905775325369)) (node (node (lf 86871821664394) (lf 9298167914032467279916) (lf 86871821664394) (lf 86871821664394)) (node (lf 33539064438813) (lf 96766418878476) (lf 33539064438813) (lf 33539064438813)) (lf 123709622460577) (lf 3211553)) (node (node (lf 10625756950164884619280) (lf 1144031961552699446) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 7047028807) (lf 84672327663636) (lf 7047028807) (lf 7047028807)) (lf 811051) (lf 3195229)))) (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 95119098552483) (lf 117661435084876) (lf 95119098552483) (lf 95119098552483)) (node (lf 6107553867) (lf 7010609506107596963860) (lf 6107553867) (lf 6107553867)) (lf 8389501029)) (node (node (lf 81000834017446539126980612) (lf 98962086723612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 8855473095452583051340) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 107762474844186) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2023651)) (node (node (lf 1237015) (lf 125354929586206) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1859678) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389402715) (lf 12348801080) (lf 8389402715) (lf 8389402715)) (lf 2089087)) (node (node (lf 4093911069) (lf 12080037940) (lf 4093911069) (lf 4093911069)) (node (lf 69823216705567) (lf 5903633721598635327502) (lf 69823216705567) (lf 69823216705567)) (lf 8707908163813707907236) (lf 3424565))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 783718705347707014) (lf 139651802185806) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130306155323533) (lf 693636812295585814) (lf 130306155323533) (lf 130306155323533)) (lf 8523751535)) (node (node (lf 7600842271574581174406) (lf 15301640220) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015105904783) (lf 9372062995410194464846) (lf 105015105904783) (lf 105015105904783)) (node (lf 5704933397) (lf 101165807632416) (lf 5704933397) (lf 5704933397)) (lf 16712114405)) (node (node (lf 5972893719) (lf 963857187716382750) (lf 5972893719) (lf 5972893719)) (node (lf 94300641405253634983526424) (lf 81373255860236) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8389304349) (lf 114362497499206) (lf 8389304349) (lf 8389304349)) (lf 3260681)) (node (node (lf 17044242358287) (lf 9298077846437966217268) (lf 17044242358287) (lf 17044242358287)) (node (lf 14161584323) (lf 7674566188674247294990) (lf 14161584323) (lf 14161584323)) (lf 62129454243913) (lf 3260741))) (node (node (node (lf 1187975) (lf 963865986829303854) (lf 1187975) (lf 1187975)) (node (lf 15637749927) (lf 16107044954) (lf 15637749927) (lf 15637749927)) (node (lf 131405666967751) (lf 7305739397988488773654) (lf 131405666967751) (lf 131405666967751)) (lf 17114718415)) (node (node (lf 14026940559) (lf 117653516222492) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849709) (lf 1117024657037197396) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748119) (lf 127554355527716) (lf 119311441748119) (lf 119311441748119)) (lf 16712130791)) (node (node (lf 14564139161) (lf 11543461932) (lf 14564139161) (lf 14564139161)) (node (lf 105016045559963) (lf 720652912501719052) (lf 105016045559963) (lf 105016045559963)) (lf 69825364353055) (lf 3326229)) (node (node (lf 105014032031887) (lf 15435874358) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023060679) (lf 127552879132686) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803273) (lf 3473751))) (node (node (node (lf 1006739467) (lf 927828389891653660) (lf 1006739467) (lf 1006739467)) (node (lf 11745452195) (lf 136355548954736) (lf 11745452195) (lf 11745452195)) (node (lf 62128917192781) (lf 7010483408616565243930) (lf 62128917192781) (lf 62128917192781)) (lf 132507057660081)) (node (node (lf 12013723795) (lf 1117018059967332380) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 792710506875322380) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930391) (lf 108863462883376) (lf 136904298930391) (lf 136904298930391)) (lf 1121531563521933528)) (node (node (lf 837756402512576650) (lf 95663551856686) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570810909) (lf 101164465455116) (lf 68723570810909) (lf 68723570810909)) (lf 123709555343520) (lf 3227941)) (node (node (lf 88521290481808) (lf 1144040757645852726) (lf 88521290481808) (lf 88521290481808)) (node (lf 5973352521) (lf 7674566191972782178324) (lf 5973352521) (lf 5973352521)) (lf 2056429) (lf 3244383)))) (node (node (node (node (lf 1335431) (lf 3391859) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 126457528238156) (lf 125906229502117) (lf 125906229502117)) (node (lf 13893198019) (lf 104463537258516) (lf 13893198019) (lf 13893198019)) (lf 16175177957)) (node (node (lf 918828891447050372) (lf 113254932594716) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8707655931444491223180) (lf 113255738146894) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8855446076609772716176) (lf 10335535130) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859763)) (node (node (lf 84023517546408279781031942) (lf 7600977379558972555294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 5903597691702104670220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107602973) (lf 107764890763326) (lf 6107602973) (lf 6107602973)) (lf 14093884496544365527102)) (node (node (lf 4093878285) (lf 113261777895476) (lf 4093878285) (lf 4093878285)) (node (lf 140200551866543) (lf 675618015739559950) (lf 140200551866543) (lf 140200551866543)) (lf 108203214782563847118798886) (lf 3227961))) (node (node (node (lf 122887) (lf 3408255) (lf 122887) (lf 122887)) (node (lf 1384489) (lf 15301640276) (lf 1384489) (lf 1384489)) (node (lf 8707800064226900869260) (lf 6125039690877872898070) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449927759)) (node (node (lf 2214731791) (lf 16912449564) (lf 2214731791) (lf 2214731791)) (node (lf 8781505959783715651750) (lf 123151745499220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704818709) (lf 855771896439357472) (lf 5704818709) (lf 5704818709)) (lf 16443547829)) (node (node (lf 3825475609) (lf 1134993975838195742) (lf 3825475609) (lf 3825475609)) (node (lf 136351858458792) (lf 5903651734897633214476) (lf 136351858458792) (lf 136351858458792)) (node (lf 12839492374438240419868) (lf 1044949469739335760) (lf 12839492374438240419868) (lf 12839492374438240419868)) (lf 3195149)) (node (node (lf 52231030431771) (lf 963869282344288308) (lf 52231030431771) (lf 52231030431771)) (node (lf 55531042086981) (lf 7674638246268285353998) (lf 55531042086981) (lf 55531042086981)) (lf 66528037642313) (lf 3227975))) (node (node (node (lf 1187973) (lf 688133) (lf 1187973) (lf 1187973)) (node (lf 12416589993) (lf 131956428636256) (lf 12416589993) (lf 12416589993)) (node (lf 131405532684431) (lf 8560117995003019984918) (lf 131405532684431) (lf 131405532684431)) (lf 62129722695761)) (node (node (lf 11879587985) (lf 126450682986524) (lf 11879587985) (lf 11879587985)) (node (lf 132503030833297) (lf 1144031961552732246) (lf 132503030833297) (lf 132503030833297)) (node (lf 972895731106496662) (lf 8560118003799113007142) (lf 972895731106496662) (lf 972895731106496662)) (lf 16577781975)) (node (node (lf 50031738724379) (lf 131952938975276) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227824150620029082) (lf 7674584201973245181964) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1843297) (lf 3277079)) (node (node (lf 855771900802187406) (lf 17046683702) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7896134315035445444742) (lf 675621314274443284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8855486620552901755048) (lf 3277145))) (node (node (node (lf 10403029131) (lf 1008893184392282140) (lf 10403029131) (lf 10403029131)) (node (lf 1417261) (lf 8412643151291691417676) (lf 1417261) (lf 1417261)) (node (lf 123709085573325) (lf 8560009910810986151962) (lf 123709085573325) (lf 123709085573325)) (lf 8892402629997261095088)) (node (node (lf 7748434236364146507923) (lf 1117024657037197340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 828759095103651888) (lf 31339638579237) (lf 31339638579237)) (node (lf 136904298930377) (lf 127555160834096) (lf 136904298930377) (lf 136904298930377)) (lf 1040507)) (node (node (lf 2214830107) (lf 11677630510) (lf 2214830107) (lf 2214830107)) (node (lf 139100906021037) (lf 104463000387596) (lf 139100906021037) (lf 139100906021037)) (lf 1876195) (lf 3260711)) (node (node (lf 123156108083344) (lf 123157785346106) (lf 123156108083344) (lf 123156108083344)) (node (lf 14027399367) (lf 7231862348601457147924) (lf 14027399367) (lf 14027399367)) (lf 1958091) (lf 3375461))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 139650460008506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 6936768486617095995412) (lf 15638012101) (lf 15638012101)) (lf 2056363)) (node (node (lf 13624270987) (lf 11543085084) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511147) (lf 1008918473160212556) (lf 103915728511147) (lf 103915728511147)) (node (lf 123709085573265) (lf 96767358402586) (lf 123709085573265) (lf 123709085573265)) (lf 974899)) (node (node (lf 83418980732527781374738436) (lf 10603642910) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 103916265447603) (lf 12348842040) (lf 103916265447603) (lf 103916265447603)) (node (lf 1117012018962432152) (lf 8560172056890246201400) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2056379)) (node (node (lf 1946378253) (lf 131953073193006) (lf 1946378253) (lf 1946378253)) (node (lf 138551150149804) (lf 114358605185036) (lf 138551150149804) (lf 138551150149804)) (lf 57731139018789) (lf 3457325))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 8412526040113757855876) (lf 13825114190) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535388872717) (lf 8560262109091584475156) (lf 44535388872717) (lf 44535388872717)) (lf 15906676941)) (node (node (lf 96217938927759) (lf 102260621656092) (lf 96217938927759) (lf 96217938927759)) (node (lf 34637770711055) (lf 9150548944137946316878) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134467) (lf 91270202834976) (lf 14430134467) (lf 14430134467)) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 9298077834343338311710) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 34638307680295) (lf 5903624713299868942348) (lf 34638307680295) (lf 34638307680295)) (node (lf 8389402709) (lf 936856480941473860) (lf 8389402709) (lf 8389402709)) (lf 1148555360443678910)) (node (node (lf 52229017165851) (lf 125356405981236) (lf 52229017165851) (lf 52229017165851)) (node (lf 139650796044446) (lf 7231817309306648477710) (lf 139650796044446) (lf 139650796044446)) (lf 9076870068535266394278) (lf 3473723))) (node (node (node (lf 1237127) (lf 1089564) (lf 1237127) (lf 1237127)) (node (lf 3825541157) (lf 17046683732) (lf 3825541157) (lf 3825541157)) (node (lf 52232238784583) (lf 7674566193072293806102) (lf 52232238784583) (lf 52232238784583)) (lf 16175194343)) (node (node (lf 5435957261) (lf 1008918473160097820) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1135030259721961556) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 114359947362336) (lf 52232775721031) (lf 52232775721031)) (lf 8121147447)) (node (node (lf 12416393367) (lf 95669054717996) (lf 12416393367) (lf 12416393367)) (node (lf 1531963) (lf 84671790792716) (lf 1531963) (lf 1531963)) (lf 69825364451415) (lf 3244303)) (node (node (lf 88521357615247) (lf 12482723894) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412634141899923931268) (lf 855762000834707470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789404873) (lf 3178833))) (node (node (node (lf 1384593) (lf 1089626) (lf 1384593) (lf 1384593)) (node (lf 3154485291) (lf 131956697071716) (lf 3154485291) (lf 3154485291)) (node (lf 1071970524325265550) (lf 114359276273686) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 13577312605488242360368)) (node (node (lf 1812111379) (lf 123151745499164) (lf 1812111379) (lf 1812111379)) (node (lf 1080961228892078224) (lf 9150621013826612281444) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1777753) (lf 101166881374256) (lf 1777753) (lf 1777753)) (lf 13872496543863466033208)) (node (node (lf 102815008776339) (lf 1135001672419541036) (lf 102815008776339) (lf 102815008776339)) (node (lf 33539064504365) (lf 7674638245168773726220) (lf 33539064504365) (lf 33539064504365)) (lf 6510288977) (lf 3244315)) (node (node (lf 87046200935750735069642768) (lf 123151745450038) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899528773) (lf 7010456383720266088468) (lf 4899528773) (lf 4899528773)) (lf 892971) (lf 3473755)))) (node (node (node (node (lf 548875) (lf 3285391) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 1144016568389943354) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 828743701605318676) (lf 1663051) (lf 1663051)) (lf 8389533805)) (node (node (lf 42334217805837) (lf 12080021532) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1144026463994593356) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 7010609509406131847194) (lf 123709085556881) (lf 123709085556881)) (lf 2007267)) (node (node (lf 810731505810817156) (lf 10603888670) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447589) (lf 15235416144) (lf 103916265447589) (lf 103916265447589)) (node (lf 104576584825607806998102042) (lf 114361557975096) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 1139548161054703804)) (node (node (lf 2214830101) (lf 9371873826633658515502) (lf 2214830101) (lf 2214830101)) (node (lf 69823216705591) (lf 5903624714399380570126) (lf 69823216705591) (lf 69823216705591)) (lf 128108474179749) (lf 3260721))) (node (node (node (lf 172037) (lf 3187075) (lf 172037) (lf 172037)) (node (lf 88859811084653856798556166) (lf 125358150811726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 5903651740395191353366) (lf 112713566560397) (lf 112713566560397)) (lf 15906480301)) (node (node (lf 6420178585566483398790) (lf 14362001436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015240155303) (lf 1135020364117262414) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972369477) (lf 96767761055776) (lf 48933972369477) (lf 48933972369477)) (lf 8389566517)) (node (node (lf 1677910037) (lf 963857187447930910) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 6936642381429482881036) (lf 1515577) (lf 1515577)) (node (lf 8389402653) (lf 13154107460) (lf 8389402653) (lf 8389402653)) (lf 3178761)) (node (node (lf 34636831121423) (lf 138550545711156) (lf 34636831121423) (lf 34636831121423)) (node (lf 4765294659) (lf 6936696425724523053070) (lf 4765294659) (lf 4765294659)) (lf 62129454243941) (lf 3547567))) (node (node (node (lf 598033) (lf 1080950781048127518) (lf 598033) (lf 598033)) (node (lf 11342766245) (lf 15033172058) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465414) (lf 7305658333195195957270) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 17114718439)) (node (node (lf 9731956877) (lf 1035941170838618140) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1117018059967332436) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511432038939215151174) (lf 127554087092256) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 7986798679)) (node (node (lf 14563877013) (lf 112161729380396) (lf 14563877013) (lf 14563877013)) (node (lf 94905178115550791936065562) (lf 6789122472035066576908) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 69825364451359) (lf 3195157)) (node (node (lf 105014166282383) (lf 14362001462) (lf 105014166282383) (lf 105014166282383)) (node (lf 56630687948871) (lf 114358739402766) (lf 56630687948871) (lf 56630687948871)) (lf 132506789388489) (lf 3342673))) (node (node (node (lf 1646761) (lf 1035953267681312868) (lf 1646761) (lf 1646761)) (node (lf 11745468587) (lf 131956831289446) (lf 11745468587) (lf 11745468587)) (node (lf 62127843434569) (lf 6493974574551758274586) (lf 62127843434569) (lf 62127843434569)) (lf 132507191877809)) (node (node (lf 12013707411) (lf 1135030259721961500) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 9298240003512342544486) (lf 3959873587) (lf 3959873587)) (node (lf 103972048137830297584074776) (lf 7674728336952530599984) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136905641238745)) (node (node (lf 102265185853586) (lf 98967723868206) (lf 102265185853586) (lf 102265185853586)) (node (lf 68723570860061) (lf 7674674273965792755724) (lf 68723570860061) (lf 68723570860061)) (lf 15101264080) (lf 3244321)) (node (node (lf 10625756950164750401552) (lf 126450683035702) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 6493974571253223391252) (lf 5436416069) (lf 5436416069)) (lf 109412288176133264657432618) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 13690945612) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893214411) (lf 846758100114833428) (lf 13893214411) (lf 13893214411)) (lf 7315693645)) (node (node (lf 774698310208405636) (lf 1135006070465789980) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 9150621000632472748108) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855378520966094717072) (lf 891797394923503642) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 2023635)) (node (node (lf 84022336846697872777953286) (lf 136350046027806) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 6936804533563976614036) (lf 15571116136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510305309) (lf 127555697705016) (lf 6510305309) (lf 6510305309)) (lf 14093884496544902529118)) (node (node (lf 33537050976269) (lf 98962086740020) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672815) (lf 6936651389728249266190) (lf 69823216672815) (lf 69823216672815)) (lf 9003056068993060733092) (lf 3424567))) (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (node (lf 1035920284480454790) (lf 14362001492) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886822541) (lf 8559982887014198624278) (lf 130305886822541) (lf 130305886822541)) (lf 7584211023)) (node (node (lf 7600842271574514024582) (lf 15435874332) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105872015) (lf 117653784674388) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385285) (lf 846764697184600096) (lf 5973385285) (lf 5973385285)) (lf 16712114357)) (node (node (lf 2214797333) (lf 9371909846634584522782) (lf 2214797333) (lf 2214797333)) (node (lf 136901614280873) (lf 5903633720499123699724) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389238813) (lf 13288325190) (lf 8389238813) (lf 8389238813)) (lf 3293449)) (node (node (lf 52228882915351) (lf 98962086985780) (lf 52228882915351) (lf 52228882915351)) (node (lf 13624729795) (lf 720654012013346830) (lf 13624729795) (lf 13624729795)) (lf 62129454243881) (lf 3293509))) (node (node (node (lf 1253511) (lf 12483354682) (lf 1253511) (lf 1253511)) (node (lf 11879653541) (lf 16643981402) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 7674674279463350894614) (lf 114912858267791) (lf 114912858267791)) (lf 17114718383)) (node (node (lf 10805715085) (lf 6040485916) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 1144050653250650196) (lf 132503030849705) (lf 132503030849705)) (node (lf 119311441649815) (lf 6789194543922755797030) (lf 119311441649815) (lf 119311441649815)) (lf 16712130775)) (node (node (lf 1269787) (lf 123156845821996) (lf 1269787) (lf 1269787)) (node (lf 103916399648923) (lf 8560009903114404757516) (lf 103916399648923) (lf 103916399648923)) (lf 105784551419033653416149022) (lf 3162391)) (node (node (lf 105014031999119) (lf 16107044918) (lf 105014031999119) (lf 105014031999119)) (node (lf 118211393151171) (lf 5682272796012252938260) (lf 118211393151171) (lf 118211393151171)) (lf 136905372803241) (lf 3178841))) (node (node (node (lf 1812045835) (lf 86867055984668) (lf 1812045835) (lf 1812045835)) (node (lf 12550791339) (lf 139654083887216) (lf 12550791339) (lf 12550791339)) (node (lf 101553901350691461298487368) (lf 7231844337501482516506) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 132506789224625)) (node (node (lf 14161207443) (lf 1080990361923141660) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 15234924564) (lf 12550824083) (lf 12550824083)) (node (lf 123709622509721) (lf 114361021104176) (lf 123709622509721) (lf 123709622509721)) (lf 1121531563521933496)) (node (node (lf 18143888236565) (lf 102266258800686) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570745373) (lf 846753702068322316) (lf 68723570745373) (lf 68723570745373)) (lf 123709555343520) (lf 3260709)) (node (node (lf 123156108132504) (lf 113262180548666) (lf 123156108132504) (lf 123156108132504)) (node (lf 7047094345) (lf 720657310548230164) (lf 7047094345) (lf 7047094345)) (lf 1941707) (lf 3277151)))) (node (node (node (node (lf 1204363) (lf 3424627) (lf 1204363) (lf 1204363)) (node (lf 6641602578041397330052) (lf 131955086458956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893197963) (lf 8560172037099036901396) (lf 13893197963) (lf 13893197963)) (lf 16980517101)) (node (node (lf 918828891648401540) (lf 6040240156) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8707709976289488486540) (lf 1035941170838667342) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1728595) (lf 127553684439066) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 118207768879251) (lf 918821191039942686) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002857884217955877012) (lf 6493893502061884063756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389353549) (lf 12751454270) (lf 8389353549) (lf 8389353549)) (lf 115457101795695841518534718)) (node (node (lf 1302559) (lf 12080283700) (lf 1302559) (lf 1302559)) (node (lf 140200551866527) (lf 82472901722126) (lf 140200551866527) (lf 140200551866527)) (lf 131407277777095) (lf 3277113))) (node (node (node (lf 188423) (lf 3441023) (lf 188423) (lf 188423)) (node (lf 2751782949) (lf 15435874388) (lf 2751782949) (lf 2751782949)) (node (lf 1062963875027697804) (lf 6493974572352735019030) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7449927727)) (node (node (lf 3288473615) (lf 17046683676) (lf 3288473615) (lf 3288473615)) (node (lf 8781442908838841073806) (lf 125351037190228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 102762974708232082422267924) (lf 104464342564896) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023543)) (node (node (lf 5972959257) (lf 1144001175227154462) (lf 5972959257) (lf 5972959257)) (node (lf 136351858458776) (lf 6493947545257412608012) (lf 136351858458776) (lf 136351858458776)) (node (lf 69825498701915) (lf 13959413840) (lf 69825498701915) (lf 69825498701915)) (lf 3244301)) (node (node (lf 34636696838159) (lf 1026919677798596660) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926090784102505085681668) (lf 96766553096206) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132506789404901) (lf 3260743))) (node (node (node (lf 1253509) (lf 1089620) (lf 1253509) (lf 1253509)) (node (lf 15637815465) (lf 136354475212896) (lf 15637815465) (lf 15637815465)) (node (lf 1071971074416656582) (lf 101165136543766) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 62129454063665)) (node (node (lf 14027071633) (lf 136347495596060) (lf 14027071633) (lf 14027071633)) (node (lf 797232803100295312) (lf 9372062999808240975958) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1108004270019068054) (lf 103365233573926) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 2039929)) (node (node (lf 50031738740763) (lf 136350985551916) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150619963546) (lf 91268860657676) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 6510338137) (lf 3293463)) (node (node (lf 855771900802154638) (lf 113255335444534) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8486430125394151096454) (lf 82473304375316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150634525732254580904) (lf 3293529))) (node (node (node (lf 11476770955) (lf 1026907583170199580) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 112156226519116) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178595533) (lf 87971265249306) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367919390896)) (node (node (lf 1220629) (lf 1135043453861691420) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 11811971120) (lf 33538930286613) (lf 33538930286613)) (node (lf 136904298930329) (lf 103366441533496) (lf 136904298930329) (lf 136904298930329)) (lf 1007707)) (node (node (lf 15944730714125) (lf 117659421818926) (lf 15944730714125) (lf 15944730714125)) (node (lf 139100905971885) (lf 7674728317161321299980) (lf 139100905971885) (lf 139100905971885)) (lf 1892579) (lf 3309863)) (node (node (lf 2617548835) (lf 126456320278586) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 7674584206371291693076) (lf 14564270279) (lf 14564270279)) (lf 1958059) (lf 3391845))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 9298077849736501100602) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 7674638249566820237332) (lf 14564335817) (lf 14564335817)) (lf 1663147)) (node (node (lf 11476885643) (lf 11677319196) (lf 11476885643) (lf 11476885643)) (node (lf 95119232770189) (lf 1035940071327088716) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178595473) (lf 828747000140202010) (lf 132505178595473) (lf 132505178595473)) (lf 811059)) (node (node (lf 83418980840614172431630340) (lf 102265185058846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973740197) (lf 16845865020) (lf 101716973740197) (lf 101716973740197)) (node (lf 9150593986187843141784) (lf 7969885253729721565240) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2072701)) (node (node (lf 4093878299) (lf 136351119769646) (lf 4093878299) (lf 4093878299)) (node (lf 1564735) (lf 9396011020) (lf 1564735) (lf 1564735)) (lf 107598678076773038304280644) (lf 3359023))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 117661569302606) (lf 1368103) (lf 1368103)) (node (lf 5436448781) (lf 118757188632596) (lf 5436448781) (lf 5436448781)) (lf 15906676909)) (node (node (lf 113810124972175) (lf 13690830876) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122169894) (lf 9371909873022863589454) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14430134419) (lf 6936768493214165762080) (lf 14430134419) (lf 14430134419)) (lf 8121131093)) (node (node (lf 963853893275631750) (lf 927828390294700062) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 6051198665889813790732) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510256157) (lf 8560226106682844512324) (lf 6510256157) (lf 6510256157)) (lf 3416479)) (node (node (lf 18144022421519) (lf 126455917625396) (lf 18144022421519) (lf 18144022421519)) (node (lf 1144019321196232862) (lf 693632414249074702) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 9076843046387410583718) (lf 3506491))) (node (node (node (lf 1368199) (lf 229383) (lf 1368199) (lf 1368199)) (node (lf 3825606697) (lf 14362034262) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 720658410059857942) (lf 44535523106831) (lf 44535523106831)) (lf 17114734831)) (node (node (lf 3288604689) (lf 113255335444508) (lf 3288604689) (lf 3288604689)) (node (lf 62125695688749) (lf 1144037459110920276) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 118757993938976) (lf 52232775720983) (lf 52232775720983)) (lf 8523800679)) (node (node (lf 14563877015) (lf 98967589650476) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665770) (lf 6051252709085342334988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 52232909938719) (lf 3260687)) (node (node (lf 105014166282395) (lf 13690830902) (lf 105014166282395) (lf 105014166282395)) (node (lf 1026930679425286276) (lf 104463134605326) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 132506789404841) (lf 3211601))) (node (node (node (lf 1646737) (lf 16643981317) (lf 1646737) (lf 1646737)) (node (lf 3959791659) (lf 136354743648356) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 1044917583902130198) (lf 1712209) (lf 1712209)) (lf 13577312604388730732592)) (node (node (lf 1812127763) (lf 136347495645212) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 9298194966416557129828) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 846773493277622320) (lf 66526426882133) (lf 66526426882133)) (lf 113643491687329514818043960)) (node (node (lf 102815008776331) (lf 1008900880974168108) (lf 102815008776331) (lf 102815008776331)) (node (lf 33539064504349) (lf 792710506539778060) (lf 33539064504349) (lf 33539064504349)) (lf 6510288929) (lf 3277083)) (node (node (lf 10625756950164884652056) (lf 117653784674358) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5436416071) (lf 7674539170375017906196) (lf 5436416071) (lf 5436416071)) (lf 909411) (lf 3490139)))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 88255274414891845003001860) (lf 113263388508236) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302231115) (lf 8560117993903508357140) (lf 5302231115) (lf 5302231115)) (lf 7584194637)) (node (node (lf 80999653353768227677749252) (lf 918833285130780700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915728511117) (lf 8412724216084984234060) (lf 103915728511117) (lf 103915728511117)) (node (lf 132506252353737) (lf 103364428267546) (lf 132506252353737) (lf 132506252353737)) (lf 2007251)) (node (node (lf 98966046916740) (lf 10603937822) (lf 98966046916740) (lf 98966046916740)) (node (lf 103916265447573) (lf 14496325720) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510305365) (lf 972878680890736696) (lf 6510305365) (lf 6510305365)) (lf 139105000128700)) (node (node (lf 33537319477261) (lf 963865983540953134) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638576082975) (lf 6493920524759159963662) (lf 34638576082975) (lf 34638576082975)) (lf 9003074085041039229124) (lf 3375413))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 127005338443943) (lf 131955220676686) (lf 127005338443943) (lf 127005338443943)) (node (lf 130306155323589) (lf 7231817313704694988822) (lf 130306155323589) (lf 130306155323589)) (lf 1957999)) (node (node (lf 7600770206283894702214) (lf 737308) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155279) (lf 1144027563506221134) (lf 105015240155279) (lf 105015240155279)) (node (lf 48933972369429) (lf 7674674284960909033504) (lf 48933972369429) (lf 48933972369429)) (lf 7852564533)) (node (node (lf 2214797335) (lf 86867459080222) (lf 2214797335) (lf 2214797335)) (node (lf 66524279136309) (lf 666609716973174796) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389304397) (lf 127556503011396) (lf 8389304397) (lf 8389304397)) (lf 3211529)) (node (node (lf 52229017165839) (lf 139650057355316) (lf 52229017165839) (lf 52229017165839)) (node (lf 13356277955) (lf 7010483402019495477262) (lf 13356277955) (lf 13356277955)) (lf 66527500755045) (lf 3195205))) (node (node (node (lf 598041) (lf 95666571755566) (lf 598041) (lf 598041)) (node (lf 11879653543) (lf 15301640282) (lf 11879653543) (lf 11879653543)) (node (lf 100949364644899552838074382) (lf 6789194535126662774806) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16040911055)) (node (node (lf 10805715087) (lf 1080977167783411740) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526761) (lf 1080990361923141716) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511432038389123694614) (lf 96768029491236) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 7986798647)) (node (node (lf 12416458905) (lf 11543412780) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124557991190806554) (lf 6936696424625011425292) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 69825364418639) (lf 3227925)) (node (node (lf 87421577519247) (lf 737334) (lf 87421577519247) (lf 87421577519247)) (node (lf 98530627489893313900199942) (lf 1044913185855619086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132506789388457) (lf 3424597))) (node (node (node (lf 7379454317793767374980) (lf 10603446300) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 136354877866086) (lf 11611234467) (lf 11611234467)) (node (lf 62128917192783) (lf 6789122479731647971354) (lf 62128917192783) (lf 62128917192783)) (lf 132507057856721)) (node (node (lf 14161191059) (lf 1035953265466703900) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 9298276032309361573990) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297449857048) (lf 8560172052492199690288) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 136905641107641)) (node (node (lf 102265185853578) (lf 11677384750) (lf 102265185853578) (lf 102265185853578)) (node (lf 33538661785629) (lf 828739303558807564) (lf 33538661785629) (lf 33538661785629)) (lf 15101264032) (lf 3277089)) (node (node (lf 123705863954585) (lf 136347495645238) (lf 123705863954585) (lf 123705863954585)) (node (lf 5973286981) (lf 6789122476433113088020) (lf 5973286981) (lf 5973286981)) (lf 1958125) (lf 3162463)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 123158993305676) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758980291) (lf 8560136008302017871892) (lf 13758980291) (lf 13758980291)) (lf 7315693613)) (node (node (lf 918813498284261508) (lf 1144013269854748700) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130304812884109) (lf 9150666036628746534988) (lf 130304812884109) (lf 130304812884109)) (node (lf 8855446076609906966672) (lf 114359544709146) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 2023603)) (node (node (lf 84023517438318590189256710) (lf 138549069316126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9002857885867424759972) (lf 5460875833932270125068) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6107603021) (lf 108864268189756) (lf 6107603021) (lf 6107603021)) (lf 14093884496544902529086)) (node (node (lf 1946329101) (lf 102266661453876) (lf 1946329101) (lf 1946329101)) (node (lf 69823216607263) (lf 7231799294908138962958) (lf 69823216607263) (lf 69823216607263)) (lf 57731273252903) (lf 3178809))) (node (node (node (lf 1351813) (lf 3359103) (lf 1351813) (lf 1351813)) (node (lf 1035923583082487942) (lf 737364) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062963875027697860) (lf 84672461881366) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 7584210991)) (node (node (lf 1187857) (lf 16107044892) (lf 1187857) (lf 1187857)) (node (lf 131404458745999) (lf 1117010363385823316) (lf 131404458745999) (lf 131404458745999)) (node (lf 5973385237) (lf 8560136014899087638560) (lf 5973385237) (lf 5973385237)) (lf 16980549861)) (node (node (lf 3825410069) (lf 1008893184392773662) (lf 3825410069) (lf 3825410069)) (node (lf 136901614280857) (lf 7305586270103599759372) (lf 136901614280857) (lf 136901614280857)) (node (lf 12839366270349736509468) (lf 127556637229126) (lf 12839366270349736509468) (lf 12839366270349736509468)) (lf 3326217)) (node (node (lf 34636696870927) (lf 1080962874132299828) (lf 34636696870927) (lf 34636696870927)) (node (lf 1613893) (lf 8560009904213916385294) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 3342661))) (node (node (node (lf 1384583) (lf 13690830853) (lf 1384583) (lf 1384583)) (node (lf 12416524453) (lf 16912449626) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967695) (lf 7969822184643240591382) (lf 131405666967695) (lf 131405666967695)) (lf 16040714415)) (node (node (lf 11879456909) (lf 123151745450012) (lf 11879456909) (lf 11879456909)) (node (lf 132503030849681) (lf 1117010363385856086) (lf 132503030849681) (lf 132503030849681)) (node (lf 135804250415255) (lf 8560081975002093977638) (lf 135804250415255) (lf 135804250415255)) (lf 17114783975)) (node (node (lf 32437673631771) (lf 125355869110316) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399583387) (lf 87970325725196) (lf 103916399583387) (lf 103916399583387)) (lf 105785658228184424664121374) (lf 3211543)) (node (node (lf 720663361889681550) (lf 16643981366) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 127007486173379) (lf 5903633724897170210836) (lf 127007486173379) (lf 127007486173379)) (lf 9150666052579048063176) (lf 3211609))) (node (node (node (lf 1812062219) (lf 963857187447488540) (lf 1812062219) (lf 1812062219)) (node (lf 12550758563) (lf 139654620758136) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 7674566195271317061658) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1085498367919587536)) (node (node (lf 12013756563) (lf 1117019159478976540) (lf 12013756563) (lf 12013756563)) (node (lf 837768498751226002) (lf 15235055652) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136903762043081) (lf 118759067680816) (lf 136903762043081) (lf 136903762043081)) (lf 1121531563521802424)) (node (node (lf 18143888236557) (lf 112161863598126) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399665325) (lf 8560136003903971360780) (lf 103916399665325) (lf 103916399665325)) (lf 827491) (lf 3309861)) (node (node (lf 123156108132496) (lf 12482936890) (lf 123156108132496) (lf 123156108132496)) (node (lf 7047159881) (lf 8560009907512451268628) (lf 7047159881) (lf 7047159881)) (lf 1941675) (lf 3318163)))) (node (node (node (node (lf 1335435) (lf 3473779) (lf 1335435) (lf 1335435)) (node (lf 8412490009117514285188) (lf 136353133035596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 927853687049044106) (lf 107762072190996) (lf 927853687049044106) (lf 927853687049044106)) (lf 16175177933)) (node (node (lf 1171471) (lf 138546787041308) (lf 1171471) (lf 1171471)) (node (lf 8707709974640019669132) (lf 1117005965339295822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 7674584212968361459744) (lf 5839167571) (lf 5839167571)) (lf 9224480056518695862450)) (node (node (lf 118208171548823) (lf 918821191442595870) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 7674485122781442850828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107537437) (lf 7674737355146901635140) (lf 6107537437) (lf 6107537437)) (lf 140204511772910)) (node (node (lf 18144022454295) (lf 117659824472116) (lf 18144022454295) (lf 18144022454295)) (node (lf 140200551768223) (lf 5903651735997144842254) (lf 140200551768223) (lf 140200551768223)) (lf 128108608413863) (lf 3359035))) (node (node (node (lf 319495) (lf 3473791) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 16107044948) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 6789122477532624715798) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523735119)) (node (node (lf 5435957263) (lf 927853678659469340) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715651726) (lf 126450683035732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1761367) (lf 107762877497376) (lf 1761367) (lf 1761367)) (lf 8523817079)) (node (node (lf 5973155865) (lf 8486529181489698734110) (lf 5973155865) (lf 5973155865)) (node (lf 1116994424494424216) (lf 6936669403027247153164) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 69825498701911) (lf 127557308317776) (lf 69825498701911) (lf 69825498701911)) (lf 3260685)) (node (node (lf 52228882882575) (lf 1035926877187555380) (lf 52228882882575) (lf 52228882882575)) (node (lf 97926681115943860034904068) (lf 101164599672846) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 136904835916005) (lf 3342663))) (node (node (node (lf 1384581) (lf 688135) (lf 1384581) (lf 1384581)) (node (lf 15637881001) (lf 138553498501216) (lf 15637881001) (lf 15637881001)) (node (lf 936862535504150670) (lf 103364159832086) (lf 936862535504150670) (lf 936862535504150670)) (lf 13577312605488510992464)) (node (node (lf 14027202705) (lf 138546787287068) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328744) (lf 1135030259721961562) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9076770979996205891734) (lf 114360350015526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 66527500640313)) (node (node (lf 85232590831888008332066826) (lf 139649520484396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9224218816401005428890) (lf 6789194529629104635916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 6510338129) (lf 3326231)) (node (node (lf 855771350710796430) (lf 113255738097718) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8486466154191170060422) (lf 5903651739295679725588) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052579047833768) (lf 3342681))) (node (node (node (lf 13624254603) (lf 1035914782559158300) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307651620) (lf 1008918473160163404) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573321) (lf 90170288537626) (lf 123709085573321) (lf 123709085573321)) (lf 1085498367650955440)) (node (node (lf 46732801155093) (lf 94568603549726) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 15235153968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1117015867454570696) (lf 855785090578890808) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1007675)) (node (node (lf 33537051025429) (lf 11677679662) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916332548268) (lf 8560172032700990390284) (lf 103916332548268) (lf 103916332548268)) (lf 1859779) (lf 3375405)) (node (node (lf 11208532131) (lf 131953878499386) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 90169885884436) (lf 15638012103) (lf 15638012103)) (lf 1859787) (lf 3424613))))) (node (node (node (node (node (lf 155659) (lf 3359083) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 9371873833230728282170) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 96766955749396) (lf 15638077641) (lf 15638077641)) (lf 9224444023323630321834)) (node (node (lf 13624369291) (lf 927837185984806940) (lf 13624369291) (lf 13624369291)) (node (lf 103915460059277) (lf 1080976068271882316) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085556937) (lf 8560117997202043240474) (lf 123709085556937) (lf 123709085556937)) (lf 111830139851395718072385586)) (node (node (lf 810731505810817156) (lf 837756397747126302) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716973740181) (lf 15235317828) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117015867454455960) (lf 891813887597920312) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 14020088513050675347516)) (node (node (lf 18143888187405) (lf 139649654702126) (lf 18143888187405) (lf 18143888187405)) (node (lf 34638576148527) (lf 127552744914956) (lf 34638576148527) (lf 34638576148527)) (lf 107598678076773038304280612) (lf 3408175))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 13825163342) (lf 56628540203047) (lf 56628540203047)) (node (lf 5167947789) (lf 9932881940) (lf 5167947789) (lf 5167947789)) (lf 16980484301)) (node (node (lf 113810124955787) (lf 13825064988) (lf 113810124955787) (lf 113810124955787)) (node (lf 105015240155307) (lf 1080977167783510094) (lf 105015240155307) (lf 105015240155307)) (node (lf 117661905731730) (lf 7305703374689027883040) (lf 117661905731730) (lf 117661905731730)) (lf 8121131061)) (node (node (lf 963857191877664902) (lf 927828390697353246) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855654) (lf 6493920523659648335884) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8389402701) (lf 114362363281476) (lf 8389402701) (lf 8389402701)) (lf 3514795)) (node (node (lf 34636831121431) (lf 131953475846196) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650795946142) (lf 84671925010446) (lf 139650795946142) (lf 139650795946142)) (lf 9076870067985174806694) (lf 3522875))) (node (node (node (lf 1630343) (lf 1105948) (lf 1630343) (lf 1630343)) (node (lf 7046832169) (lf 136353804124246) (lf 7046832169) (lf 7046832169)) (node (lf 52232238784527) (lf 8560009908611962896406) (lf 52232238784527) (lf 52232238784527)) (lf 16175194319)) (node (node (lf 5436088337) (lf 113255738097692) (lf 5436088337) (lf 5436088337)) (node (lf 62125695672361) (lf 1035953265466703956) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106488855) (lf 1044923081460269088) (lf 48934106488855) (lf 48934106488855)) (lf 8523800663)) (node (node (lf 10805780629) (lf 11543167020) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550665754) (lf 6125039685380314759180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825364451407) (lf 3326223)) (node (node (lf 88521357582479) (lf 13825065014) (lf 88521357582479) (lf 88521357582479)) (node (lf 1026932878649892996) (lf 107761669537806) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136904835915977) (lf 3244369))) (node (node (node (lf 1384601) (lf 16912449541) (lf 1384601) (lf 1384601)) (node (lf 3959808043) (lf 138553766936676) (lf 3959808043) (lf 3959808043)) (node (lf 53331750412365) (lf 10067099670) (lf 53331750412365) (lf 53331750412365)) (lf 132507192074449)) (node (node (lf 10134659219) (lf 138546787336220) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 9298240002412830916708) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 103365904662576) (lf 66526963769429) (lf 66526963769429)) (lf 136905775456473)) (node (node (lf 837756402512576650) (lf 1135001672419590188) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 8560081960708442816524) (lf 68723570860085) (lf 68723570860085)) (lf 6510223393) (lf 3178785)) (node (node (lf 10625756950164884652048) (lf 1117010363385823286) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973286983) (lf 693635712783958036) (lf 5973286983) (lf 5973286983)) (lf 909355) (lf 3539291)))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 88255274414894044227608580) (lf 13690896460) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 6107537483) (lf 101165002326036) (lf 6107537483) (lf 6107537483)) (lf 7584194605)) (node (node (lf 81000833945388945089052676) (lf 963869282075574300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304812916909) (lf 9298167931624653324364) (lf 130304812916909) (lf 130304812916909)) (node (lf 8855446076609906966728) (lf 855768597904474138) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2007219)) (node (node (lf 98966248267908) (lf 123155906297886) (lf 98966248267908) (lf 98966248267908)) (node (lf 134702591025301) (lf 15235481688) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510305357) (lf 118759604551736) (lf 6510305357) (lf 6510305357)) (lf 139105000063164)) (node (node (lf 2214830093) (lf 1080959575597465646) (lf 2214830093) (lf 2214830093)) (node (lf 69823216705583) (lf 5682272792713718054926) (lf 69823216705583) (lf 69823216705583)) (lf 9003074085041039229092) (lf 3391797))) (node (node (node (lf 565253) (lf 3375485) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 136353267253326) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912724033677) (lf 7305604289999667413014) (lf 114912724033677) (lf 114912724033677)) (lf 7584211047)) (node (node (lf 7600842263877932630150) (lf 15033171996) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403519221903) (lf 8412724217184495861838) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 8560118000500578123808) (lf 5704933445) (lf 5704933445)) (lf 16980582645)) (node (node (lf 3825410071) (lf 1134993975838146590) (lf 3825410071) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 8559955859918876213260) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5704884253) (lf 8560226107782356140102) (lf 5704884253) (lf 5704884253)) (lf 3227913)) (node (node (lf 52231030448159) (lf 918833286070501428) (lf 52231030448159) (lf 52231030448159)) (node (lf 13624713411) (lf 7231844330904412749838) (lf 13624713411) (lf 13624713411)) (lf 66528037642343) (lf 3227973))) (node (node (node (lf 79791760605869320014184452) (lf 95663149137925) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 15435874394) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 96767089967126) (lf 114912858300559) (lf 114912858300559)) (lf 16040911023)) (node (node (lf 11879456911) (lf 1135020364117164060) (lf 11879456911) (lf 11879456911)) (node (lf 97318524526737) (lf 1117019159478976596) (lf 97318524526737) (lf 97318524526737)) (node (lf 119311441748167) (lf 7674728330355460833316) (lf 119311441748167) (lf 119311441748167)) (lf 17114800375)) (node (node (lf 14563942553) (lf 117659287601196) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559987) (lf 7674566187574735667212) (lf 105016045559987) (lf 105016045559987)) (lf 52232641437727) (lf 3277077)) (node (node (lf 105014032031895) (lf 15033172022) (lf 105014032031895) (lf 105014032031895)) (node (lf 127007486189767) (lf 9530228750) (lf 127007486189767) (lf 127007486189767)) (lf 136904835899561) (lf 3424599))) (node (node (node (lf 1138699) (lf 918821190502694940) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 139653412798566) (lf 12550774955) (lf 12550774955)) (node (lf 62127843434513) (lf 6936696432321592819738) (lf 62127843434513) (lf 62127843434513)) (lf 132507057856689)) (node (node (lf 10403111059) (lf 1080989262411497500) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 9298276037806919712880) (lf 12148170915) (lf 12148170915)) (node (lf 123709622509769) (lf 107763951239216) (lf 123709622509769) (lf 123709622509769)) (lf 136904835801273)) (node (node (lf 102264984453258) (lf 95663149203502) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570810925) (lf 8560117989505461846028) (lf 68723570810925) (lf 68723570810925)) (lf 15101198496) (lf 3195173)) (node (node (lf 123705863954577) (lf 139646433181750) (lf 123705863954577) (lf 123705863954577)) (node (lf 7047028805) (lf 6936696429023057936404) (lf 7047028805) (lf 7047028805)) (lf 1941731) (lf 3211615)))) (node (node (node (node (lf 1204359) (lf 3359091) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 125358016593996) (lf 125906229469349) (lf 125906229469349)) (node (lf 13758980235) (lf 103364025614356) (lf 13758980235) (lf 13758980235)) (lf 7315497005)) (node (node (lf 7527046280383705464964) (lf 442396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709976289488486564) (lf 963883575726997582) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8855446076609906933904) (lf 1044919782925385754) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1859795)) (node (node (lf 84023517546404981246148614) (lf 139648580960286) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 5534662810227242549260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389353557) (lf 12617236540) (lf 8389353557) (lf 8389353557)) (lf 14093884496544902398014)) (node (node (lf 4093878293) (lf 112162266251316) (lf 4093878293) (lf 4093878293)) (node (lf 105015911243935) (lf 7305586271203111387150) (lf 105015911243935) (lf 105015911243935)) (lf 108203214782563847118798918) (lf 3211577))) (node (node (node (lf 1613957) (lf 3383707) (lf 1613957) (lf 1613957)) (node (lf 1035923583015338118) (lf 15033172052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936861435992506508) (lf 6051252714582900473878) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523735143)) (node (node (lf 1140973581) (lf 16643981340) (lf 1140973581) (lf 1140973581)) (node (lf 7010555477762724118670) (lf 1144031961552699476) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48933972254741) (lf 103364830920736) (lf 48933972254741) (lf 48933972254741)) (lf 16980549813)) (node (node (lf 5972893717) (lf 1080950779504443422) (lf 5972893717) (lf 5972893717)) (node (lf 101716906541208) (lf 82472767504396) (lf 101716906541208) (lf 101716906541208)) (node (lf 12839492374438240485404) (lf 118761215164496) (lf 12839492374438240485404) (lf 12839492374438240485404)) (lf 3178765)) (node (node (lf 52228882915343) (lf 1144013269855010868) (lf 52228882915343) (lf 52228882915343)) (node (lf 55530505183301) (lf 87970459942926) (lf 55530505183301) (lf 55530505183301)) (lf 62129454227529) (lf 3211591))) (node (node (node (lf 1646727) (lf 13825531982) (lf 1646727) (lf 1646727)) (node (lf 15637749925) (lf 17046683738) (lf 15637749925) (lf 15637749925)) (node (lf 113813078204559) (lf 828744801116946454) (lf 113813078204559) (lf 113813078204559)) (lf 1974385)) (node (node (lf 14026940557) (lf 125351037141020) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 1135024762163773526) (lf 132503030833321) (lf 132503030833321)) (node (lf 1108004270019068102) (lf 96768163708966) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 17114783959)) (node (node (lf 50029859676187) (lf 126455380754476) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150620029098) (lf 6493992581253686394892) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 105785658228184424395685918) (lf 3227927)) (node (node (lf 855771900802187414) (lf 16912449590) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 127008023109831) (lf 6789077440436839301140) (lf 127008023109831) (lf 127008023109831)) (lf 9150666052579048063144) (lf 3227993))) (node (node (node (lf 9597722763) (lf 86867458637852) (lf 9597722763) (lf 9597722763)) (node (lf 12550758539) (lf 927853679464792140) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298487312) (lf 720660609083113498) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1085498367919587504)) (node (node (lf 14161240211) (lf 1135033558256893980) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 15235072038) (lf 1482805) (lf 1482805)) (node (lf 136903762043033) (lf 11811930160) (lf 136903762043033) (lf 136903762043033)) (lf 1024123)) (node (node (lf 33537319477275) (lf 113261375242286) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021045) (lf 103363488743436) (lf 139100906021045) (lf 139100906021045)) (lf 843875) (lf 3227943)) (node (node (lf 1008894837821472912) (lf 12482986042) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13490512069) (lf 87970862596116) (lf 13490512069) (lf 13490512069)) (lf 1958115) (lf 3342687)))) (node (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 8412526037914533249156) (lf 138552156323916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 108861583835156) (lf 1679437) (lf 1679437)) (lf 16175177901)) (node (node (lf 81604190059559036492267526) (lf 12482723868) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 1135020364117213262) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 90170691190816) (lf 6107603027) (lf 6107603027)) (lf 2007157)) (node (node (lf 118208171532435) (lf 8486421095098641645598) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930775) (lf 78074720927756) (lf 34638441930775) (lf 34638441930775)) (node (lf 8389353501) (lf 8560181070686570725444) (lf 8389353501) (lf 8389353501)) (lf 140204511772862)) (node (node (lf 18144022454287) (lf 12080332852) (lf 18144022454287) (lf 18144022454287)) (node (lf 105015844126878) (lf 6493947546356924235790) (lf 105015844126878) (lf 105015844126878)) (lf 135805189808295) (lf 3391803))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 3825541159) (lf 16643981396) (lf 3825541159) (lf 3825541159)) (node (lf 1062963875027648652) (lf 6936696430122569564182) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 8523735087)) (node (node (lf 2214731789) (lf 112155823800348) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715618958) (lf 138546787336276) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 52232775721043) (lf 7674737335355692335136) (lf 52232775721043) (lf 52232775721043)) (lf 8121147495)) (node (node (lf 10268893333) (lf 9150611968144450551838) (lf 10268893333) (lf 10268893333)) (node (lf 136351858360472) (lf 693631314737446924) (lf 136351858360472) (lf 136351858360472)) (node (lf 69825498701903) (lf 14496284760) (lf 69825498701903) (lf 69825498701903)) (lf 3162383)) (node (node (lf 52231030431759) (lf 1080962874132348980) (lf 52231030431759) (lf 52231030431759)) (node (lf 125907840344261) (lf 846754801579950094) (lf 125907840344261) (lf 125907840344261)) (lf 128108608659625) (lf 3440975))) (node (node (node (lf 1646725) (lf 1106004) (lf 1646725) (lf 1646725)) (node (lf 8560118009301034123428) (lf 139653010145376) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416656526) (lf 104463671476246) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 13577312605488510992432)) (node (node (lf 7674638256168252850316) (lf 117653784674332) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1080961229026328720) (lf 1117019159478976602) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1108004270018969750) (lf 828759094768107568) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 13872496543863466164312)) (node (node (lf 85232590957989897477251090) (lf 94564040474668) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 9224227823600260169882) (lf 6936768482219049484300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6510338081) (lf 3162395)) (node (node (lf 1318945) (lf 1144027563506122806) (lf 1318945) (lf 1318945)) (node (lf 8486466157489772093574) (lf 6493947549655459119124) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 9150666052578913616040) (lf 3391835))) (node (node (node (lf 10403045515) (lf 1116979577059786780) (lf 10403045515) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 1135019264605585484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132505178595529) (lf 6789194537325686030362) (lf 132505178595529) (lf 132505178595529)) (lf 1085497268139327664)) (node (node (lf 46732801187861) (lf 95668115193886) (lf 46732801187861) (lf 46732801187861)) (node (lf 93091568025198314593337380) (lf 11812167728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1008925627905540248) (lf 104465953177656) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2072827)) (node (node (lf 1946378261) (lf 123156980039726) (lf 1946378261) (lf 1946378261)) (node (lf 138551150198964) (lf 107761535320076) (lf 138551150198964) (lf 138551150198964)) (lf 1859747) (lf 3391789)) (node (node (lf 12013838499) (lf 136351925076026) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 91269397528596) (lf 14027399365) (lf 14027399365)) (lf 1859755) (lf 3457381))))))
set_option maxRecDepth 524288 in
private def p19693 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3540494d81808e36026c1c6551b05363e37f8d8e9afb18f46c84d7b8e0635f26b5c24b1af500ce0198d6a9ad309446b441078066041a705c0791ac108c60228230846701141194237808a08da1eec04707b90f6e02383da87b3011c1ec43df808e0f7a38fc7010e3d1c8638087208e3b1c0438e47238e021c8a11ac0450469087601a821c86bf1c0c1af470d8dfe1c3204cc031013102560188094840715fc101410d80660432084c033021102be02080ae8167010405945a78af6169a6aac0331aa9048e0218122824b010c09241278086049a058c041016102ae02080aa815b010405640978062025a04dc0310135042e019810a8243010c09045a58066043a2c7c5790b1d164e2bc85928b4715ec2d245a18af6168a1e1c57b0b41086e01a821a844700d4111421f806a087a110c035044100de01b83c2878300dc1e043c5806e0f121e3c037078d0d5e381835686b31c0c1ac435b8e060d6a1aec70306b916462bc85908e1f1bfc387470b8dfe1c2a384c6ff0e1138060208e00803300d400c4d43806e350a040c0ab0102020c3034e0997a2067c64d4e0796662f540bd8c2a8bff17fc13b82750d3a129625184a5004d02262ff80889b9704dc0178dca811317f40448d929c0b008c00d841c9c0303442278e009c070ecc1ed4e01810602b26ffc6b10af2163c37982551be937f602384d89bf701b46b2804108c137e660781731911371e00f841b1b8d37de0a781f89b9b13e46e64df58de21bcc0a883369be713ec2b84c738c8e104c22f4c418316063c596401980aa006410f4baf975e31040d88c729be3005400b816888ff191c2e8847f0ce91b362bb863b0d9a089c2cc4def8d1a134437a4ded8aea1fe43c6858705fe16a419586f28e0f1aa430886f78dee1c1a6ebc57b1bad1e0e40a87829bd7191c24084609a8b099c6a24dd78b821b446eb42838506181a6f4cbf716aa05ec63d4de78c8e120433d4de58b82378e32186768f8320543e04de18a861c4a6efcb3d169a05ec6374b3d82e6061c59e4dcb896e372a6eec6fd04ce0e1c1a24ddb8f121e8a6ecc647090219d26ebc6430b45375636984f10de11ffe40a87fe9ba71c0438182ad07491cbe410872f009d1cb6027872d041120ce3fe88291065374626981da9b9f1f4c3a9c82b0ea5373627d806c903320c440c86869b87078c6e187569b97372c08187d58faa1d2e416874a9b970fb427641eb8ed607aa6e4c5111b912a0e55c852d1505372628d851714f92a3e070811494ff372453f8a8f0a2a2b0a53fc50d0a1e29fa6e4cadd1512148455f4739828a04820b0c1610e71371e1ee84628f2720a43c9481b9052206c343478f90621e3a6decdbd14a937163b3873f90561cfa3ebc1e30fae370e410876a9b8320143d147d18d96132c3e885969b7f20b439c4dbd9482145450f4dbb829e03640364db981b601b2396c76f0e591cc602787310fb136de3a1877190421dc26dac0d100d905b60a8806c82d705b400d816a9b670f5c27984d9028215c23d5c2d10c920af23d3c3490a161e9c3d587e689fb1bf41c584fc8f9f20a43e74db18f561e9a402c8151009361637e838b1b091c5637c87150d060d126d7c725105d36b603582e29b571c0c385868f06ad36a61e585969b4f104c21a4da58ece1d7e415875e9b471db46d0c731009d1e66410879887331c0c1cc8720901318c438945eb901217aa6cfc6450e39367636b871c9b3709cc3034d998152117a38cc70304e60e6432983570d2a1c8a38bc6f90e311406322872089fb1b2438b44df8c621b2438942df89fa01a428042dd85be018c16e44d989be1a4c26c48078c7e1be436483930e291f9620d8419004d1b1637c86c50c6e1c52394c729100e17aa393c7270fc91f7e41887de9b2f105c20a8026892b12543ef4d95804605a2401c8031075364e2be857f004d3646363854d0e25363e313870e8f0b183c6c3865f0f0a20dc4064d8d8c62362e37c87149b1315e435a86210b1d306665d8c19030e2de26c1c0a904e60e5c15e48359b0620d2401c8291005361e13182c505491f4640288150fa135366a6871a9b0b0bac1a2434d84ce0bac1a647138df21c4a6c1c837105d1e2640a87888e63202c3984d81875a0f6a18ec035049607f410f431386261a3c18e409380620a340494d7f8e960586416876882bf0584003815e81d703b4075869c9afb0bb41ab46b380661acc0874d698b3a0ff46b44d7b83fa08726bcc0470766104c1ec4d7787ee0fe421a4d758e0609bc3034d738c9a35c620986068003002c00084b9077535a60228d689adf0114127806c820f03a40834d6d873e194c1d14d6b81d205240834d69846600941ee4d67829a07c26b2c04707fa01b26b1cccb0cb6330a6b0c2931ab9357e1a881669abb00c4049476f905a1dba155c2ab008a093411a4d5b890e01b26acc6ff0c421ad43854d57880e01b26aac0e70219354e03084fe8f3b19542314725906e1e7224ac7251071123e2478065092935461e980268503185c1404d4f8df20e3c31f82670e3235366a383489a970bb418d458d8af216326a4c75710421d0a13ec205058609f26a3c8390f3f20c43cf428181160a026a2c2e906890cee39f882b0f850ce619d80670671350e1d683f70d620f120fac837106907ce0f9806103e9175e030806705c517562ea806b0bad) (ReplayFast.packedGroup 6 0x369e23c8da69c5b20f441d87ff0fee161c37082051c59258e4b1883c901f0bb46a58315029204223fdc7fb101d25a62da858712ce1b822c2c5b50b09259e3fd882492cb1ffc73949638ffa197a355c6ab06ce1bda4b0c7031cc11ce60e4873892bf25844b2895f0a22258a4b2c50d0a46259a4b0c96112ca145c4b446eb891e126406884628dcf1bac373869c9d43060c0d88eb88237008400d811b1d413a261ee83d91af23a2277ac1251de703cc078869c9db701dc0658d5d012a3acc05584130caa3b6a3a3c7bd0e8d3bc632782b8887f038408242f1887e17cc21b427585e209d41ae47b587c60eac08187b507753bbe0a381088f671dd43d94d71878a0f043118d70885b162421680368cdb17d4302843a8ccf008400e816e88c3101c24c866d0cce181a22ec45d08c13bb62ee80670a093bae06e84989dd301842824ee781ae125a73fc0671cfd3b96089800d04513b8e0a681f89dc301940fc4edf8ca60e743904edd8bda17e421d4edb8c56399a3dac7b50ea13b6632d8d409daf03bc39c4ed581a637da769c06b05c110c63148e6a885310a421886069da3090c016803b025e368207ac0f500f20d4c0b74817900a205a767c0f50d393b3607081029d97040c74588149d93092c1184ec789a60492762c0e902113b0e377833c9d8313c40924e819d02040a75fc58b07893af63a287f29d7701e404a4eb980e2028404787419b7e1d02142c6250c0e0a142c74eb782023a2c08a476381ca057408a87570ec53ad60ae875f0e6d3ace03b80cb01591c560fa87250e291a0634086851d63362c6a383449aa3129475084d7023e3542757c25504393ab66d0804f0eb21ef408b800f07993aae1d080a907453aa639a8822906720cc2c24ea7817602e46544bf980ea02825d4c0c7017a2ea223bc02b005e00b45fc447388e6012c23b4ea5896a040a6e9c0cf055a374c0404ea38f521d72750c4a509b520c61fb88309d3f1fdc41d4e9d83f6082274dc36911153a6674c836306ca220a74cc94906da227a74bc37111053a4e1378e931cf53a560a585a486b709bc1ad4e938d1e0d72748c2f306b93a3e069809a9d1b05040934e8b8e961d52744c64d0c0d3a1e31f871a9d0b1adc1bb82ed0e163a0e2fa835c9d031cf43a74e7f80c20b8273ec6af0de139ee31483790e1539e607781229cef17ec1af4e758c521c2a739c2050b0d0f0e32686d907ae0f0a738c2070d5a161a737c57510351a0e341871a9cdb0d9c40e4e6b8d6e1c2a734c6af0de9399e13586069ccb081c17f4e6384320c6a730c2ed0bfe35ea72fc3530d39387635c8e1c9cbb104c36ac64d0da9396e31186b90b193966367871e9caf04fc090480390061b32547c641151d368e6d181e09cab0bac1a34e53828a049a728c5a90b1d393e0a7850700ca07da726c0610931392e0aa83469c930bb418b4e4786a205aa722c1410241390e32a860686af09bc1ab4e4185da1a7271fc07b1ab938f60a6806c8dab0f5c22d464b8daa192c38e42f5803a0bd271dc5a907920f0a41ac8350ded38e632783c29c6f0eb41ec4e35896e309a719c3bb0f6a013a718c6210d6a1c22717c8270dbe20064008822877f188c1df858c858309cc1604e2d86560c52715c07f015538a60778e2782860482241c4830ae1389635185ad0dc1388e12c83369057081c4154e2180fe02ca70fc4790add387610c8314906f20dc6a04e1b8c4e1c2270cc07f0159385e23c841308b538563298e138d9e1c72708c6531b21383e32987209c1b03440584e038c4e1c2a6f7c6511b2137b65db81a71735088e12982229b8f1abc3794da984b617626cfc0ef0241361e12d85dc9abf1b3c6a2c6510e391efe3df87cf09952cf606780b0951f098c2f5445d8bf2117241bcd110dba34fa418c3ad07b920b627286de90571ab46f647a78dfa1e9a040c041010120a600a8dc68fa315dc3e84785858a1e12413c6cb1b5120863498dee903f062459e481d8dfa351240ac03b151d204e31a8d86869b0e1c1a6410f8062043a405c0791abd0d2637e83488b0b15d42c24101805604022cbc5770b2d082e016820a841b00b41064209805a08221ddc02f077502460148090811b00a4046408f8052023a08bc03b022d045601d8114823300ec08c41138076044a082c02b0209027e01c809e814300e4050422b807a08aa114c03d04510ef601783bc841f00b410741038056040a1e6c03f079916662bb85988eff20c43bf47fb90621fea39ac8370e69200641b88008f63202c3d8477990161de23b9c80b0ee51cf6405873c8f17202c3c5474590161d123e4c80b0f911eee40587ba8f5f20843d7477790421dda3abc8210ead1d36410874c8f7320843dc45eb902a17aa3fec81510251fde41488268f2320a43c847cd90521f323fac8290ff91ea63d487f68fd71ea43f547b58f521ed23eec7a90fb91f2e3d487ca8f7b1ea43de477b8fea1dea3bac7f50ee91fa641687e88f5b20b43d64761905a1d823f6c82b0fd91a1e40f8686902f20743434735902e1a1a027c735009d1cce399804e8e571cac0274d4d871e18fc37c815904ce35321a2c6fd06890d1e37e834686971bf41a5471b8df21c6a285c6fb0a15161e2ba858698e7011c701473980861ce223dc47b18e51eae13587aa8a031c042804d9d8e02367a1ccc653073136463808d9c8127)) (q (ReplayFast.packedGroup 6 0x11d27b9c0db03f1239e25c8f72875f0ebc1e0478b8f161db2469c51111c6234c29188e69ff7036c6fb4ff9885e3f127fbc0d1015d355e12d8d56810b021c04286068b37166c22883da9fbb19cc6c34ec981ae3f72720c2fd1eed07f60fe8ec89b73191c209861d0c0d2b660a08db88f631ec41dd4aa58e063902391c6530e4524ee3578e1a92671a3434986f492532a9449989290a8224ea552cff7154a152456c4ff78a9e15145564ff5828e07c27ebcf6b01ca3f5a774c73f0ea602840038112857f019477442b7857e17ec15b4ac39af61adc2fa870a8c472b0c21a4437886e10ec31187d89fe7033470c4add86ca0d1a475c0d311bb01e46ae451191d61434289851111b92ae64718ab90a622b727d3c6cb09ca38ba561c62b1aba0bc23e8c3cb0b5a1f42475cac311d6145c46a4ac38a3e14645614f9f87d60eac2218fa69d9b04ac7664f9b9f36110c7cf4ff188ba20c47e28d790c9a117a7f7c3c11f8a0ebc22d4ecf81ee3b3a7f6c425032a01c47f64f2980ce3ca27f6c0b7011d3fae311858e9f7b0eac7de4fe98aba14242a94fe780ce018c0f8416182c2023a7f2c3fb00d93e2603a8f889d4310947504fe38dd21bb40754fe187f2114c1ec4fdf883e11d27eec42f01293f6e0cd81f09fb336843b681e29faf35240894fd5829e00c27e9c1c31db53f4600d8d5c8f631ec42744ec382a23b0a78ecf1d03c53f3e0a8833e9f9b100c1e24fcb87fa0f727e4c0d3012935fe0808d7f03c13f1e0698d5c8753008c1d48123097a0f327e2c3ad07ee0f027e1c42f09213f0620084fe9d7b02f4223855d0a12028475e85549f7f01cc0474f9f8f8e1f143dc8dbf1f3e3ef61f283cc926b142449a4dc3825a06746e181149f7709740364fb9829e07de06681f69f6f093c19b4fb58be6118a7d9c0b70846111c75c4e79838239e27d8c071016e02827d7c3fb07b13eb60708f729f5703bc0924fa980ee032c04a4fa789920f327d2c509036e060c43b4fa38ca21c827d0c4050ad214127cfc00b011d3de60748f788027004c00b806c8023004400a806c9f3b03ac0844f9b87ca110c23a4f99884e023a7cbc0611f2b01942834f9380c2018c18183368d67042c35980ea9c671b4c36883dc860b00fc1d58e32843f0c1410f430782160c1c187869c9f230eb441883d91f1f19342d04f8d88f20b7a7c5c30d006501ee03d807d0c0d3afe2018ebe9e2f0a8c04f424b84963c5a7c4c44501413dae0d88bf89e5f07447154dc9851e0b726dec0cb1ab900c601880d300d9113e22784550c0d1eb61f183ab079a0eec3d687b695071174209845b1dba19547b5443186f610c253fcdbd14fe2a0c291852714f536f66e48a7e8a671944797872088b336f422c85330a6214b4460453388b2234c2998a7a88b3147c28b851b117d0abe22b84590c0d0aa615482af0c0d3e1e071817f09721ed27c2c4c702293e0e07182fd02013e060328063078a009410f4f7f825a03940ce8dc302253df6071817f026e12d43eac1030faa13a27bdc243063e0cba7bcc14b0211354e0328d529eef08ec0fd820c9d9704ac07081b302fe3b2a7bace8b020500163dd8da1000a0f3278dc0c51e353dce0c581e31afe040a6abc0dd1aad3dc601783ed1b413dbe1878f3a903f207c590817716553db635b86b5043d2b3e14b829d01aa0252563c5af158d2a5609580e102252a4e2bc857b14ca298c530c5af14c12a462028506841315ec1048acf07722a542d58a92841316d42d68a9107722b32006c00d04113dae03b80aa9ed3006c0844f67817e3d96039808c9ec7052c2834f6182120c5a770c0691dc13d7e20083c49ebb04fc07381088e470e74391472d83f61cb27adc1491d893d667a081089eaf01dc0574f558eb204527a9c06300c20d027a8c141039207c27a7c1470b492b3e2bc857b15a22b2e56585ab159d3d3609884c51e9704546e784e89e9303a40864a6d8b5629b2476c5af0b6a23b20b0c16103c53d1e19688969e8b0ffc47a4f43865a273a7a0c01b01293cfe0a883409e7b144c51a48f38d161c22477c8f30b5a23ba47cc0a508bd23d62bc857d078923c647888f90b5623d279dc1490b493ce61ff80d7085e126279bc8390f3e0d1a78dc72f1e353cd63458f338c521c22798c2d107413cbe0e884629e5b097419b4f2b80d2019c2ec4f2980c607e2793c0dd092d3c9631886bd1b151cc639884e89e4717b42fa82bc9e4318942c64ec7828a3b1a78fc3fb0a051f661d683c48f631ec43ec4f1d8ed21d2c0804f1b8ed607a278cc24f0465167e073813f024916762ce859f0de13c5e0fe821a9e2b03546ae4f138c560a72788c14b020d161635185849e1f035406e84388ce30334715466b8ce219ac3034f0181b237da6ebcdd71bca3c2c1268f009e1b1abc73d4f0b8c86170433a47658e8a1d92784c61b0cff0ddc735467d8cfe17b433e4f078c3a122433a48278aee209a717c6330aee16bc7174e358286049a6f0c6c71bc107ae39781ea9ae716d436f4d3f8af635ca695cd2b1c6a34fa782cdb1107e362a4b3c9670b0d3c0e4b386de8b2f1b7c40085968f1f1e3c4124f0181ba0b6a77fcd8b0bce0d12256c7910fee206c18084ad0dc53bf60f684f30ae13bee3228d909df31ca43be4ef78672338a241c1ef090539ce17387348c1b18c430684710cb939862d482c30cbd) (q (ReplayFast.packedGroup 6 0x1e842f284ac9e070da47c841e784ca3c120f2c1e50092079a730c5771e0509c61388e609e0716bc79b434d8b5e0d346e086cc8b0b050c09244af895e16d478185848b33089c2cc506b8d7a20226f0c4951bc1258635b837712c141563188de0a0a302140b7468586d2099430786849f930e147924f378d4a127482a4eb19a8e3c923e6c57b0baa2c4a302c0791f9112ee272849d0d4a1f343fb8605097520b61c7863f04ce3ac2302d051105912ae0aa83911e6e362a17cc5b50c121af4352883d107612ac3ff87f70b0e0be437044ab8b6a15d435e86f90d4a20f441d87ff0fee12ac40d42bd815219546a58605057919062088640a0d302a40ed4e3b8d82139424e87cf0fee132c71d882ca0cf022c5b450658f66409c33d43098c361c2209fc3090d39048e09f8122a0c716ec1e150618d6e1c2282fc0d31dc51a1e37c86869dff18fc6c54c259e76309236fc5b50b0a12cc36f47a18f423bfa343c5e50d0e206c6d88eff90763bfa81dc6c5207620e22f2c5e90bc941760ed81d700fe02ba6cdc6491b353f5e3248fd6a0b70ff426c44a389b6136425183daa0b33d5c0ea50578dae1c7a769c0651da51e9e0ac87a6a0a7414c1af4f9587fe0f1a728c2050d6a394259cc19316710d5e6fb814f1f2905861bc835681fb03f40b0504184b210248204e738d8639ca82ac6c11d5220b2733c6291e6a399a78ec401078d19e636b87228c3305cc78e458f8aee18e420885ea84fb186433c827d0b1d1d363a687c6a06b10ec81a843ca0a709bc1c146858d0a0d2a730c22f1cc13b0627d8ec0a0a316a41da858ca09f0fcc23a502988f240a2320c6410bd512ae36f84ab0b091de602280470b4d08a611487790eb112b636182e7095918be35c8aa48b3318bc2d786bf0b3116463128590a09b37140f1416180e602fc0ba81609e3b038c0998f1ca097028c06f482d8d4a20b280ec6a5203940ee352903aa09301e40b75047878a0bc2822c1c503e120b6360882ca0873b3c0b7504180ce177a3fdc7fb0cb940fe12782b6a07b3d247ae81d6a07715dc35f8f60a073194457544ad8d4a12b281bc40107812bae2098aea82e3007c0b85035890e0f12819c4791cc7104c21d4171804605c26b3c6b91cc51a1634285ea987f3d4c6b3427f8116185c13f4bab975630fc0de8cb2972706b45c94bbf835206945df4ca1864232825c5d03303262f545f981bd171540ce5a88b19037a2cca818c26f05da0dd41ae4aef8822142a400c22710012bae23c845e95cf2bbc57385ad15d52bb62da8aeca05f10ac219860692d318244b4502d831206345974acf80f6025214ecacf00f20a72815c4b9181940a62098d4aa04f035404d50258bda17e421a50238c4e369a810c6d10b41365600f8d948f970e5c6bd404f809e1f2c23a501f80ca01a40f8501d8d821394371501b80d6140a686c0d711b9341606c81f098ab343462a84c91a092a2e297851915154066021804103b5405e06e82e295c32b84558854115b5200635f862f0b5e166440086e0860f10941834fa7803e129a7b0c6fb093e2062757c6a51f4d366635e86c71569352e32a8d9892cb09cc1cb835e8e5301e404c42978b6a1a8c30487291e4a0b0c41e8965052d203e176880f01d2352c7578316901f0bb4407821d00ce09547b0501587fa177a807c61f0cf5398632782b91cc216826bdc2731af5356e052845c8247039c09149638916356a3bec26f052d09d677c82748e5318c43048f250b6a258a140c6130aea081c131836d0e521df41404fd784d6187c3034ef9803a00840b44e6d858a098c77c827e9b5718a41378daa9b5f0e4c7d68e9f1e4920d641a8d8a8d571aac6d78e6c9c970ba41b28e4a958f16d45634fad865a1b0c37040038076000a473c13311cd1ec61f687b09f3704b47d6430781863e6a182c3e3060905260a483069c5f1b2c71742858af20a122ffc7030bfd3c163648f049ef706c47eb4dc381ca370a776c12d1ef53af603a8ebc9d4302f4750411b80b6046a72bc0e71cad1a062048eec8bcb179434047858c6a1e127c8c2eb201d13b61fa84ec95b3010c56c4f83826a3e0a7c4c0bd1f113e161fb8f909d7304c47c24e9b816e3ae274bc3631d350dbe1b78e969c4b1afc71250138802140a800c145200110b6203842c8b370ff42cd4fdd880e3f72561c37715853e860a78fa0843f095410f4ec384ba3b0a74ec23b1d39161630485849ecf05d47b348278c72209a39cc0f10e713a4e1bc8e929d4f02f47534ba981922ea240ac12b10290d3637e834c821f051c0874ead81963ab26dec0771b7940460a38ec48fb30fdc3ec4f5781963d5a71bc40111e936061fb8e369ad70fdc6c04035806a35aa782c38b1e0a3612807c26507160d123eac1370fa940363678d9c9cd70dec735500b89421e9a804c26b0571178e2f085e31d610966204850682db09640b64037806e007c04b500189aa0492187c1490b4a0c3c7ce4feb87823fac1e247b381ae026a1dec3ef0b0602546ae841f04f20ef43d99000a00f10142814ead80ee3acc32a80aa9c57073408b85a38caa38aa08bc1cd1c31001636c85a280073ab400280030eb2045a802c03b02621cba801c06b00ca0b6c32482e2a00309042c181fb04153ffe32386791d4b17cc22f46dd81c604dc0bf8ea489db04f436e84ec9ffb035446e433b8676) (ReplayFast.packedGroup 6 0x366a3c7c1b71d79046e029811a8eb71b1c417462f8af218ba372c6151ce119161bc8daa843f07fc10f45e99aca01b4020845c8b331a8c71642ff8f221fdc17f8e510dc912be6208bf3032a2d42256c3631b821662254c6891b390d2e244843b05e23b7420a8fcd1e0d0cf6244867a864f1f843f3881b1b6217a41a542eb8d860bac37e84ad0eb60c9c254833d065a12bc322852f0a5a224a322c88d0a6226c2257ce31095d0cf6272849d0d4a1b6c19e44af895212743ad86a50d861b6c17586fd067212bc40b89a30aea3cdc2d6878e864f1d6c25686a50d861b6c17586fd064e41bc16f84e70a1a14945868645093a1cd4411901d065a2242322c32720de139c36d84ad05be2c34292875b0d4a1b0c17586fd111e0cb43718d0f104a20642588c24864f1d6c25686a50d861b6c17586fd095212742728327065a0cf680e882510322c0c586815120360cf2193c75b064e14c44454327895212bc3ad86c305d61bf427289ab1c62268c2ba83271e6e19144d3462d8a6222aa254c75b095a2694196875b095a1a9436186db05d61bf419c88ab21022c0c316878d09521cd24d2c88f0a3226e240bc32d203a2c0c754475b895a082c17586fd102e29543ad852f0c961b7c5088a190d6e39841848a1a8eb7205c3ad820b102e295425682eb0dfa22e435b83090c96269252aca8b1175287e28c852f142526964d288aa902f0ca440b49a59166398445a43298a620ca2470c5251171205e3c287a08c8b16a432247db95ae146447047d38a1a149445647a194aa146445c47938e3a35b438f478f8c962692322c6451e0d1e1635b8e1a8dbf1b7c3adc5310a5a229236fca1f0a5e22e2248c06109211b16054879c895b12bc77d84ad095e2944456853114aa38444be83870d4a192c52788010f0a0cb43e98431133d12b62578efb095e127c35286c305d61bf4708864b0a3222d444284ad116518b635286c3065a1b7c3c786e28bcb18cc236865c895f082c52b820b0a3222ea193c6a5095e0c9a27ec0750eb504867798120895b16bc40b436385d63772193c5751d5218da115c0e11d6d082e31685e509fa0c9c115838b0e221b6c1a1820b0c3609f46c7870b0d6e0ce4256832d06c633fc79887d2841713f4105838b1e4a294428c88b48c5b13f41c586c30416362c31e8a270a32229a2f2c3270bca186c115870e8bcb13f4837850d0716082c7928a5089fb0c9c1c586c30416362c31685e50d8a13f479287930f42216c51d8a3d12f228d430d848104fa150c6ec82d505a628cc2e18db31bf51e8610584fd0fb628da3c9c38b0d86082c6c5863d14451e2e513853b1451082e10588390f3e1e4c352878a8f27082c19382eb0d8620e43cf822b0f421f4c78188ad1ec235643c947d3910614644a847a1841620e43cf878b91523c0c4a6420b864e08ac314820b0d3e1c2a105c3270c5239ac105883b0f161e4436182eb0dfa39bc36f90830f2715d4458478b864e08ac6ac420b864e18a413c88a9041639ac4cd44ab80460422105c83b0fee1e4c1c586c305d60cb41054327864e12ac1b588a90653145c45643279172290428c8a5484173eb419483270482082a3adc1b10ec51986236866089831e2c0f0446f82623d2a180c46f0895082e41d87f70dc620e43cf879106ca392c41682ff0d0e0c0410584c10eb620523bdc15915b9184e2ba86130ef51e0e2fc843c8ef71bf431f82670bd51bde3538fac8c6f1a8c6b945e788da11c453c45e38dfe399a256c9970a2a267a105c1fb041508ae11584ad06c22904255c6c30d421bda115c4ab06c209947828631045612b451e422b845612ae25687d3095516ee168827c895712b425586a7133508ae25586a30d3e1b0c256822a84fb186c6f3422b86c23e446d8883f09fa1e8c3c182651e0a18f431b862d05d60e2c2f1822b0a7a28e451d8a2320c628ca115ca39146e28ec51185bb090209f2105c77b0eea08ac712820a89570d8436187a1095612b483085e71b0a1f6c83d50618716362c41c879f1caa22a40ac8a348f4312b43d0899b06f625341b084ad04ca3c143188a3c8f43186c83087a08fb714ec51a47d386f625323d0c4ad133512ae1b086c307160bac34387a10fee1e4c3c8882d095a0cb47d6830105fe1b8c19483270482038409583f5098207ec27487d50fb61f4c3bd87530456045431b84aaa0f736c441f84fc895b12b41b086a520f61b0c175838b0d0e127c52a44ada10a1a941b0838b0d860bac34384ad093e267c528837b0c62079c4a85085a10a421e35b8308a10b1a941b0838b0d860bac34384ad093e267a841c6a50d860bac37e879110361b7c24f88aca10322ac36f899c9cdf267c4d1849f1cdd41fe2a68a44a0f3099483c507d8c7a151c38d507b8d861bda417c63d0a9a1c6a392c4810add1b7e35282eb0dbd1bde175838b0bc61bdc392882e82ef305c5fb8177031a2fa475d8b30857709ac15d50798c623c1283bc56d200e15ba40bc577102e1b3283ac4890add41ce1b68263058a09fa838c26f05b541be4578519149520d630d870e905f178c41a4725905e179c3928d848f0b16bc11387849ccf195473346df865a03fc1b283008d731a9436f46778c3e19da25dc6b909750d8e1b184ac9c77190c71d506d8bda3b7421e83ff092d137628384dc8bcb0e4c77f44ad865a0e2c17586bd0dfa)))) (q (q (ReplayFast.packedGroup 6 0xdce2b08fb4837f0dcc65d8cc9037e2eda1b9c3731a3606ac5e74373835e06b45e2436f86de0dcc1b889448fff1ffc41e4eb98c4e34fa26ec6af00a6011c02180570d121a3426e47b58972038409587b49bc711e470b845d1d5a3b7218cc6b706311f5e3eb8f068b8b17146f14ad780b22b5a6e1c4c91b8538f60ce811486df0dbc4454d678e8a1eec050800b0799204e0708eb88eff06b40f1429188a602b203dc7b3012a0a4403d427f84c60b14409877f04fd24ce03280630bb91a4e02c86930de224cc12e8e3c858302a432a839705811b1602c86550db20f5c2d386c51ace08bc3f284a5023e138246cc0bf11b1347e1f583f31a3d3e460a58f909fcb305c0c38b769f97007c011816e9c53073c7144fbf826204527ddc05900da05b412d86f29aaf016406e8d5702da1bca7dac137098a06f47838dcf10290ece1d98fca9d8f134c763802307b939960a284d31d8e0f64229812701de0762400c6a710012cee0c381731675340e384862906f90d8e133836299d71ab473247a7871e099c3d34c4582f6320a431c42519d520b6174882c90b7186c421c6af0e15185630a883c892f18c432f405f8972340a02ed02b1a05016e30d89a480b3016c02c805d00be216c4318519108510f624b843c976706dc0d88c4497232ecc0d98b90892f104c24b4b2b96562fbc0ba8be0811b01c405b808d13713eb60688fac85e7058c17989649f5b0fe4229849292e7261c1c8c39112e53e766a2864b07bd3e4674a86b71f392ae637f870306fd14ae232856a8a2314ac2888ab89e8b17f42f7843c9b4301240258da08ce7101c3394da19b420452782c3ab079908a611481129b431d643dd83cc96230f946d04b099a922a52583c0cf1e0923660ba8fbe8fb7234446c83cb118918b631687da9513039423744d7960e3d1471b86910bee17f434b85790fb2135c22d8b0916162c3c588844315113da62298d6a9e8b3d14583422b825608aa7b0c5f70bfa117a3b1c50909921d8a339c5790af619cc6d44f4b81a6053c0f84afd96262bf45854e7980a607e2544c4c3144924e62b48ffa8e83050473c408d8e820232496c76502b9146e28d892c8a5b14542968938940b2a24502815b12452136192884c9e7b3da46ae4f378abe063c09681e29e63051c7b941f7838e07da783c4e909ce13aa782c2ad1e5d3c0e06381e29de70a4c6de4ee5871625ca260ca4d040e2542165c0c509820b2a75ec5fd0bde3c3c21c801101253ade1a8837e91e717bc4794ea580d201ac19b4e9f829a0cdc0318ee295ef2bdc5894e918af615fc78c4e71867e01ac2834af795ee16545844af5861a3cea2c1cb13160e160c57a4e6f82c605946c949d994060e1c4ec4e6b85320e023cdc06500c61762198c3310f363a7257ec65b15f9399e55b8aa10a822b0210ec5790afe0a24129821c9cc33e5c728c405092d392e2788e7c9c87103c1404ac5a0de2b126dacdb518f6060c5aa4db582f2063c5a14b319b6a2fdc0c78b309b6b062c7214abf881e104450648d3880a36d2295c52b0a22234c2928abe9c8706545aa4e2d8f0e22a43e9cf3d146d1e1e3e9906e8eff1dfc3c34e2592fa0b144a84359a0a60d6270ec5ed1d4934de2b385651a6d174e2018fee8ba317442e9806c90bf1a24346885e9c230c242494e098bda3ed26fdc47908b9379e5e584491a6134ce69d8d33088a2f3a6eec6510826118a6edce09199537061fd840508b50f661fd8ec709a6008c1ec485f8086011c270485b90b6217c0364db3812a026c30f807a9b5710942238e9a978704c43b1477b808e3f9231dc2e90ef50d8e31d836295df067c5e1461389422bba206c40d0c2620f26b3c41b014e118a3ffc7ff0dc90d8e1c38363044e376c1524a6b84ae08724fec07b012527ee0868f491d210c6e1ba903105da359c7ad8e1c861f1adc18a830f06351f4631c87d093a327ec17589d08b5b16d42d68a6a93a7274c17589fc847700f411d4d9b8b5a209a586c64b1619165e36083cb0c72165a30ac5750c29277e17589de9b1733bc2c18ccc89e71a3434484f3023a136a6c2c1c31fe535fe17589c494130e3c50445978b5a165a6b9c807139928261c989c293c7282410589e29a1f40a44bc452b8a56234a547c20b13b5139e273906e8c2b18545474c418d7a41ac74f8636984b05645294b5182d63aec137829a8d07099c32045eb8d1a1a2427043458df218f420685eb0f4620f434183448f371dcc3cd49418b562502586c5d51a81275636489d48e2f18c438b4ad181ba124a566c0e3026635fa565c52d142d19be3378606959314645264ac787361c7a4c5c6330c6a262a520ca530b6a2932451cac915a216b456647a1958e2b2a35bc6b706530ca452088a90a3e28d2194c3290f41226e45182eb11352ba62d785ab15d10be617c906a9607194422d4add87f60f7206cc0d905c52b5e2038fba95172f3c0d28c668a7b14f4363880894f3053c03683fb1433101422e472d89b2071c22e423b84761cb23bbc7570eee3b924dcc071013d26c61468ffc934b1abc38449a38dda134434e489399ea301c25b8cee820f051c08348918e9e0412447c82f1485223652188bb105f146452b409981321ca413b835c904b09cc7214817813236f43d9807d08bd168610582eb14850cf630e833c8497362412585a08f9b15e43e647918e06) (ReplayFast.packedGroup 6 0x6946164919986206b45c7490f9232243a588c65108be1db622e841907b91cbe06381e30ed61db43978b111a3d2df601d8c388cc7031433142a985520b725bdcb7b0cc51eb609987ac84770f9411d4b7b81922e722bfc1a91e0908865be865b16f507fe0ff82210afe1a7261cc03f007a312a61bccab177606946274c2b995606746274bc59bda2f1465d81a518bd2f5e09a8133025630f259fc041167d2c6605a8b19008201b2022c04500d92ee65dc8d3d07d234c25dcc3f307ca34d23b1c1b30ec52ea605b80c317712d8e5d480bf018e2d8a5d4cb49018632a258ec7e50f392c6658e8b1917512466238846d12312c6606180bd16312ea65a780b717612c7605f80c701722c7229ac5090a692e2639a8b8890672f2c0d28c628f5b04e40968bd68ccb13243d646639d4e2ea45dc45e18cca178433147078ace33ca21ec43d093118062f8860108751aa638386a910652f66815894a97a73254661819d18c52e265c48bdd034a2f4a5cfc46914512e7605d8bb09733011c1fb806c972f03940d98f4c807300e45cb47238e4602ba0a1c1431f552e4663481a517a12e360d681a517b125fe4a982c512fd2d2e0db807502b925c606b84988f2f28244c3472b807600ac395875309fe12f440a4795829e3f023b7c14f0e8f03340fc4367902a05f43aa822b0ec20d9c0af424987160e3c4b8424188423e1a11ec4451f121d1c763411382260904123823d19b109060898cd304823382089c23f0492091466a400d84860c7c77687950f2e1d4c3b7800d0225207e150818d103d2cae74c888a830305f40c08b228543377c59540078542001a39acb330e6a2d1e0ce81a317312d161bb8d6c96672ccc39a8b9096672e7461581bd18ed0cc65a38b2316662d2c5a2812b064208fc17e8330966b2f5461b8c3d1c8230e258bcb35088a2c5a58dcb1b171a05ec5cf4c0187ca110c7834b5d96ba30040bd8c7e999f12e42138195117d31162248cce96ff3114212842116fd3116693842717052f26699844708862f22101c203094923e635786cf11f21c22465c243048a3332443cc4516d11b3646586cd110d102e30d870a8713102c225438785da227c1c486951f32225c1c3872311093e6644b838b11750e2678d886d0712225a78dc2ed113d3b960bf8bf69bcb1b446f24d5b86f2363a403c56d0ad6053406d8ad68c4b15e431286068dbf1b7c454413f8d6e04fa401c803100d01660208058999f02dc783421f88021ba4376821f1dca1a72275c12f01c20bec082400188420fac06184750f8e1f143d78dbf00023e62273c0e507e22a2427384ea9767035c1ff8fc29057053c27f4735833e2eca13fc7351055089e113827e86c70b141b145e99ab617a259fc0cf00d90bd676782f4965b333c596817f167d333e0c1819517cd0ee610383b9199d32ce022825100d918fe09c8f1a850318fc14041ff83fe088217ac2f502dd23a6357870c919b17cc2f68041008e118a233c47108ce2332464c8e9118611a44644c13872622125b9cb731826061c659505b9906325432d8c9a8de31b4c3784fb3997a2d547d98bb68de3416c378424b8da216f412550618022004c0b7505380d6019c27f482d8562380430347f786ca20b21a4c267071e0d22370c6af1c050cde0308336862b06245aa42058d461fd43fb85870dc2081419583149c9b01a4726504d84ae097418c4ee587620f126e7c42f078113ae09884eb1b9e3efa4bac6bd0a761c4a37bc97d1dca25d44bc849f0b6a15d437d878512d61bdc4b64ee58a2a25e2504ca091dca25b281fc0e503620572815ca1b058a25d23bbc5790d621a72114c7e30fce00266d88684800f08f43bb8743013e001c004822882db05b481f501d816e41344dc4e87871e3a1a785c6b10de5379635785c11bca3c2c3bc8dc70de210140a88d569a93408c3ec8de291f317b438e4485890a23e2430cd491f612156203849890832154430851f1081219e06b849290cb01e40b3425584aa0cda42ac86710aa219280dc6291349215649d8855108214744304ffb83da07bc03648d3846a08dc035802507b51efe36583cb0c72150420884a10f7e112a02cc05911a539be02c8e6e8ba301642e8477b80b21dea53cc05914f117a602c85e892c301644b0496380b2258a56cc05915b105b602c816c9aa301646a844a580b212922ffc0590bfd022602c80889b9b01646e647e580b21f926cbc0591b2d364e02c8d929adf01646b74d6580b23592013c059004d01b602c806c90c73fec21388629ff72d8c2108b60883b021c20e46f78dee39cc4114df383da37ca7f9cf6d0e1537b66f681bb0356312279bc12f0225268e36989a28c3b18d430e4b11807e2c421b9c3f106e53c1605f8f36847700b411d45978d46165a4f1d06f13c51a0e37d8682904b1c0c4124391872a0e42080c12b02010a4606882909d8f0f8c7824e6d87f63b1a4c5c631131526e605b89b89c931adc7244aa58d6e2a9218ac6b706290c5e35b83168ce3070c33845998d6e1662342c6fd0d09203e35b880e8c3b183c736434b8c3a0d2a7dac5f920d936be3538dae9ae323d46b843018c660c02320c6fb0c8139ce3538e7292d31a8c4b44305805e0c12104c20909ad36ee02c840904b636ea78dc2451e353d560e08e56820303840804b11818e2c42783c1bd025603842648d671ea9)) (q (ReplayFast.packedGroup 6 0x6260c48b8b175506265b9818d03122e3458a4b73977e2e4c5b94c4d99863ecc6644c4b9da639fc568856f09fd1dde76787771f4e410a623c1990dbd310e1cd836e987b04cc0968bda87d30fbc1f48d20979b068c0cf8bcc98772df41f14c3389f638543678c33019e2482234c92308d130e661a81a9193130ce70985f70d9e1c0477a81d4924313ec27c89209863384c2f68c2f934a1162616cc6319ba0c8468547838b2224fc3df872f1f361e0a5c8cb91199530ae35581870f7d30564658d1298132d542128cc290df005c37786ed10dd1cbe49f8b91186e196c3974c058322305a0cbc197196d2c0e3bb8f5e834b2f1c0d28c60942b22bc50a852f146d21964328b030d623b3a581c07910f605c47af486f9d9e21bc57e48339e6a3b3a397c83319850ef66658c9f197a0ef465143e38e5e3f6458183e2980732c4624832119452fee1d884a697eb065c470817f18dd2fc64918beb96ee21b25f2cb7710fd2ebe32d8d2696ef2ebc5bb817917d12f7617886271c6210ec20a83c497af248c5aec88110ee145c4394201840208c25a4c62b050e181a59dc12b026a316a2cac59519f105ce49f905b169205cc5ee4b1b894e1dda38cc5b716762c6c5ae8719088a329a5e9c62b134a1442590c18b02f2063c5904baf83162dde7728c7a82fb05ec0be8b7696f7344c67c8d3d1a6a34b4634812f01920c123c1cc69189e196c631459599ae165467846638bda1e0a2c8c66316f5001e6798cdd1a16318c5e580bb025e001a145c28b0b212e7e5cf8a14972b23e453f4b8780aa3eea490cfbb00aa0b8248fc2ad1679236649f817920b521be06a8fba8a4f2204437852710f121f649f905b033a2f4c5eb865b18d121d649085af123d21c63558b7f11b11aae5b48b870cb62e0a2a7cde90e461aac2a78be881f31a5407c47bf8f7e301a282ce4d0a091efe614865b184111a6438846910ee21d43df887c922b242c48a851712192e3e5d78b8f033e06745ca4be18972108445f4b47980e12e4677492f851a409a48dc93f20b6067c5e5452da0b6067c5dd451b8a5a24bc28d891a92472ccc5a38ba7034a30d2296c52d123a14b428b892297bf362c67c4bd5880a126221ecda502b90c0e34e86f3060637d20d8c657091e394c0d88bd517a610f20d8cbf118ea06c40bf843c97b3243c2338b311d662aba5a3c19f168d2ed632b897f1c4a143c5ec4b63819e3eea5aec7ad176a1c645ae8ca11c0d06c66218bb1036231d2317c65707060e043178aa505da15ec5b14bdd980e196c6144bd79856320a5eac18b02f22f925dac719163630ec7bd8c6a96c72bf482685d89693416c49f817318412cee6408c0502e632a249fcd63195523860c5819102f22f823f2c1690fca24fa291c52311c12c9e5a48b3b164e06346014b49994a2d240c98bea96bf0bc43368413080235c41d6845a932326544cd899105d626a25a0cc93035230ba43fc87d10ea21cc4388eaf10fd2cfe0978b629677061c0c48b5e965f38dc5d148ed831e062c59348b9965e23b238ccb3f167605d4593454f830e2d021b7c3830e32221443683831172229c455888306de153c1628ce488d321c4234886e8d4322e445b88a711561a844594ba38bde17f421a4b9d916622b445387bf11552dd61a8838090c7389443188c0850b3c8421582848d331a6434b8b9c96d7311c66381b318f127464e88a3a8c4b2d6431246a18d4238ba5b1c321000d00e601d803896071cbc5818fd896b310041d74b3980d62ce25a9c05700a6140a177c2ef06312d3603280610a05088601780290441177620485dd1673019c28149d79da639fc281481f9812061c5b5443d90e621e42918880887327244e6851713ad0a867288438851f10f41784283851e0a0a0c0c81f0542060459c8bdc967f2cec5ef4b2fa05a2dd40c38c148d5705cc0ba8b2e8c17182c3554b23916e3d1c44546ab9172227c44586ab11092abe599818b171128061b2837114012a365fd8c9d030e2d622cbca610b2d179e2f38aaf0bce11a4546487b8c4602522cbc87d10f621d4438859710fd2986530819103163052530ccb5032e2fd20cccb3f14c2065c0cc8b22967f06447f24a61969a06545f748f18736076a476ccb517ea064c5a948c98cae23b23d6c7ad14c111b638081451de9119e32b88c908ce11b445e48ed91da23c2533c3fb07bd259e599893d16a62ed46638fa518f1004606f801092af3eac0ed46378c121a8c4b3863692931bdc4c0460b8c16182453344ad895a0b144ad44ad858a251c4ab84ad12912c0e1f783e91a392bb60a28faa95d333045d88449197d2b965748aed15c90a2614482dc8b6f2d8c61645b18b6216dc1f1cd2f07c63492532ccad0486327201cc03f007129865eb8bd5025e2fb2391c72314c22992041c0cf167e0b3405580b1003e020c1ee8b0296c32e8c0968139189a196c62c422184422d825b1c0c516c530b65b180c901822d3a588c02b005a00a45924ae38ace157c69c48ff91fe0b1447e4a0d941a06740d18c64941b30cc0d48c96887b101421e494188ba0fec588493f80fe117a238c46d08e2283249ec941127e16bc49e45b787ca347a2d8c5b70b7216c457149418b6a25025d1c12d0272314a5cec0f91b2529b62028ee68e4716d4536439d819601dc3918eb2815f032c03b8eb3015e0e748044b8f9746) (q (ReplayFast.packedGroup 6 0x3e8410bd01305e103c600f83c48167192c2b7846508f22e72014cc49199206f45db40118022394c32b864b002200a40788fa3010619446a286950d22087c0018fdd0d1202cc3808b3913ae405c1cc82a7042e05ac4b38b211e661b7a10fcb07055a374c1cf8dc91d05020e4a082ad05ba3b4c73f80828433101456840f18e02195c32580030bba00a459c8b4d05c6275c3298e0f054e0e6400887930d12085c0c480b309c605ac07842178c4a3c820c4c91f1c1e2cf2078c54f08d100a60088e530cae000c05980110c9600a42ee8d450d123e8c32580f11c8e2ddc36f8e31119221b45068b6a81e31c3462340ad880a1412014c657000600a42028b4d092500a60088e530006192c32b85dd002202cc0c4820f015a000c3258b39169a00a456e801f004602ac1cc80f102ce21f443640299f9e24fc3df81330d5600a40788d450d221a243288fa30ab216dc325870108b617cc5ac80810b1a0acc2d8811316fa07aa056c0030c96195c2ee864b14ce00440598189041e15642db8003127e1aac3df80f1005204cc59c8b4d1c3202b4058887d003e383c15990371f9e044c61d420f80060b7a0c6c56f05bd06260088e530c96000c32b85dd0c9625040598011000603c4397887e81872d340f840c18182030c679418181822ea2059c0031f42053c008864b0cae07c468280cd12661aac3df81950c96250453380110302394c05941819792109445e40118022000c0c08657169a062420284930332351436f86890e190626008864b1dbe000c59c82350cae17744eb8fcf022606040cd86ab0f7e16dc49f80f1005204cc36f8d591e3a23246968845114a22c41db8da280230d8400186571dbe275c32585dd169a004420284931a8a3e8c344839b012206241948e31110a10c478e88c9095a22945b3842719d906260c08b308023192c76f8003167208d432b85dd13ae3f3c089818105be15645a686ab0f7e16dc49f80f1005204cc0088aed03123e8c0e889408313066c533905d16fa0e6c1f18fcb206d00462ac819b0266078c3b48dbf0022416c7b38acd05ee09e41be41818cae3b7c00189d70c9617745a68b3916a6053c7d0806d0d561efc2008195199e34b44648e3108b104fe7f28cb681e73e840e5894081e330ac49f40cf964237a2048cd0306fd00461cd8ac70e421a5473b40038e021b3c70985fb0bee03c435b800300221e4c55282ed06ba3b3c0678bfb0cc50046078809106661bbc0a88e130d6e000c17b85f70bf638546af8e590d9e1c0432b819b0736033c0c68663080213fc07982dd0022258c0cc8846802315642fb8b19127e1efc30c905b03023b3c008816e81e73c4c10c821e819f384c2f680f10d6e000c385845881672ee46318b83184234c469d8c45179502460018e130bda03c435b870b0626195c36786f30c96102412b85d90b16198c22c4013827e0ec40c440038cae357c70986cf0bee03c407986630802063470a864b00060b7404880cf09f624ec1c08aa505da0ec42538f5f0042005c00d82370166083c4b180df0025083e8268333042e097a067c0910cae385400182dd1abe384c3678e590bee03c435b846d01e6198c0c68d531ca202c45a28b7512460a82048c0031cb203c4079839b0f0a0e02001c6571abe384c3678e590bee03c435b846d01e6198c200818d083e0d8417b85fb0bda192c70a8a67070a1b6c380827906ea084c16182891cfe13fc155839f0ab224840cd8c33016a122c06781531d9e05bc7e5806f1ebe3fac2c087770b521bbc17280031e360d1c3d188050ffa083c2f080030f5a2df4588829903c61da46df874b012211ac58b8fd902022ca41218b24841f1b3444c400380062a3411d881f0486083c3b8873b01222e0a11dcbb114ca2ba45a78fb11b6e083a001c7ad05322f2414d823b030e2e145ad8b8116e208fc19083e50992000a11dcbfd17fe08ec60f429b966e061c5ed42998f5a0cc4048873b0e6e1dc459a8bc9176e300c77440f381e21adc6af8e151cb21b3c32b80f31da639fc16e84ff06ea0e7c49081ef189503ce0788e130bf617b4367864b0cae03cc5ca84f9042626941c042138d6e0a6418582130432176437940f381e20ddc22c40f181e2195c7098c310cc617ec2f68e150d9e0b740798f1304a60b843ca8f8083133d7c75f8f0a8303074471040f18d9e06243c981891862384c07885fb0bda03cc14d86571abe063470a8e590c9607440c08b2b05e906260788e130bf617b4079829b18621b8432b8d5f031a385472c839b031238840c042f59106227c44288b306c6225a0c4ce591abe310a078c34f1862384c2fd85ed01e60a6c37086571abe198c078818d1c2a0bd40c4816b17ad0bd60788e130bee1b3c38081d51f963d7c35882f50eed0d3e6188e130bf617b4079829b0dc2396432b8d5f0cc603c40c68e1507360dbc0c4cb27031223fa079ce131862198c0798e151abe39641a7893b06fd0d3e3678701069e0e6c059801f00362c6c7af40f38cae357c7098c31031a17b472c864b09c603c438c8465134a3adc0798aaf17391e562c58dfe81e707545bb8b5c81e31b3c3808145024a008c07980f116051c667098edd18610a860ea84011c2617ec2f6864b1abe299c70a865720a621b427f823502e60544795858b0e320a6447f418d8bf217b40c68d530f2a0a820c6c5691db9) (ReplayFast.packedGroup 6 0x38c42008bdd1e3906060df81b1184e2e146888c6719ee34ec1fd846b16760604122872a84331efc66786aa842f08fc12185310a3e2a620f5c7bf032a1aaa0dfc20f0363319c5c28c99179e3a8469d41a58ff6161a0c6c18d15c106761da84d7056a0ac4817418d831a151c2a18aa2831b2aa42a68ad483130b3c166806c830b2fd44708bee8227044c63b817f17e5044e0bc818b17cd043e2388b9e81e7297c4a989f920f2273a008c6090c1e2552001c6570c96000c0a5859f002235146af8fa30ca21a2416f8b4d0bba401c2818f1f128210046e08e170be6106c079819b01560e6415682b30b1a41dc38490110226062482d40f38022357c001814b0a06192c6a286890ca237042f982df1e3e385c7d190770e1203cc28d40c3818631ec62481b31991030e61c819d0346319a059cb55084e32f2041c0e902dd0046001808305be052c83b80830022195c05980030296030a059cedf13ad0046041800302960b7c0089076815f3b7c82c40118106000c0a590070cae192c2ee80111d8a416c059841f0a0610045a68b3914ce1c440878f3d1dde409435b87851cb640c40108233015e3d741078185048614c411f40118166020c001814b002102ce0418b4d0006052c7ac80b282273d0477740b38106000c0a5850308020b7c2ac90070cae192c2ee8b3914ce1aac11080b3127e16dc7bc905b02ea044c091887d10fd044e49f864b03363b7c11a859f16fa0cfc5b0811307c502ce04180030296140c2009007169a02ca0c4c51b16fe28140d2818d031106966a081b318d106363d0865b0a2e165454240b3a022052c2d286b708b21c240f88edf01650616107818d030a34c46318d3b0cca349a0c2c1851a821e3c5e841859192196c0c28ce6831b024418683110e4630545bd418996fe318c69d81b310e902ce32586571c6218a42ea86ab20b6060c43188c90a122c32056c6ab0306416a041ce13000617dc36787011f2100be49f905b123614b432d8bcc800700bc0a2825f200e097c01780031ca607240c640038006097c01781450e42404c8124003805e0514618900718620634017800301a605147a0812480f710246c3402f842e097c03d829b0cae097c325807b0bba107c0568003005e085c0598a670312020c21781a51722035432588dd05161c8a0d2cb890e6a2ccc5c7818b16821ed448c4083842e097c0c6407b84be000c01780d5042e02cc3808657034a351432880830d2201ea056c25f042e06c414d8003005e035438081b11a8a1a4432882170cae02cc12f808300f701ec2b74083815a020a0d8c25f000600bc10b80b30c96138c32b81b10bba06fc0f5856f085e26c406a88dd051624f42cb41eb84be0b7a0dfc0b3042e097c14c41b1805e097c10b81a58cae08640c640c5835a06a45cd4039934a0ca2017c1b1055600bc7c6802f1a8a1a4432882ab080a000c0d88217046e02cc32587011db60a82017c2ab080a000c0d88217046e0a14059864b0cae299c75984931ca200e461b841f0bba10bc2ac8b91005206940df83e9048e0314017821f1c8e00a40628c3d032e07aa155c1b1042e063214dcf8d03190a160d882170006192c11b8285080a0a6c533845108a620a404a903905bd0a6e00181b1042e08dc059864b0e020a14202829b1a8a19443488edb1bba0a86414809485370a1420280030362085c11b80b30cae124c14c816b11ba356c48a42998c962f92142c1b1042e02cc32586570ade1a04436823b927e062c3df421f97121cd45998b8f02662d0425c83048363085c0d8821f0ade357c232864b1cb202cc2718e470535087e10b81b10ade357c232864b09c62ddc5ce41b19abe000c32b8a6d0362384c2f685f70bf2357c00186cf073a396410b80b30e0210d45f88d95043e3d7c46e886506360d443ca877c8363384c2f689a51abe000c367839d042e02cc10f8ebb17b206c210bc00301a6053c05981f08107192c0418fa2841f2f246f38d328167195c76f8299041e275c059420f82a20a6459c833e8167085c142823b1b1e000c059820f0542192c20985331f962b72150c64b053202cc27181970d410a1600180b3041e195c11d864b0532177476f870103aa075c7ab83851a8a19443448695062e380c6de82850e4629843054217800608ec14c82a100f202cc10786570c96177476f819b09c63f2c16f8b39169a2b742ac8e1f0ade08d47058b7d08ca10bc23b82ab042e2e72155cbf7180e303c60e8c2907de18fa153c38106fe0a4c18c420f9dbe0e6c10788f0854302cc11d8edf00061c040ea80411eae01dc34c865108262d246de429b832e2e7214cc23b051324ec1944197832e30145fb41978316065a10bc18b077a12e465e40b38006085c069814f04763b7c32587110cae097c59c85dd1f42140c1708401204a1c743908689038a0efc059425f91f20ca2121c23f153e1464555423f918a233c28b88c6819302f40648bba816702cc82d88c917a234f43c78d40800f30b4003423b80063ea4001823f0476087e10f8d52847f000c10b80d3029e3b7c325865718622d4c59c85dd1f42140c78f89d714f210043df8ebb0166116471888c91a5a2f8425c87db1a5d08ee75d81d4846f0afc10fc0d70add085e76f81cb041f3e8c7ab40b38f7e05fc82d4011a00e085a001c4e30022000c1078b310165000e0088003029e))))) (q (q (q (ReplayFast.packedGroup 6 0x38c42f980ed037e1b547dc879b042503b637f86af11e61b4c07b80131b8e03b476789a50c5238c40d8800703e605ac77c816906ee0ab41a88a6b00fe13445e2816e81db26942f686d30e3a001c0f980ec82df243c480890911fa24441dc890a802724ec07b82f10c022cbc36984f517a618bc1c1869b00260c6207bc51109ea195c49d8499091e03440df40af92e60e441c68a02814721cc43b850d10f1001e0038af5000e028c05780cd1dc502be00381511ce2001c37780a3015e1efc49f818b0442157c46a851111c624ec28a88c2815f195c06882368147001c05180af1f2e3b8a057c0070146417c49c80f28147028c00381511ce1028e07b80af000e1bbc3df893f0316001c051816f1ba2415c22e86ef053608820b7c0790dd213d40a883510a2205bc37f886e8147001c3778afd0a221bfc49d89a5052a028c04d40f7815e001c0a880f704b2141c20082f1043103de057800701e71bbc28881b11276086206fc1db203203bc01340af8cae001c0a884050a0e144437686ef0dd2101437f88f30e1224ec2f685f30932123c0318463099e0c0a051cf9313460752046ca5f1452151c52540078a22023437f88f3000e02b47c886d31f2d001e718808d000e066c32b80a30dae192c6a28d91073a17b44d28f97208239846fb905b0f7e24fc2c880af01c6047428380df080234b457188e68147028c7cb8df7000e2ddc11a40a3811a3b54046893b1f52195c27a8971000e028c076cb7708ce0a6c69d40df82e62322056c14b1d2a0dec79e40a58b6e24fc82d88711b7e1da45b081e0811b029453f80df0ede03dc06f808d000e23cc37f814b1eba3a547c88e850dae1b4c12c822103ae3aac056829a81bf1bfc04688f301be3e44369835681bf02347ae800703a9029607b808d02960bc420088f50a0e0294369814b1d2a04240768232814b1bfc0a585070da63e4471b8f448147117426981d4811b001c07b808d04be028c052814f0a0e096420080ad078629fc71882ca814b144471881b103d5028e04680a3014a03dc27b81f90425028e07b808d04be001c32b845d043e0fec0a78507037e29fa046c51101ee195c71881b105e208ec07b80df09ee1d1c4d2862903620bc410980a30119037e28880f70cae38c40d882f10476001c07b80df134a23e431481b105e203cc0a782f10336072415f829b0301037e0d882f11c62195c06f82130477410410cc2190515084e598823e81ef001c109893901ee101432b81d7043e04740528507046f0b345ea421381ee195c11b80a503a62f541098510846f001c07b8939043f195c0ea821f05c503de32b82cf1cc103d622e84d303b9001e00381c3039a03dc07a8f791b7a0a1c14a829306322ae46de82370a221c2479a86890d1a0abc27042378cae0b0c2888e31134a080e820823b046903de7bc8007038601fc0e680410cae03dc05285110dfe38c41098bd51e3a07ac27a84f70da626943578dc700da32cc2f78ecf04ae080c0b7421384be189c22985eb0e1103de00381c303a2195c16185111c6206c417881eb09ea13dc36989a51b8e17b42fa862901ee02320f5c2f10cae41045bf893f0f7e0884145855f097229f207bd04b19660ae2003c6571ef2001c36b90571b2235141a885ed0bf203dc07a80791f960a9c71889a51ebe3e5c730887a81ef001c6c89057039e071436b8d451ef2195c07b8f971cc23ed453f8e310362410412340f7800e36442fd85ed20ae1b5c325865709ea269475b821316e9001e7bc8657000e3e5c0f58ebb11ba0a5414385110dfe38c411b8f350e124104011811f01ee37dc3448f5f048e3984214845109c1091e3df829909720a2a0f5c0071f2e07ac123814f0a0e015c0358a7885c704742698a190a0d091e7bc8246859708644648d2c848f2cc411a41eb8cae001c2888e3120823de473081b105e207ac10c829b08ce348a122ca5b13c62b12101c70302ca0d541a98e6f04061b9a003c657000e087e28881bf8da61bfc6e38e31134a24ec2f685ef0be617d422f846308c20f5c3cd410f90c22052003c6d305c6001c0e0882109a6043c07a82450a21043e7bc819b037e06c45988c4d16fe043a0dfcb31041e091c087841f14fd043e10781bf0abe28a2003c2e309ea3de400381c51daa14444d28bdd0c5203ce791808d976a33cc10f8466800f1b4c7bc81db06a2001c07a8079054e05bc07b8244800f0b8c06f86d309ee13d47bc819b011a371c5ee8cb3021e001a046c1db06a216440cd80f304f20232122c6ff1b8e26942f786e6811b023414f83a0811b1eb459882e5048a2edc0468b54848b07841658767048a1cfc5b889b917790b965988bbb16d232ac17a901c854333a4627831f19c503ce1b080f312be0a8429182e508710bd61558cf685cb18c40f389f485c7195c167c48f059b24ec28842c381a23942159c6ff06f20aca15fca150a2614a42928a7a856720cc0b742ad8e06397a155c2a10a7e1e2a150ca430a1a295a14dc8bb114e14fc4574299927e1e0c2af8220851734b45d78cee850b01d481f425f9cc63b742f88b5e848f30245db8e9b16a9090e2b38f02847f144471889a50c4e18a478e809b16fe22fc461850d118108de03c88dd06f205ba11ac787115108ce1888f91154a17c43018e6a844334ec76c8cf6843f2da40ca8c06837f2f3c74d8b848363) (ReplayFast.packedGroup 6 0x1ec49d87851b1e0d840c9833b14e9064e28c8aac80f72954521400980120b5449d82f51c361e146c78e310d120d841438519071e0c9c363854d0eb6064c03d883d107627044dd88051b3638ec4de42879b320a1c0ac87f713650bd649d8a2d091220d43c28e3106fa0d2c146833d0cfa190c81284030bb62ce42b542d5801238c416a82f50a3214bc5438a810c361b1c2a68709062a1adc4d742f585ea0d2628e8a0e85eb0e3c53d8ab3157610343ad42d5944614642978a76850f0e3c1a482d51b622acc41f907c8013262c1aa8009130e262c18f4009850e00241b083651c061adc4d6400992760022143c35b0a3224ec313828706c20d9470186b7133d0a1e1c782670e2a1fe441182870d7a3c9417a87f710761ae40bf8a45133e12ec526435b9276366451a835b06c20d9470186b713350d6e0ac82f5031a35321aac34f06a714bc28e8a34869f287c5074347943e25e2004ca751462292452b833b02b2104418c84310fc61f9c004895c863f25f44bb831f12f50cee5248a57135a0c5e360830a850f06346128d4e83272a9c4c78317137d05de32a86d10ef20a1a09fc177032604fa143c655050e07b47fd42bb95ca2b9a116c45d1cda07520f6c22d0b9240820c4c1ed1ff6062411682ba866b0ecc6f543339afe283a14dca1d0a3a294a10ec481015238741108df3053611fc10e433187162732193ca4512f628cc2088547093e1e9a190c9cb0416291a180ca8f15390b561c782d484d32ac44ef8aa083c305641a6409f879618e436585770942150420883190fc61f843e088050f9e11342258301104e132c266865908d616cc802868303c21d0c134809e863f378418c431b892a0c662a08302862f153403d430b894205642a0830b06050c561b2807a8627193481042d7871e0b5a182c3050a150c3605e833b17f10c2e17486a7060b1bf4193430382b2184a17fc09111d10bd61c78eb1069101f603e843485e309cc83840878152021c06f419383260c52172c64905a2403a171c97f14b101ee1c7807b10390b861bc835a85b308b47784281881e0a0216ac2d50eb50ace03c82b311b90b5e77f82d59a8e0d22169c95703b10b3e05d8b3e859b17cc2fc8674859714842878a3485871c8c53185ad14e10afe2e685cb00d90a6e15f829b1ffd0afe323845f1ffe17043b640af815e282448b42b988b6168c22e42ad8522007c7f042a98552068457742a9991e06ac5d241b598f62edc0da8cba850b0a143b28f6a854f0c7c79b408380f2020a14dc3fd08b90a66070846e852b16d42cc428f8b6a1ffa145cdc517f10a1e2e386d1079e38e2141c0d71d75093e55b89e905d62b6a100c24f0401097e74c8e971289096652e88af06e22682079c33501e501a60348490848f34dc6628563198508d611a8a70847f27bc2d08a0a847722344fb89cd0416294a11bc4290cf508d64e98a3c8467271c196899884430104023845c843b0b4c16a806c84330b5c16c806c84070e6c82b41b1a01a28f2079c33300d9037606e805b0a2103760038787147901ee6a38e86800f195c00380dd0af60874079807b09ae0ed432b87cd0b062a4a079c00701ba03cc27a84f7040608740d8420389ae0ed434885fd0bde1a2c7878b871d7906c658584d7076a1a442bc857b0d16195c27a84f7046636a47b085830bcd03ce00380dd043a19cc26b83b50cae2c4c2c18a930ce615e42bd868b040603cc0238af710d503160628c0e81bb144406e80070cae3c0410c8221051a0dec74a80a50361086636985110dfe3e440038f0101ba0b3449781b18362086210fc21f087508ce0208b6284332dfc10c8b31118508862eb8f971b5a141a10fc415208d086610c8cc30abe34ea10cc55d0ace332206ec0070cae10147758f270826144437f862701ba115414182a881bb195c00384051e4e3bac2098511043e03741108405043203cc283422180aa011c3ce82e0843f175c2f18e7e81e71b4c27b80f284331abc2834213836e2eb2101c6910d163a443794187910e301a0b9ca0913b21e5a062c18716e102b66de88dd03b9028e0728172805323cc28840138052031454540078026028c0a280ad000e393c12c893f0442157c061d06f146d02b600980a3028a2a42052c1b105e1028e009800703e6028c0618203014a052c762825911b221f429340a58406030c051800703e6004c718814b1f2e3b1457a80ad04b23c740524203818614443c28e948187004c00381f30146144432b8e310405028e00980070a2210140618f631c6210140f986571f2e126431380a31b2a05ac1e286451a1a0a3a061c4051ec607cc72380a396ee030c05141eb81721dfa0f0c6fb0b1d06fe30886a88373191c24241818c3637920b9c12d1c7905be095843e82d30ffc6e741218da6392a07bc62105fd03ce2028d5681db386c708402f99d2320c0dc8cf680271444009893b0dde001c09080ed1e963ea407b802e81db004c09086d301da03ca090c6d300261bb449d89a50be617b447986ff0dde13d432b849900c60c0c26786ea814b36d443e80a480271b4c009851101db1bfc4798f908027004c07682cd01ef1ca414a8c2e81db0b3453f82cd000e004c7a586d309ee1bfc35788f31f5203b4090892281db004c0038f4b17d500be49f822120b600bc2af89348027004c53f80f70da6001c32b89a51b8e)) (q (ReplayFast.packedGroup 6 0x30c00880d9111e1be404c8e3111e6059430d830900b61a3c0dc81ff0c7a10441138489047e0d2c108822d12ca0d7c03d83850a321c6c51c861512f108b646e8b4d0ad5084628c894c83ff146451141b98e06289c5228a53146a293410e84e5093a08fc1a587d1149e190c4fe823682cb0ca4008800901b2223c7188099030206e40ff82110c7a146451e899b147e28e41478164844f14741a7421d827e284a108c94512b625644a682f912a907fe5168999145e288c17c8a2a8373267c5288a53146a0be452641938942127c519418192760d520b2cd990e25058e4cd8a3f065a272209fc52f146903de1628978813302642a385431449037e6fc8c6d02fe2fb206cc3790c521c3a04cd07f144d004619480090186004435b837705da3c2470187cb01b202644468ac31d0a19fc6ac81d102c617bc70e8e09101e11f401284a707ba2a9436882dd01be03dc10e40d98d6e39ea008c0c306520044004408b9ce61e32008c0110116120430d864704fa06e433a826704b604fc24086470c3619d479a86451d2635d40e88334811700440b2808b01b207fc16e8347030203dc0c941ff9d1e36f43d98729045a15c20c9c6fb14de26b4510895d14e615dc1b682648303267c52b8a5112a227345278a1306da0e4c113416586f209bc78686451d26356c6ac89fb038a099c2ea82c31d7622e2045c62708f2408c73188311b7a37ea00cc22f133e29444e68a531002293a008c7030af6193400880190902186c13e82210cea099c12d85c305e23fec0368db90ae2052c567808b027f093416d408b86f204fa00cc0110c9a1c0c00c81ff011503de0c08277050e0b140c98a1081bf0b74528895114263894833408b81b20d1c16e808b01ee223200cc64d0af61c0c1bc826f0c5239ec7498d5b1ab2181c344816302ca0a7400c831d0832037a0ffc64d0c4e11e45758d3f1b7a19b2045c88d102e09dc04581818a3a286a045c33901160b144e2899714222874196854319bd03de16e807b0df20ce4117899f14a2254452289cd14a635cc6d782e70d4e0db4712883b1072290407b8af919be12fc40c40df804e3e3c2d382112029004632687030d5e24ec786818104961b4406f88170022261c4a1896b130625ec4be896d13021be4364860f04fd004616e81ff0df6004453989a712b2286c1408a62802318d414d8011128e022c4e2401180221bec36482770116265c5088a1704ff0b9c1b684a10aea1ab413f408b858a1bec0458af116ca09942a1836d13390a6e37d89ad144225747218a6883ff0b744cf8a5714a225444e68a13149a0b9c26090730df21b24712808b0aea1ab45ab87811036126c0ff428784ee0b1483342778a3a252a132c08b081e1872127c6471b7a11ec40b424d890202a41608d4b1bd635a416640d9872e02a46c182c10bae093406c82d2845f267c4e6832d14a501ee363807a81bf1934368877901bd05de2d7880281bf0bcc1cb80a9058205dc11781d902ca037c1ea8b1c847f12242fd82770cda3c5419e41e785a2192419e41938a8633da004c009032627da0dcc1b904f90026004832903ce194438e86891c36357c10c851d06660a6a10cc9cd050e28d20f3c0c3065200240f38a430432030c194800903cf14640f342298b42272210cc0c30652002410c82290d7a16840f38159049e0b5c687851d138908a60f382290db60c82114c6bd0a860d24814843112f20c544cd421d85d6260a10cc0c3065200240f38219043a0ca449d8264843b291c0ac86c70a3a28744ad902906d20b5c4c24219a03628fa0dccdd904b61204110847f037237cc10c41e794ae079c240861b04fa3764110825b043a06e413382db0152352c6f583b3079e3fec392421d84fa10c4168823f1489079e0f38a5083733764240821d08fe375c6f985d10bd20ecc0dc41e78452295c318843112a20da40f389cc85d725244c24229948a28d416a849d045108fe363823e84cf2d34241424f86d2253211fc99f0fee25f2114ca530b421b0411f899306ca0ba435383310d0d027e6ce868906110026004809f032714644fa409f93ee002619480091dbe027c0c982290a3229448068287139908a651a8159147a186c6ce85010d120e143858361045239543d28727063228ca114c41112de278413385412015064e04f8a2304524034516409f8c963b7c0cd88f90326027c28c824f050f0bac529424f93da27ac75789e4813f28d40ac89c91476093c1a6898d109e027a127c841013e2ad20c9c8f90c963b7c0c98229938e0bac51741e195520bac4ee419393122a6454e89db03c22a6a004c32901862234004824f032608a417f878504cb0d2451a422984520a1c18185190a9a10c449d8a13062e254430b857706d209941988344850f0bd4519875b063628d2114c05b1459064e127822908620c040c9828686030c0428c8a26845324ec2188a1f0c62288c5198a35157e25340ac8228861716d431b424f85aa093c18f82d513220b5417f83650d8e288c51a830b147d0c5e5288a4f0c920602127c24f105e26dc5698ac115420d9418b431f94660c0e28c8a4485ff146411d42f58716272216ac6af05fd08a61148318850f29140ac84110a8e18c4523894f20d620f441c879f0d09064e2a68d7d10721f7c181823a80f71af436489e6801300244c389770c7a0c7a004c0091486) (q (ReplayFast.packedGroup 6 0x2bcc0a58189200d05f601c817d0f990666244845882fb00e42bc857b057605f41048aca82eb135c0ba8185807206120c4cf5d09c106163e6817d807215e42bd87a1007215e42bd88a282eb12cc58740dd89e20372082c4b7020905ce345870908b100e62f7803882cb015c028849882ab005c0298108824307f41778230823b055c0aa89f682373a2c0b7410f8cd219ba083c1b5035606845d340f99202244c1968902818b3d2459840ad82b2243200ec01d0435029e33e80898c86176a00ccd7707b500460088019018a05340568089021e3cb40904089802202b43698019018a0534083810f09e207bc07c8043023e07240e081c71e5a02246ea868f06b2029a087c0191d3e0312083c011003202b416680c5029a034c77184f101f207240e081c71c463cb413f90571baa0adc347835902ca0dfc0b982ce81f31b4c26c82c109b6011c3788692819717fc1af40c5818a004405684f1059a03740cb40c5815a00441668b310ada00440628019067208dc28888dd0da61abc1598e74818b2ddc79d8018815b0ce400c40a786fe0594582822d02f90236313903280f309f430d84811bb23bf4110825b0e4a07bc6dd8d650e59009e361826c80330ca4008801900f208d40138f4f011a23ac17c408d804e004419480791e9e032a013c027003201e47a48b31010f34342b7402796ee006401340798652004418180790022021c6f78441003212f40cd808d0382041c0e188eb014e0b0c12f40a7984e2f3c633810f1709023603c82291dc23ca400880871bde00641948f4f06ae08fc6de824f0062089c08e81b880f30ca400883030022021c6f78019011a3d2403c83011ffa343412782d7057a0abc1718ce280f30ca400881cf014e066439480790582380a053c35106f9023600880871bde00641328d5500c23a54053817509b20abc2298246810f0ca40088303010e02b400881c520ae3d3c04640ad8022021c7a782291dc23ca400c80c520ae08fc0698031023a02b2062c087065200640088f4f06ae0724160870d06fa080c11f8e1b1d1d021e1948011060600440439057018a004482b81d71aaa0992043c32900220c0c04381d1039e0064008819b01f219e43258efb04060b741be8211046503e604380c59e920232043c019065200440628303010d031600886d70406046c0c280ce810f0064132802780c236d200cc329002218a400c8645004e08d40438f4f018a03e40e08fcb1c621c241608f5f1b4e0a3c30282f4818b021c07c81c3038200441948027046a18a400c864520ae3f2c38485eb05820fec49c83db0312031207cc329004e021c7a78011019708d411d40c5818a344467f8bbd1a1628242238268818b0a6c0b98d1a810f004419486290032191482b8f350dfe40f45bb8087018a047c8249051183219540b940c5804e0ca40438e1f003240f4008864520ae076c8348fa902e63062043c32900321914013903d16ee3f2c008823520ae021c07c81db01963ea47ab8d8f1c3609ac14684f30bd60b041fd877b05b20f6a043c4af05360312013c329002218a418b808706ae009c0e081b8804f00441948629062e021c1ab8019049608a47708f2920ae3cd437f823f006204740ee84d9004e0232043c0110032415c1948629062e40f41328645048a3f2c333826702e6021c2f142679a360b0c67f426581be0b0c089425f981e2dc462d810f1779092e083824a84770a3c1788c0e83730b043844019865218a4008825f046a06e400c42358da613c4734401984be0e1400880191bde0e8419485bb002237bc446823b132208d41558d8d10721e7c31d8853138627fc4fa86c505ce40ec4e840198022099c33c864b1df61b5c08d899100320a1c1324267911a0a0411d8547050e3442046c08d04ce09da18bc6d30d5e210c06e86f4848b09144468281132214fc1334265981e03fc13242679a22099c61343159a2630a417e8cd086071b4c35786f501ba23a20c2c37d042201840c24175996232240ba8b70860312bc16180c4847f2cb4161823e85f30a3c17acc0f032a2dc2178c17f19110bae1c98978859f30440bf8c8a818b0314658423398ba2f0467d8ce71a2e0b3c1198cdb0892234c68a423d847a33ca0c5cc07031632aa16dc4791f510b5e46e8d0d1f2e091a11eccf1177633bc11e8c8285a30bf467140618b4a04340308fd0859b1b4c08d42c3845e223429d82af94b63d0c4d0426d8d7e27c2053cd551e920752013c3d3014e0abc136802685831a2434684da8313011c1e8864f03110aae35e89d4853708bc119854711190a3e11782878a32058a03cc0791f2e357207cc11f2091009e2528d5101f2009a134c269140d0a064f98a2f0b42271a13fcea51add0236155808c84ef267c4cd850d1341099e07f816284cb25e44e48a3f1476200451e4233846628ba08dc5a5021a3a5408d42278c4e089c70e425f8f0e1f4a126c689158d092e6aa81470e8e077211fcc0f191205ec5b8417d82fa323211bc063066d08b60a386b282fb05f460b422980a239e2113ce4d1ee5069651f822913e900460088513034a0046008800906520e6c390871f0bda1a243844011845a0ca40088d8f044d08b619480111b1e087200cc01912f9084674c825f132907fe7128a5083730de438741a58a4a28d20b2ca01132a0dac4d5407b8c120692008c3290012) (ReplayFast.packedGroup 6 0x142404880d7025a00b406381e31b863dfc3b38cf10ebe011c3bd8d8107be057c6e6814b168e192c733820b0319031e65580b91f522eea016c61f090233dc6418cab0222156401685c503ae299c7598cf1177602e46e140a38a12219c22080a31b860a1467884531775028e072812d01722eec7d68cf109921d8c0058da0805b33dc2ac84810c3e17145338cf11b86132405c817114222eec01686768123156425e80a30ea61d9c0f240838182060c03984251d6a023a03fc4bd19ea12cc677807f1eba313c67b856d0ad613648088ff919062da4284818300e62f0a03fc19b00fe395c627407f834632ac8088c83036633da035c4b5053100e6641803384a600340bc808301da077c0068083006601fc061856f19ee031c0358c4f01de38a40a181cd1d8233a482b888901ba3d4c44a8039182501ae048806a818f04cc03f840501060544019800d0346062c0a18c4f04560404264874b19e21da402381e3016a031c0798b3883171adc58084bd0456313c71484d109aa33a41c3817c81db3d6c603407f99ea15940ef807e81d333d42b2800d0346077c0e6856d177602e407640dd9e7e020a063c0c7017233cc02c8bba80670bdc04180e900d6313c077803319ee157c2c283390dda03742788ce70e1a0962019c0830066301c0ef8cf50aca12d42b68a3680ff15b4061406b99d2020c0198c07001a068c070806b102a2a5425e8325046e0ce47528cd70db635bc0a88cf5102615946e58cf119de350c2ce883080d7301c099800d03461d543a9874b0ece3b341218b4719e633dc035857f17762da403f8ec881d30bdc67b8091810638a46278033180e00340d182370672024440a84bd098a132467a8cf102a23b0c37686e91f6e09547c28b470b262f7c46b4091810638a46278c070266003458087550ea61d2c3b38ecd00d615fc5a38bbb16d23ea40ce8f2e8107020c0c58cf719c604e400681d1177601ac3b387530abe073c62780e905ee068c0ef88af0ada3c4460382fb152a339c196835106fe024435788b6831700340bcc1a310d903a60418ce3027200340d181df10da07440e78bbb189e33dc035855f0ed222bc3a5856d02023de46034083801a068c0ef8b0119d221b4074888b0d6e0e1c04181cd01de33dc2af88af0ada05141699001037103a600681df19c6020c0778cf70abe22bc2b688971d820cb445b4083801a0a8444b400d8346077c0c5819102f2063c6738c8316d23e2c074800d1cae202c1508902801b077c0c5800d1eba313a006c1df031605e4641819119ce3e2c67180110622232c66682f7031e2da40d48bbb017200341a88082801b0444671813903460a84674832f001a1e6413c876b1a1a1c1c0f441a9960206847798dbd002207340e88ccd04f20bdc627800d19d1068e0d18c4f035233da0d1c19b19ee06b40d181af1776320c6748e57040603bc713807f180e338c0b383511c92339c17d888a84072c0472b81a111d907ee0968133189e395c60341b989a205f20b8c0c7017233cc5dd8455056a3d5a0b7cb0101ae10bc101406799ee156c51b401d829a338c0a08c4f029e33d40a38c0700ce034c5dd8cf7096a06f4262811b102a0bf43aa8ccd0e9605bc27582f719ce3584149801c822f038476882fd112102ae12e8d6480d7157c0f5402d883e096c0168cef084e02aa016c25b083e045c035802d03f616041e34117831e02ae7d48b68805b096c12e8ce31602095c666806700c6015403587730eea1d3c1e38589057e00b41068c0705fa3e0c0808c83189e0ebc7e283c100fe045c0e68171057206e413980aa841b019c2559036805b096c12e8ce30272095c666802d04a2335c01e823900c6077c67a856d10aa33cc1f880c70e6507ee12d825d19c6095c666825119ae07ec11c8067041a0bdc17e85a5180d094e2af8cf6845b08b462a424f8952102a125c61b03b9091e25a84e8837706ec1928b091e2d0916278800282b30de46c781588237046c40a423f808637f211dc233065108d670d8489067a1ad41a590250cfa190c7e68403003e176c0318d5c83fb186c37f8e1b1b1e0cf435a81fd069508ce0088e85001102f605e84451acd08c609880e1102a12d47ba422d898e13146834221844224942a0892a844f0bac4e441db85ca076c70087aa844315142a48a9682b30de413a862904de3a4c14e8ff300c6094c5a8415782ae0564483421b87f23e7210ccd950839043e70682b50431006600c810e84330064416421380323f4a108c0191049082600c8f90840700646d941fd803227f20f6c019061d077600c8790810b006404241db80323f5a0dcc019089d052600c8148836b00647f141a7803219aa0d0c0191db5066600c8e8883130064214408180320202075c01901d5061600c860682fb006434e4177913a40a472e888502ee23da08ec21913ed032e35b82ed019502b608e80ad120905d645b889f0b42225a0b9c099125105b677c87e481ef03dc4a64107820e05b40b9821318e105ce0d181ad174105b61548cb8801b04b4006403980d600e2013c6bd004d04ee32781ec81db04ec3eb400d834e003201cc05502d900a620280ec800306540004019805200e400c84d7076a2e8c2b4848902e900e62f78172803300a4479856f0ada066426b83b50bfa17bc2bd857d02fa369c00c86910072135c34b81850972)))) (q (q (ReplayFast.packedGroup 6 0x295a015c441000633d467b8001189e2eec22483d919e100762b7800f800633d40008c4f0ad233cc67b800f09a633c4221801d0382071c0e480f51eba320c603850902fe231a00ec00319ea15a46798cf70002313c00784d319e2110c1f2803f09de010c2ac801d0a12320c7aa8037180e36140158bbb019200f423a804f0f8a08e46df8fd51fda2da200ec00319ea0004627801d1dae320a01bc0ef008611740668e2b02d900760018cf50ad233cc67b8001189e003c2698cf108860f9427784bd028a00dc7f489270fe2378c3dc8fbd003900de0a98001189e000c67a800f09a633c426884ef09aa12f467b856919e61564580802f036e1ce45dd817d019a1adc6aa8c0702fe0904677830716d23acc7568a831fdd003e0018cf519ee15a46798001189e1d046418509006e301c0bf80e3001e066c0e38bbb019201d4223892d014100de000859f189d000e0008c4f000600b67ae8c068007138c2b6800309c6000462780430ab233dc4038cf907ea00b425e8f7d190603bc0e08e26805b00046278741190605fc36e80e30a121d243af8e350336071c0ae80751775000e01686dd190600dc0008003189d00f620f842500fd00de271856c805b138c2b68ce300922da425a85590ea21f742768cf90e9e1dcc0008c4f0282034c025802d080e2b64659823904ae335c666803d05fa3ddc7b88e9d0b0233bc13c842f006d012e671804916d2000462784b50ab21d443ee87eb0e921d7c0258247097a1d04641817f01c6156467b85090a6a107c7d48b4b1775012625a85590ea21f74276874b0ed21fac3a787730e7a0004627802d0092012c05f80b7048e32ac5dd84bd038e0ab467b84c319e1012667c8407032a00046278559007632ac0a080db15b2000c6598cf704ae320c66b8509199a14d47b2853705fa3ddc213827b037d00ee0d181e2805b138c2b5401d87520f04677400f80023a34627400b8382367a001c0ef03823912000c003001e15ac0058c07028e000464180e5001e33cc2ac8b0119ee06cc284808316d2034c0168cf107f61dec024803b097a01bc00e8fa880df320c2848bbb01920a14035c23b03e100761fd8d790ef601dc6de887b0c560072024c0d319e62c042208447177601dc7d481a11b7a3d5c0e5826b05b235ac6398622807706cc0728fe90fe21fcc3ab87c90e8a045402680491ed611d45dd841f1f5100b60d980e507ca110c2648fe90fe21fcc3ab87c9017a04545dd80491fbe3ea2005c0011906003c6798cf70366002c678844309923fa475188148017000464180e5001e33cc00584b519ea33dc0d9850901062da4069814f01f62d1c0bf855916021dec7e287d9083e10cc718801d097a2054115875505ee1d843f4815f0a720d0c1b3837f19cd00761d687d91f8a100478f83dd1b0206646a185bd1c661bcc189813b0401002e0958001190603940bf81030ea21fac0078cf30ab233dc76585350992107c2108cf11f8a33ba000c00f19e60004677802d17760324005801d180e01bc67b8c0119e2085c71887d8803b003c00e400b801e002c603801d9ef215aa005c441001e33cc01680c91776002c0008cef00761564580802b025603840358b6901a623ac302801d085610cc20f845f19ee37ec2fd81bd07ee0eb45cc8199047212f4027811b0fb20fcc10a8cf9199a02ac168402d8016003c6798559160203340e182131b0a2da42208ff50182301c09580e1005a33c41f28425032a11d43a68102805b2c041098d8508ae000467783f7001e10dc7e2400b800233bc0078b012022301c25a8cf50802002c0e182130ce2361432a8fef082610dc6f1400ba022301c67b800119de003c6798bbb019230046788fc5083e00046779011180e12d467a8401001e0eb400584bd1fe23eba005c00119de1f647188fc5008e404460384b519ea33dc5dd81bd001e33cc22380c90802156440a87550eb21d746df87c90f523fb482784730aa6155c5b48cf90a32145c7ea85cf0c5a085c47d8177110100061da9011168e4044603800f19e61564580806f0016084c0008b688017003c679806f005a0fac2ac8bbb019211d43e387c30f5e1cfc1dd800b014206f467b406f888236145dd844719ed01ae0ca8e811fd900b620f842300fd003e2ac80db0ad233dc67a8131098a01bc67784b307da00b45cb8c07190601ac237800f0f62107c213807f8c0a2da2037ccf70ad233d42628559160201bc1d6807f180e12d4765802d19060fd40398cf916d210b42cd8195010a08c40cd81bd05222eea03fc06f075a15a467a8cf701b615640a38b99012240447b48fe1190601fc5cb83f50fb216fc67c409199ee01bc1d6856919ea13140988bbb2022320c28484fd030605a45b44073885e1812037ccf70ad233d42ac8cf107ce00b4603901101b633dc2ac856919ea33c41f3802d180e01ac08884d9098a320c2848a891262237c119862c80d7066c7fa402d898a2c0425a80e11efa01ac3ea8c83037a06545dd821316d1000e65581a30ada15bc0198c8301ca32ac0068cf70a12000c5b4857f00e610f2001cc8319ee1424655800d02222c04048802d20ea11e40378937000605ca037c1d703aa3d5c15882b5031100b6655800d190633dc04880d7080a04b42ac80a3090200b404b801f00de3ebc3b18cf0805b1564655800d1906101467b80a30902) (q (ReplayFast.packedGroup 6 0xe1400240298dfe0ddc17681ec800b00a40028a32805718c4306865f0bca283c313894d14460b14209821112f100a64a686e51335007600e8a3e804f182451a8027147e1af435185b50052125c40887f50b0e00ac4cd8207129900ae1bb82ed040900a651f86bd0c12216442e894d058e0b1416486f70052266c1bb82ed1af60a547e440298b6a1a8c35e8631040e1b944b4830b00f61fe409e83f103ea41543984027946a24ec010ca0f0a3a22a200ec53b0c1218c44ba85b5188220f43fe85630cb9006e11b8f2d092605342b94017911a005c17f81a4802f005c51f851914a5005e73d868f02c20e1435a837904de18a414b8ac91471005651a816b02ae3222001c1ff0005004e44d88e4800b00144b04009800a00c2003cd97000b001c0208047000a117442b4007800a011c020820e800b014c028801703f20ca4002801702ca189c004801509ba004c80c823f1096001c38540178652006c0048569047d0026009884906520054423805300a2005c00885591586002200bc1f920310056029805100aa015c00a801720c20d444238155032d005e00a805300a2411200ac84700a601440238043002e00542ac856909b201aa00ac229002d004e009805300a23f6a002c0050029004e02080430025005e0208043004200a200ac869002e007400a802702ce014402981f10082010c014c9231091009e423908700210086021804103a900764238053002e015400e801106ee216c19f81091c9100767848df1003a014c00b8847021601440f8801505c2008200ec053002e211c085805103e2005400e885b1e1a0d44010cd5d019d007602a80530682005c423810b00a207c402080431be2248c07c80de803715b4028801d00361c2446680288037014c02b801a803b014402b805b134a24ec46684928037217c281400f8c661982006c6cf1cd1002e3678e7c800b1c14194400385ba00060138cab000a007400082531955000667b8003189e00340cd80011602002c67a814f0056320c072800f17760104066805903961dec0368cf319d233c420084c919de3e7c3de875d054e205408c8ce3180e0c947778f6f19ae00840da80eb1e321b6416f400f801633d40018c4f0002003c25e84c919e20fec415400f813a00ac0058cf50336003c202840107f608f2007c003189e00ac64180e5001633d40a7800d03360004580800f00da24e405a8cf3088e2fe43a18757022a20540978c0719c63bbc0da8f62801f00ac0018c4f190603940cd8001008e01446788449001e1d6400d8ee319c5003e3a287bb1f623e247638b6919e6003c677402b80564044603402b83862eec0158cf3088e03240058cf5029e000c627800d0336000409580e1180233c402383fb0ef63f545b48fb10e861d5c08a84bd1aa500ae0e28ce903862eec0058cf5029e000c627800d01b61014022806d19ae0adc151884c8017000c627819b000213140158c83038607145dd800b028e0534603881506e61d543ac8cf31b7e1d140168b6900ce01cc5a3402d980e33a4627800d0336000403880b71f6226e40dd8441053e335c034841f011e0484008400b8056002c641402b8006313c262819b000200ac6798003189e03947df87550e96000479886dd180d00ae262856109cd002e80881c519d2070c5dd8003189e1314271800d0002301c070837319e6036c005806d008a08fc66b82b705462142006c00d004f094c00ec001018500360068caa8037000c627812f033604542648cf6801f00045d98f390c8e05ba006c0011e51002e60383e1080a0ffc1fc8cf519de224c67881370756112426183cd0f6e1d2c081810505ee0042001c00100162eec0a0800503f2000c0e08cf70336034c06d8b69030e36ac679400b828207da002c00103e5000e0738eee800300046278003000a33d409b802c800b000c0008c4f1602001465581390266338c60380e7001a000c0028cab0002313c0998c0701ce04a40924005800a320c001804d0002313c2ac856919e633dc005819b03de071c5dd8447061a107c210842519de2da404a801f206d002e0028c8319ee14242b48cf3000601340948001189e1564005802f001e12f42698cf10886154c49387f11bc61ee47de83a9206e33ba007c003025200040938c4e8017000c0008c4f0e72002c0918e35180e04d4671400b800600046278b0109aa13c4268817d0d6e355460381351ded001600181290002313c002800b1955001600284bd0002313c0778003009a2c0409c813303f603a46718c07001b13542688148800b00046278741006632aa001c00f195600e40078cab001a068c0008c4f0ab2007467b8509000a009c5dd802b03a633a400180a9006e00ec3b3875f0fda057c1248554800700ac2ac800f1956068c006800319ea33dc00280271776142400d84bd09e2154c54c87ef03c21d840af4037995602fc16d8b688057003c65581a3001a33dc2848876804f02e414581ea800b33dc284800f195600340d188770882000c67a801d19ee14242028153001e0004627814500862c0457f8afb0056074c0688ce9007a006c26a84f109a2047c82b803706562b5c6b781490b2a001466b8c0713d62b7c0138abd06461a9437184b11d5100de671822f0196047200dc001189e000c67a801d19ee14240a2812500363fdc76f8036807b074c73240378132) (ReplayFast.packedGroup 5 0x1bfc00f8031166200b4460400b8902122400886ff02b2002c1d181da801705ac1d28e0d020e002c1a9891c803715b402d8481002205cc83b814b003622b2016c0310c3600bc1a980b310da0df40168043084e2c7c0d5819f16f20d445a14043978e06ac0cf8d1906a23242020c001115100460178011115900567e380f1002900fe01f8d290972308a01fc4b50966306a01ec02f05a900ee0088b22805322ac0148c5518ae130c62840399d2a3d3c2b640378b6a18c435382070a5601ea016c7031c0203440ee802c804f053401340359216243428c886c8067154452b40278022009a015c2211469006646488ef14e100567478fc70c4e01f2005c10703b221b2004c009001636d2006c1fd0446400c00c400b801200bc6ad80328013356c043802f018900061a98a0f0c4e1c3c017800b06fa00bc008800b02d61bfc0008d551e9e36d40d0892312150006017801106a6283c49d8a350a26030c005815702d6189c3878e310dfe2ddc5f48fe7203e30fc0ca801516860684146829300122e9c006800118fa050405d85df05fa30d464d89b5135216e4015403380c22dda018ce3100b6186c3d990270136419433e806500c60222017c78506aa1e1400ec01d114900b60588647010100ae0978116805304441164027846e07c200fce570412136a00ec8a90a2a22b200cc92f0c4e024c20b801f01aa0a3471f81a7003210d46c483c4801f39ec1268158801b122414480a7067900160058f09000a28f2005c005147a00b44548a350016144c51b400b801e016c006861b0016056419c8163003a192412581fd20ca283c01384811bb234242e98b6d08463402013ce05021a2db4605821902f6321200ec1630672089c1d38cfc803741d42b784af0506044a007c00d146a14ec2a585470a8628dc485801111a201e4462400d9486002e00580050361002e0028a35147a38c451c824f0aea266c4e482e702c628fc37d836106f2253477d8ceb0326022a002c0d9000a38c451c4005800a290c1cc865705ba03dc00040078cae24ec6af8245001a002c752801a800b28d4013853b000a20f40154005804e28d400e8005129a003c2d58a3b0da216a431886090b0215d437f87fd0596283c313800712f2098c3208a23062600d4014802d802222a2003c27305e60e5c3278271000e0612007c5ab147628d429d8609121600ac41e8789001e0b2c507402b89be2722007c6270da216a431886ff0f821ff400782c50cb625e4139864f1c723ae40c283c90712288a007c6270c621bfc0078a2308263ae4189821104c208944bc83950549001629d86090056204440687f503ea202438b853d0d76))) (q (ReplayFast.packedGroup 4 0x1e003800a800b000451a88c5000a228446888db02b6128420882e90d820c12005c0010039001e00380a50ae5001e70d8689011a38c41a5893b0c4e107c0088001001200bc44585590dfe192c38f80190baa22a4003810f0005001e0cd803b067230346438caf01fa2dba001cddb10d90006000809f001100060008a5100060004003811c80070004004800f0732000a003c009005e001a004c0410026363c446800d005e38c400a86bd0012222c458817506f2220c0058207116a00dc271830a8013146400440158012003428c88b68027002401080130a322292009c0090a2a0082000c519000100460178038801b24ec0068181114900360c088a90a2a0022005c6ff1b1e08d4006834a8013004c0058009002238c480f80171426189c00a821e802f04fc4564013801215ba005ca35002205640b58431001238c400b8d8f002622b41a581e703fa0a34812867d1f9a008c08683a5133e02b405780ff17c500264568353001224ec50940098022002c7188013005e08746a48487001215a40138fe70bbe00d45298a27006620da009c02f007a28d45288013002f087445640139b1e0df400b8012801700bc71880110912120451a8f95001615a401c8309091a3f9c56c82c102e634aa005c83506121a343448e3109123e54008801b0016) (q (ReplayFast.packedGroup 3 0x128c10d800d10da003c01283c5007e00ac002400f80060024000802f11f2001c0058e1b0d121c7c2b5848b1ea2121c3258d450946086c0068fe7187e38c46ce80190baa3d3c4458f6d0629003601d83390051001e0058e1b0d12002400188f91c6215a40a780a50e3a1c7c06990251ea21f6420085eb0a05000e005800d0012386c3448d45005e00040038039127638c4325856f20ea0e742ea8019085e22a4001803b06720172006c02f0002001c01c8e1b0d12363c49d8e310012192c2b790750e3e175400c8e47007622a419c8c0d085e017a003ce310012001c00586271c36363c344871d0e3e17e41a88fcb2069) (ReplayFast.packedGroup 1 0x1948e2d000e00240058e1b0d123514001802f1e9e363c1b0869f11f200044458e310c9615ac38f8d9d090e122c7a885d50032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19693 : (runProg 6 (evenMask 217) (s19693,get4 s19693 0) p19693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h91 h96 h106 h109 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s19693 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3784,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R (R Z5519 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),Z7107,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2749 117)⟩,⟨⟨(R u65 Z213 65),(R Z4749 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1101,(R Z5672 u109 109),Z1101,Z1101⟩,⟨Z2064,Z7337,Z2064,Z2064⟩,(R u57 Z2920 57)⟩,⟨⟨Z461,(R (R Z4939 u32 32) u96 96),Z461,Z461⟩,⟨Z1311,(R (R Z6492 u64 64) u128 128),Z1311,Z1311⟩,⟨(R Z2291 u106 106),(R Z7709 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z660,(R (R Z5241 u32 32) u96 96),Z660,Z660⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z6868 u64 64) u128 128),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2560,Z3530⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,(R (R Z5597 u32 32) u96 96),Z915,Z915⟩,⟨(R u46 Z1935 46),(R (R Z7162 u64 64) u128 128),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2784 117)⟩,⟨⟨Z303,(R (R Z4816 u78 78) u106 106),Z303,Z303⟩,⟨Z1135,(R Z5716 u106 106),Z1135,Z1135⟩,⟨(R u57 Z2095 57),Z7411,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z540 u91 91),Z4999,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1349,Z6732,Z1349,Z1349⟩,⟨(R u46 Z2359 46),(R (R Z7802 u64 64) u128 128),(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z708,(R (R Z5345 u32 32) u96 96),Z708,Z708⟩,⟨(R (R Z1601 u91 91) u96 96),Z6923,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,Z2660,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1977,Z7194,Z1977,Z1977⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z346 4),(R (R Z4841 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1181,(R (R Z5767 u106 106) u109 109),Z1181,Z1181⟩,⟨Z2193,(R Z7476 u111 111),Z2193,Z2193⟩,(R u57 Z3002 57)⟩,⟨⟨(R u68 Z577 68),Z5048,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1446 u96 96),Z6777,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2412,(R (R (R Z7852 u64 64) u111 111) u128 128),Z2412,Z2412⟩,Z3384⟩,⟨⟨Z732,(R Z5394 u109 109),Z732,Z732⟩,⟨(R Z1760 u106 106),(R (R Z7000 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2697,Z3684⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1023,(R (R Z5638 u32 32) u96 96),Z1023,Z1023⟩,⟨(R Z2028 u111 111),(R (R Z7271 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4874 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u96 96),(R Z5836 u109 109),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R Z2241 u111 111),Z7641,(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R Z3074 u64 64)⟩,⟨⟨Z623,(R Z5150 u106 106),Z623,Z623⟩,⟨Z1500,Z6821,Z1500,Z1500⟩,Z2459,Z3443⟩,⟨⟨(R Z779 u32 32),(R (R Z5464 u91 91) u106 106),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1818,Z7058,Z1818,Z1818⟩,(R u53 Z2721 53),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,(R Z5544 u106 106),Z885,Z885⟩,⟨(R u68 Z1864 68),Z7122,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2754 53)⟩,⟨⟨Z225,(R (R Z4784 u78 78) u91 91),Z225,Z225⟩,⟨Z1113,(R Z5685 u109 109),Z1113,Z1113⟩,⟨Z2070,(R (R Z7352 u64 64) u128 128),Z2070,Z2070⟩,(R u121 Z2930 121)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4979 u32 32) u96 96),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1319,(R (R Z6650 u64 64) u128 128),Z1319,Z1319⟩,⟨(R u46 Z2299 46),(R Z7720 u111 111),(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z664,(R Z5258 u106 106),Z664,Z664⟩,⟨Z1565,Z6885,Z1565,Z1565⟩,Z2598,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3861,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R Z5601 u32 32) u96 96),Z938,Z938⟩,⟨Z1954,(R (R Z7172 u64 64) u128 128),Z1954,Z1954⟩,(R u117 Z2788 117)⟩,⟨⟨Z327,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z327,Z327⟩,⟨Z1158,(R Z5729 u109 109),Z1158,Z1158⟩,⟨(R u46 Z2137 46),Z7428,(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u57 Z2951 57)⟩,⟨⟨Z546,Z5011,Z546,Z546⟩,⟨Z1364,Z6737,Z1364,Z1364⟩,⟨(R u46 Z2363 46),Z7810,(R u46 Z2363 46),(R u46 Z2363 46)⟩,Z3341⟩,⟨⟨Z712,(R (R Z5349 u32 32) u96 96),Z712,Z712⟩,⟨Z1659,Z6934,Z1659,Z1659⟩,Z2666,Z3613⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4072 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z990 4),(R (R Z5624 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1995,(R (R Z7201 u64 64) u128 128),Z1995,Z1995⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z353 4),(R Z4852 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1198,(R Z5775 u106 106),Z1198,Z1198⟩,⟨Z2207,(R (R (R Z7487 u64 64) u111 111) u128 128),Z2207,Z2207⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z586 68),(R (R Z5102 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1471,Z6781,Z1471,Z1471⟩,Z2416,Z3412⟩,⟨⟨Z737,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z737,Z737⟩,⟨Z1765,(R (R Z7021 u64 64) u128 128),Z1765,Z1765⟩,Z2701,Z3692⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4464 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1043 53),(R (R Z5642 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2033,(R (R Z7292 u64 64) u128 128),Z2033,Z2033⟩,Z2892⟩,⟨⟨(R u65 Z418 65),(R Z4885 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1242 57),Z5860,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2264,(R (R Z7659 u64 64) u128 128),Z2264,Z2264⟩,Z3088⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z5176,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1508,(R (R Z6828 u64 64) u128 128),Z1508,Z1508⟩,Z2498,Z3470⟩,⟨⟨(R Z783 u32 32),(R Z5480 u91 91),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u4 Z1828 4),(R (R Z7067 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2732 53),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z891,(R (R Z5589 u32 32) u96 96),Z891,Z891⟩,⟨(R u53 Z1885 53),Z7128,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2758 53)⟩,⟨⟨Z251,(R (R Z4791 u78 78) u109 109),Z251,Z251⟩,⟨Z1118,Z5698,Z1118,Z1118⟩,⟨Z2078,(R (R Z7376 u64 64) u128 128),Z2078,Z2078⟩,(R u121 Z2936 121)⟩,⟨⟨Z493,(R (R Z4985 u32 32) u96 96),Z493,Z493⟩,⟨Z1331,(R (R (R Z6706 u64 64) u111 111) u128 128),Z1331,Z1331⟩,⟨(R u46 Z2351 46),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3211⟩,⟨⟨(R u46 Z668 46),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1569,Z6902,Z1569,Z1569⟩,Z2609,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z5607 u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1966,(R Z7185 u111 111),Z1966,Z1966⟩,(R u53 Z2808 53)⟩,⟨⟨Z332,(R (R (R Z4832 u32 32) u78 78) u96 96),Z332,Z332⟩,⟨Z1169,Z5751,Z1169,Z1169⟩,⟨(R u46 Z2143 46),(R (R Z7443 u64 64) u128 128),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u4 Z555 4),(R Z5021 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1418,(R (R Z6747 u64 64) u128 128),Z1418,Z1418⟩,⟨(R u46 Z2367 46),(R (R Z7822 u64 64) u128 128),(R u46 Z2367 46),(R u46 Z2367 46)⟩,Z3355⟩,⟨⟨Z716,Z5361,Z716,Z716⟩,⟨(R u65 Z1694 65),Z6940,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2672,Z3637⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4220,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1006 68),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2009,Z7241,Z2009,Z2009⟩,(R u117 Z2846 117)⟩,⟨⟨(R u68 Z367 68),(R (R Z4859 u78 78) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1212,(R Z5783 u106 106),Z1212,Z1212⟩,⟨Z2219,(R (R Z7566 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z3027 121)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1476,(R Z6790 u111 111),Z1476,Z1476⟩,Z2421,Z3420⟩,⟨⟨Z745,(R (R (R Z5438 u32 32) u91 91) u96 96),Z745,Z745⟩,⟨Z1799,(R (R Z7036 u64 64) u128 128),Z1799,Z1799⟩,Z2709,Z3721⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4740 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1062 117),(R (R Z5647 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2044,Z7298,Z2044,Z2044⟩,Z2901⟩,⟨⟨(R u65 Z427 65),(R Z4891 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5981,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2274,(R (R Z7672 u64 64) u128 128),Z2274,Z2274⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z651 u109 109),(R (R Z5214 u91 91) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1519,(R (R Z6838 u64 64) u128 128),Z1519,Z1519⟩,(R (R Z2505 u111 111) u128 128),Z3491⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5502 u91 91),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u4 Z1836 4),Z7076,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2739 117),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3835,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z5593 u32 32) u96 96),Z908,Z908⟩,⟨(R u117 Z1909 117),(R (R Z7144 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2780 117)⟩,⟨⟨(R Z279 u78 78),(R (R Z4802 u78 78) u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1125,(R (R Z5709 u106 106) u109 109),Z1125,Z1125⟩,⟨Z2082,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2082,Z2082⟩,(R u121 Z2943 121)⟩,⟨⟨Z519,Z4991,Z519,Z519⟩,⟨Z1338,Z6716,Z1338,Z1338⟩,⟨(R u46 Z2355 46),(R (R Z7775 u64 64) u128 128),(R u46 Z2355 46),(R u46 Z2355 46)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u46 Z672 46),(R (R Z5341 u32 32) u96 96),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1594,(R Z6914 u111 111),Z1594,Z1594⟩,Z2635,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3882,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z970,(R (R (R Z5611 u32 32) u96 96) u106 106),Z970,Z970⟩,⟨Z1973,Z7189,Z1973,Z1973⟩,(R u53 Z2818 53)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1177,(R (R Z5761 u106 106) u109 109),Z1177,Z1177⟩,⟨(R u46 Z2154 46),(R Z7458 u111 111),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u4 Z563 4),(R Z5034 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1442 u91 91) u96 96),Z6764,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u46 Z2372 46),(R Z7840 u111 111),(R u46 Z2372 46),(R u46 Z2372 46)⟩,Z3373⟩,⟨⟨Z721,(R Z5382 u109 109),Z721,Z721⟩,⟨Z1729,Z6976,Z1729,Z1729⟩,Z2683,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1013 68),(R (R Z5634 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2022,Z7246,Z2022,Z2022⟩,Z2871⟩,⟨⟨(R u68 Z377 68),(R (R Z4863 u78 78) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1224,(R Z5795 u109 109),Z1224,Z1224⟩,⟨(R Z2237 u111 111),Z7586,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u121 Z3039 121)⟩,⟨⟨Z609,(R (R Z5123 u32 32) u96 96),Z609,Z609⟩,⟨Z1496,Z6800,Z1496,Z1496⟩,Z2454,Z3427⟩,⟨⟨(R Z755 u111 111),(R (R (R Z5442 u32 32) u91 91) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1813,(R Z7050 u111 111),Z1813,Z1813⟩,Z2715,Z3729⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4744 u78 78),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1076,Z5657,Z1076,Z1076⟩,⟨Z2058,Z7305,Z2058,Z2058⟩,Z2908⟩,⟨⟨Z436,(R Z4898 u78 78),Z436,Z436⟩,⟨Z1290,Z6449,Z1290,Z1290⟩,⟨Z2285,(R (R Z7687 u64 64) u128 128),Z2285,Z2285⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u46 Z656 46),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1535,(R (R Z6855 u64 64) u128 128),Z1535,Z1535⟩,(R u121 (R u117 Z2538 117) 121),Z3503⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5514 u32 32) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u68 Z1851 68),Z7087,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2744 117),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z5520 u32 32) u96 96),Z859,Z859⟩,⟨(R u68 Z1860 68),Z7108,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2750 117)⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1104,(R Z5680 u109 109),Z1104,Z1104⟩,⟨Z2065,(R (R Z7342 u64 64) u128 128),Z2065,Z2065⟩,(R u57 Z2922 57)⟩,⟨⟨Z462,(R (R (R Z4953 u32 32) u91 91) u96 96),Z462,Z462⟩,⟨Z1315,(R (R Z6529 u64 64) u128 128),Z1315,Z1315⟩,⟨(R Z2292 u106 106),Z7710,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u46 Z661 46),(R (R Z5243 u32 32) u96 96),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z6873 u64 64) u128 128),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2576,Z3531⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z916,(R (R (R Z5598 u32 32) u96 96) u106 106),Z916,Z916⟩,⟨Z1937,Z7165,Z1937,Z1937⟩,(R u117 Z2785 117)⟩,⟨⟨Z315,(R (R Z4818 u78 78) u109 109),Z315,Z315⟩,⟨Z1146,Z5722,Z1146,Z1146⟩,⟨(R u121 Z2123 121),(R (R Z7422 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2948 57)⟩,⟨⟨Z541,Z5000,Z541,Z541⟩,⟨Z1352,Z6733,Z1352,Z1352⟩,⟨(R u46 Z2360 46),(R Z7805 u111 111),(R u46 Z2360 46),(R u46 Z2360 46)⟩,(R Z3263 u111 111)⟩,⟨⟨Z709,(R (R Z5346 u32 32) u96 96),Z709,Z709⟩,⟨(R (R Z1602 u91 91) u96 96),Z6924,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,Z2661,Z3594⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1982,Z7196,Z1982,Z1982⟩,(R u117 Z2833 117)⟩,⟨⟨(R u4 Z347 4),(R Z4842 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1182,(R Z5772 u106 106),Z1182,Z1182⟩,⟨Z2194,(R (R Z7478 u64 64) u128 128),Z2194,Z2194⟩,(R u57 Z3003 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z5060 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1447,(R (R Z6778 u64 64) u128 128),Z1447,Z1447⟩,Z2413,Z3385⟩,⟨⟨Z733,(R (R (R Z5418 u32 32) u91 91) u96 96),Z733,Z733⟩,⟨Z1761,(R Z7006 u111 111),Z1761,Z1761⟩,Z2698,Z3689⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u53 Z1027 53),(R (R Z5639 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z2029 u111 111),(R (R Z7282 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u1 Z392 1),(R (R Z4876 u78 78) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u96 96),Z5854,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2242,(R (R Z7642 u64 64) u128 128),Z2242,Z2242⟩,(R Z3075 u64 64)⟩,⟨⟨Z637,(R Z5155 u106 106),Z637,Z637⟩,⟨Z1505,Z6823,Z1505,Z1505⟩,(R u46 Z2465 46),Z3445⟩,⟨⟨Z780,(R (R Z5466 u91 91) u106 106),Z780,Z780⟩,⟨(R u4 Z1822 4),Z7059,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2725 53),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3823,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R Z5565 u109 109),Z887,Z887⟩,⟨Z1871,(R Z7125 u111 111),Z1871,Z1871⟩,(R u53 Z2755 53)⟩,⟨⟨Z248,(R (R (R Z4786 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1114,(R Z5686 u109 109),Z1114,Z1114⟩,⟨Z2071,Z7353,Z2071,Z2071⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z490 u106 106),(R (R (R Z4981 u32 32) u96 96) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1325,(R (R Z6670 u64 64) u128 128),Z1325,Z1325⟩,⟨Z2321,(R (R Z7722 u64 64) u128 128),Z2321,Z2321⟩,(R Z3206 u128 128)⟩,⟨⟨(R u46 Z665 46),Z5267,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1566,Z6886,Z1566,Z1566⟩,Z2602,Z3548⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3866,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R Z5602 u32 32) u96 96),Z940,Z940⟩,⟨Z1957,Z7173,Z1957,Z1957⟩,(R u117 Z2789 117)⟩,⟨⟨Z328,(R (R (R Z4829 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1160,(R Z5730 u109 109),Z1160,Z1160⟩,⟨Z2138,(R (R Z7433 u64 64) u128 128),Z2138,Z2138⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z548 4),(R Z5012 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,Z6738,Z1394,Z1394⟩,⟨(R u46 Z2364 46),(R (R (R Z7816 u64 64) u111 111) u128 128),(R u46 Z2364 46),(R u46 Z2364 46)⟩,Z3351⟩,⟨⟨Z713,(R (R Z5350 u32 32) u96 96),Z713,Z713⟩,⟨(R u1 Z1663 1),Z6936,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2667,Z3620⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4108,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z999 68),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1998,Z7220,Z1998,Z1998⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z361 68),(R Z4854 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1203 u32 32),(R Z5776 u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2210,(R (R Z7488 u64 64) u128 128),Z2210,Z2210⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z5115 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1472,Z6782,Z1472,Z1472⟩,Z2417,Z3413⟩,⟨⟨Z739,(R (R (R Z5434 u32 32) u91 91) u96 96),Z739,Z739⟩,⟨Z1782,(R (R Z7026 u64 64) u128 128),Z1782,Z1782⟩,Z2704,Z3696⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4676,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R (R Z5643 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2036,Z7295,Z2036,Z2036⟩,Z2895⟩,⟨⟨(R u65 Z421 65),(R Z4887 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5864,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2267,Z7661,Z2267,Z2267⟩,Z3092⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5195 u32 32) u96 96),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1510,Z6833,Z1510,Z1510⟩,(R (R (R Z2501 u110 110) u111 111) u128 128),Z3471⟩,⟨⟨(R Z784 u32 32),(R (R Z5483 u91 91) u109 109),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),Z7070,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2736 53),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,(R (R (R Z5590 u32 32) u96 96) u109 109),Z901,Z901⟩,⟨(R u117 Z1900 117),(R Z7134 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2759 53)⟩,⟨⟨(R Z275 u78 78),(R Z4797 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1119,Z5699,Z1119,Z1119⟩,⟨Z2079,(R Z7380 u111 111),Z2079,Z2079⟩,(R u121 Z2937 121)⟩,⟨⟨Z514,(R (R Z4988 u32 32) u96 96),Z514,Z514⟩,⟨Z1335,(R (R Z6710 u64 64) u128 128),Z1335,Z1335⟩,⟨(R u46 Z2352 46),(R (R Z7732 u64 64) u128 128),(R u46 Z2352 46),(R u46 Z2352 46)⟩,(R Z3232 u64 64)⟩,⟨⟨Z669,(R (R Z5319 u91 91) u109 109),Z669,Z669⟩,⟨Z1571,Z6907,Z1571,Z1571⟩,Z2610,Z3575⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z967 u91 91),(R (R (R Z5608 u32 32) u96 96) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1969,Z7186,Z1969,Z1969⟩,(R u53 Z2809 53)⟩,⟨⟨Z333,(R (R (R Z4833 u32 32) u78 78) u96 96),Z333,Z333⟩,⟨Z1172,(R (R Z5753 u106 106) u109 109),Z1172,Z1172⟩,⟨(R u46 Z2147 46),(R Z7450 u111 111),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u4 Z557 4),Z5028,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1435,Z6749,Z1435,Z1435⟩,⟨(R u46 Z2368 46),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u46 Z2368 46),(R u46 Z2368 46)⟩,Z3357⟩,⟨⟨Z718,(R (R Z5374 u106 106) u109 109),Z718,Z718⟩,⟨(R u65 Z1698 65),(R Z6943 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2673,Z3639⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4372 u32 32) u96 96),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,Z7242,Z2010,Z2010⟩,(R u117 Z2847 117)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4860 u78 78) u106 106) u109 109),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,(R Z5787 u106 106),Z1215,Z1215⟩,⟨Z2224,Z7567,Z2224,Z2224⟩,(R u121 Z3028 121)⟩,⟨⟨Z599,(R (R Z5120 u32 32) u96 96),Z599,Z599⟩,⟨Z1479,Z6791,Z1479,Z1479⟩,Z2423,Z3422⟩,⟨⟨Z748,(R (R (R Z5439 u32 32) u91 91) u96 96),Z748,Z748⟩,⟨Z1802,Z7037,Z1802,Z1802⟩,Z2710,Z3725⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4741 u78 78) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1064 117),(R (R Z5649 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2051,Z7299,Z2051,Z2051⟩,Z2904⟩,⟨⟨(R u65 Z428 65),(R Z4894 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z6166 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2275,(R (R Z7677 u64 64) u128 128),Z2275,Z2275⟩,(R Z3100 u128 128)⟩,⟨⟨Z653,(R (R Z5222 u32 32) u96 96),Z653,Z653⟩,⟨Z1520,(R Z6845 u111 111),Z1520,Z1520⟩,(R (R Z2506 u110 110) u128 128),Z3493⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5510 u32 32) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u4 Z1837 4),(R Z7079 u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2740 117),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3837,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z911,(R (R Z5594 u32 32) u96 96),Z911,Z911⟩,⟨(R u117 Z1913 117),Z7150,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2781 117)⟩,⟨⟨(R Z280 u78 78),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1126,(R Z5712 u106 106),Z1126,Z1126⟩,⟨Z2083,(R (R Z7397 u64 64) u128 128),Z2083,Z2083⟩,(R u121 Z2944 121)⟩,⟨⟨Z523,(R Z4992 u106 106),Z523,Z523⟩,⟨Z1339,Z6719,Z1339,Z1339⟩,⟨(R u46 Z2356 46),(R (R (R Z7795 u64 64) u111 111) u128 128),(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3237⟩,⟨⟨Z705,(R (R (R Z5342 u32 32) u96 96) u106 106),Z705,Z705⟩,⟨Z1595,(R (R Z6916 u64 64) u128 128),Z1595,Z1595⟩,Z2645,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3883,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1974 u110 110),Z7190,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1178,(R (R Z5762 u106 106) u109 109),Z1178,Z1178⟩,⟨Z2160,(R (R Z7460 u64 64) u128 128),Z2160,Z2160⟩,Z2999⟩,⟨⟨(R u4 Z564 4),(R Z5035 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1443 u91 91) u96 96),Z6767,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2404,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2404,Z2404⟩,Z3375⟩,⟨⟨Z722,(R Z5391 u109 109),Z722,Z722⟩,⟨Z1734,(R (R Z6981 u64 64) u128 128),Z1734,Z1734⟩,Z2693,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1015 68),(R (R Z5635 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2024 u111 111),(R (R Z7247 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z2878⟩,⟨⟨(R u68 Z378 68),(R (R Z4865 u78 78) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1229 u96 96),Z5815,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2238 u111 111),(R (R Z7596 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3052⟩,⟨⟨Z615,(R (R Z5124 u32 32) u96 96),Z615,Z615⟩,⟨Z1497,(R (R Z6817 u64 64) u128 128),Z1497,Z1497⟩,(R u46 Z2455 46),Z3428⟩,⟨⟨(R Z756 u111 111),(R (R Z5454 u91 91) u106 106),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1814,(R (R Z7052 u64 64) u128 128),Z1814,Z1814⟩,Z2716,Z3730⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4745 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1093,(R (R Z5664 u106 106) u109 109),Z1093,Z1093⟩,⟨Z2059,(R (R Z7306 u64 64) u128 128),Z2059,Z2059⟩,(R Z2909 u128 128)⟩,⟨⟨Z440,(R Z4901 u78 78),Z440,Z440⟩,⟨Z1300,(R (R Z6489 u64 64) u128 128),Z1300,Z1300⟩,⟨Z2287,(R (R Z7696 u64 64) u128 128),Z2287,Z2287⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z657,(R (R Z5238 u32 32) u96 96),Z657,Z657⟩,⟨Z1544,Z6857,Z1544,Z1544⟩,(R u121 (R u117 Z2544 117) 121),Z3505⟩,⟨⟨(R u1 Z814 1),(R (R Z5516 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),Z7089,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5530,Z864,Z864⟩,⟨(R u68 Z1862 68),Z7112,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2751 117)⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1108,(R Z5682 u109 109),Z1108,Z1108⟩,⟨Z2066,(R Z7350 u111 111),Z2066,Z2066⟩,(R u57 Z2927 57)⟩,⟨⟨Z464,(R (R Z4966 u32 32) u96 96),Z464,Z464⟩,⟨Z1316,(R (R Z6568 u64 64) u128 128),Z1316,Z1316⟩,⟨Z2293,Z7713,Z2293,Z2293⟩,Z3158⟩,⟨⟨(R u46 Z662 46),(R (R Z5244 u32 32) u96 96),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1553,(R (R (R Z6882 u64 64) u111 111) u128 128),Z1553,Z1553⟩,Z2581,Z3536⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R Z5599 u32 32) u96 96),Z917,Z917⟩,⟨(R u46 Z1939 46),(R (R Z7166 u64 64) u128 128),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2786 117)⟩,⟨⟨Z316,(R (R (R Z4826 u32 32) u78 78) u96 96),Z316,Z316⟩,⟨Z1151,Z5724,Z1151,Z1151⟩,⟨(R u121 Z2125 121),Z7424,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2949 57)⟩,⟨⟨(R Z543 u91 91),(R Z5002 u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,Z6734,Z1358,Z1358⟩,⟨(R u46 Z2361 46),Z7806,(R u46 Z2361 46),(R u46 Z2361 46)⟩,Z3331⟩,⟨⟨Z710,(R (R Z5347 u32 32) u96 96),Z710,Z710⟩,⟨(R Z1603 u96 96),(R Z6929 u111 111),(R Z1603 u96 96),(R Z1603 u96 96)⟩,Z2663,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,(R Z7199 u111 111),Z1984,Z1984⟩,(R u117 Z2834 117)⟩,⟨⟨(R u4 Z351 4),(R (R Z4849 u78 78) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1186,(R Z5773 u106 106),Z1186,Z1186⟩,⟨Z2196,(R (R Z7482 u64 64) u128 128),Z2196,Z2196⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5075 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1469,Z6779,Z1469,Z1469⟩,Z2414,Z3386⟩,⟨⟨Z734,(R (R (R Z5431 u32 32) u91 91) u96 96),Z734,Z734⟩,⟨(R Z1762 u106 106),(R (R Z7008 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2699,Z3690⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4457 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1032 53),(R (R Z5640 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R Z7290 u111 111),Z2030,Z2030⟩,(R Z2885 u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4880 u78 78) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5855,Z1235,Z1235⟩,⟨Z2245,(R Z7649 u111 111),Z2245,Z2245⟩,Z3076⟩,⟨⟨Z639,(R Z5165 u109 109),Z639,Z639⟩,⟨Z1506,(R Z6826 u111 111),Z1506,Z1506⟩,(R u46 Z2467 46),Z3446⟩,⟨⟨(R Z781 u32 32),(R (R Z5473 u91 91) u109 109),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u4 Z1825 4),Z7062,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2726 53),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z888,(R (R Z5587 u32 32) u96 96),Z888,Z888⟩,⟨(R u53 Z1874 53),Z7126,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u53 Z2756 53)⟩,⟨⟨Z249,(R Z4787 u78 78),Z249,Z249⟩,⟨Z1116,Z5687,Z1116,Z1116⟩,⟨Z2073,(R (R Z7361 u64 64) u128 128),Z2073,Z2073⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R (R Z4983 u32 32) u96 96) u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1326,(R (R Z6685 u64 64) u128 128),Z1326,Z1326⟩,⟨(R u46 Z2349 46),(R Z7724 u111 111),(R u46 Z2349 46),(R u46 Z2349 46)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z666,(R Z5268 u106 106),Z666,Z666⟩,⟨Z1567,Z6889,Z1567,Z1567⟩,Z2607,Z3563⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3868,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z950,(R (R Z5604 u32 32) u96 96),Z950,Z950⟩,⟨Z1962,Z7180,Z1962,Z1962⟩,Z2806⟩,⟨⟨Z329,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z329,Z329⟩,⟨Z1163,(R Z5731 u109 109),Z1163,Z1163⟩,⟨Z2140,Z7438,Z2140,Z2140⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z551 4),(R (R Z5013 u106 106) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1398,(R Z6745 u111 111),Z1398,Z1398⟩,⟨(R u46 Z2365 46),(R (R Z7817 u64 64) u128 128),(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3352⟩,⟨⟨Z714,(R (R Z5351 u32 32) u96 96),Z714,Z714⟩,⟨(R u65 Z1689 65),Z6937,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2668,Z3633⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4196 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1002 68),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2003,Z7227,Z2003,Z2003⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z365 68),(R Z4855 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1209,(R Z5779 u106 106),Z1209,Z1209⟩,⟨Z2215,(R (R Z7511 u64 64) u128 128),Z2215,Z2215⟩,(R u57 Z3014 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1473,Z6783,Z1473,Z1473⟩,Z2418,Z3415⟩,⟨⟨Z742,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z742,Z742⟩,⟨Z1787,(R Z7034 u111 111),Z1787,Z1787⟩,Z2705,Z3710⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2038,Z7296,Z2038,Z2038⟩,Z2897⟩,⟨⟨(R u65 Z422 65),(R Z4889 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),Z5866,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2268,Z7665,Z2268,Z2268⟩,Z3094⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R (R Z5209 u32 32) u91 91) u96 96),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1517,(R Z6836 u111 111),Z1517,Z1517⟩,(R (R (R Z2503 u110 110) u111 111) u128 128),Z3472⟩,⟨⟨Z791,(R (R Z5485 u91 91) u109 109),Z791,Z791⟩,⟨(R u4 Z1833 4),Z7071,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2737 117),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z903,(R (R Z5591 u32 32) u96 96),Z903,Z903⟩,⟨(R u117 Z1903 117),Z7135,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2760 53)⟩,⟨⟨(R Z276 u78 78),(R Z4798 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1122,Z5702,Z1122,Z1122⟩,⟨Z2080,(R (R Z7387 u64 64) u128 128),Z2080,Z2080⟩,(R u121 Z2938 121)⟩,⟨⟨Z515,(R (R Z4989 u32 32) u96 96),Z515,Z515⟩,⟨Z1336,Z6713,Z1336,Z1336⟩,⟨(R u46 Z2353 46),(R (R Z7753 u64 64) u128 128),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u46 Z670 46),(R (R Z5327 u32 32) u96 96),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1573,Z6909,Z1573,Z1573⟩,Z2623,Z3581⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3880,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z968 u91 91),(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1971 u110 110),(R (R Z7187 u64 64) u128 128),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2810 53)⟩,⟨⟨Z334,(R (R (R Z4834 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1175,(R Z5758 u106 106),Z1175,Z1175⟩,⟨(R u46 Z2149 46),Z7451,(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z560 4),(R Z5029 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1436,Z6757,Z1436,Z1436⟩,⟨(R u46 Z2370 46),(R (R Z7832 u64 64) u128 128),(R u46 Z2370 46),(R u46 Z2370 46)⟩,Z3359⟩,⟨⟨Z719,(R Z5378 u106 106),Z719,Z719⟩,⟨Z1712,Z6944,Z1712,Z1712⟩,Z2677,Z3641⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4421 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2013,Z7243,Z2013,Z2013⟩,(R u117 Z2848 117)⟩,⟨⟨(R u68 Z372 68),(R (R Z4861 u78 78) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1218,(R Z5793 u109 109),Z1218,Z1218⟩,⟨Z2225,Z7576,Z2225,Z2225⟩,(R u121 Z3036 121)⟩,⟨⟨Z602,(R (R Z5121 u32 32) u96 96),Z602,Z602⟩,⟨Z1481,(R (R Z6792 u64 64) u128 128),Z1481,Z1481⟩,Z2425,Z3424⟩,⟨⟨(R Z753 u111 111),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1803,Z7038,Z1803,Z1803⟩,Z2713,Z3726⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4742 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1067 117),(R (R Z5651 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,Z7301,Z2052,Z2052⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4895 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1282 u91 91),(R (R Z6398 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2276,(R (R Z7681 u64 64) u128 128),Z2276,Z2276⟩,(R Z3101 u128 128)⟩,⟨⟨Z654,(R (R Z5235 u32 32) u96 96),Z654,Z654⟩,⟨Z1531,Z6846,Z1531,Z1531⟩,(R u57 (R u53 Z2512 53) 57),Z3495⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5511 u32 32) u96 96) u106 106),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R u4 Z1838 4),Z7080,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2741 117),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3839,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z913,(R (R Z5595 u32 32) u96 96),Z913,Z913⟩,⟨(R Z1919 u109 109),(R (R Z7151 u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u117 Z2782 117)⟩,⟨⟨Z281,(R (R Z4811 u78 78) u91 91),Z281,Z281⟩,⟨Z1127,(R Z5714 u106 106),Z1127,Z1127⟩,⟨(R u57 Z2086 57),Z7405,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2945 121)⟩,⟨⟨Z526,(R Z4994 u109 109),Z526,Z526⟩,⟨Z1340,Z6725,Z1340,Z1340⟩,⟨(R u46 Z2357 46),Z7797,(R u46 Z2357 46),(R u46 Z2357 46)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z706,(R (R Z5343 u32 32) u96 96),Z706,Z706⟩,⟨Z1599,Z6917,Z1599,Z1599⟩,Z2649,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3884,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1975 u110 110),Z7191,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z341 4),(R Z4838 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1179,(R (R Z5763 u106 106) u109 109),Z1179,Z1179⟩,⟨Z2189,(R (R Z7467 u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z3000 57)⟩,⟨⟨(R u4 Z566 4),Z5042,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1444 u91 91),Z6769,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2407,(R (R Z7842 u64 64) u128 128),Z2407,Z2407⟩,Z3376⟩,⟨⟨Z723,(R Z5392 u109 109),Z723,Z723⟩,⟨Z1738,(R (R Z6991 u64 64) u128 128),Z1738,Z1738⟩,Z2694,Z3651⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1016 68),(R (R Z5636 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2025 u111 111),(R (R Z7256 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R Z4866 u78 78) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1230 u96 96),(R Z5821 u109 109),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2239,(R (R Z7622 u64 64) u128 128),Z2239,Z2239⟩,Z3072⟩,⟨⟨Z621,(R (R Z5126 u32 32) u96 96),Z621,Z621⟩,⟨Z1498,Z6818,Z1498,Z1498⟩,(R u46 Z2456 46),Z3430⟩,⟨⟨(R Z757 u111 111),(R (R Z5456 u91 91) u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1815,Z7053,Z1815,Z1815⟩,Z2717,Z3732⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4746 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1098,(R Z5665 u106 106),Z1098,Z1098⟩,⟨Z2061,(R (R Z7319 u64 64) u128 128),Z2061,Z2061⟩,(R Z2910 u128 128)⟩,⟨⟨Z456,(R (R Z4908 u32 32) u96 96),Z456,Z456⟩,⟨Z1302,(R (R Z6490 u64 64) u128 128),Z1302,Z1302⟩,⟨(R Z2289 u106 106),(R Z7702 u111 111),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z658,(R (R (R Z5239 u32 32) u96 96) u109 109),Z658,Z658⟩,⟨(R (R Z1547 u78 78) u96 96),Z6861,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u121 (R u117 Z2550 117) 121),Z3527⟩,⟨⟨(R u65 Z840 65),(R (R Z5517 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),(R (R Z7094 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2747 117),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3801,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,Z5541,Z882,Z882⟩,⟨(R u68 Z1863 68),(R (R Z7117 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2752 117)⟩,⟨⟨(R u65 Z219 65),(R Z4773 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1110,(R Z5683 u109 109),Z1110,Z1110⟩,⟨Z2067,Z7351,Z2067,Z2067⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z487 u78 78),(R Z4969 u106 106),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1317,(R (R Z6626 u64 64) u128 128),Z1317,Z1317⟩,⟨(R Z2294 u106 106),(R Z7715 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R Z3180 u64 64)⟩,⟨⟨Z663,(R (R Z5246 u32 32) u96 96),Z663,Z663⟩,⟨Z1564,(R (R Z6883 u64 64) u128 128),Z1564,Z1564⟩,Z2582,Z3538⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z935,(R (R (R Z5600 u32 32) u96 96) u109 109),Z935,Z935⟩,⟨(R u46 Z1942 46),(R (R (R Z7171 u64 64) u111 111) u128 128),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2787 117)⟩,⟨⟨Z322,(R (R (R Z4827 u32 32) u78 78) u96 96),Z322,Z322⟩,⟨Z1157,(R Z5728 u109 109),Z1157,Z1157⟩,⟨(R (R Z2131 u106 106) u109 109),Z7427,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z544 u91 91),(R Z5004 u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1363,Z6736,Z1363,Z1363⟩,⟨(R u46 Z2362 46),(R (R Z7807 u64 64) u128 128),(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3337⟩,⟨⟨Z711,(R (R Z5348 u32 32) u96 96),Z711,Z711⟩,⟨(R (R Z1604 u91 91) u96 96),(R (R Z6931 u64 64) u128 128),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,Z2665,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5622 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1986,Z7200,Z1986,Z1986⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z352 4),(R (R Z4851 u78 78) u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1195,(R Z5774 u106 106),Z1195,Z1195⟩,⟨Z2198,(R Z7486 u111 111),Z2198,Z2198⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1470,Z6780,Z1470,Z1470⟩,Z2415,Z3390⟩,⟨⟨Z736,(R (R (R Z5432 u32 32) u91 91) u96 96),Z736,Z736⟩,⟨(R Z1764 u106 106),(R (R Z7015 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2700,Z3691⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4461 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1038 53),(R (R Z5641 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2032,(R (R (R Z7291 u64 64) u111 111) u128 128),Z2032,Z2032⟩,Z2891⟩,⟨⟨(R u65 Z415 65),(R (R Z4881 u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5858,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,(R (R Z7651 u64 64) u128 128),Z2254,Z2254⟩,Z3086⟩,⟨⟨(R Z646 u78 78),(R Z5170 u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1507,Z6827,Z1507,Z1507⟩,(R u46 Z2469 46),Z3469⟩,⟨⟨(R Z782 u32 32),(R Z5478 u91 91),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u4 Z1827 4),(R Z7065 u111 111),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2729 53),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z890,(R (R (R Z5588 u32 32) u96 96) u106 106),Z890,Z890⟩,⟨(R u53 Z1879 53),(R (R Z7127 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2757 53)⟩,⟨⟨Z250,(R Z4790 u78 78),Z250,Z250⟩,⟨Z1117,Z5691,Z1117,Z1117⟩,⟨Z2077,(R Z7367 u111 111),Z2077,Z2077⟩,(R u121 Z2934 121)⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4984 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1330,(R (R Z6686 u64 64) u128 128),Z1330,Z1330⟩,⟨(R u46 Z2350 46),(R (R Z7726 u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u46 Z667 46),(R Z5288 u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1568,Z6901,Z1568,Z1568⟩,Z2608,Z3564⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3873,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z956,(R (R Z5605 u32 32) u96 96),Z956,Z956⟩,⟨Z1963,Z7181,Z1963,Z1963⟩,(R u53 Z2807 53)⟩,⟨⟨Z330,(R (R (R Z4831 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1165,Z5732,Z1165,Z1165⟩,⟨(R u46 Z2141 46),Z7442,(R u46 Z2141 46),(R u46 Z2141 46)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u4 Z554 4),(R Z5019 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1415 u32 32),Z6746,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u46 Z2366 46),Z7821,(R u46 Z2366 46),(R u46 Z2366 46)⟩,Z3353⟩,⟨⟨Z715,(R Z5355 u109 109),Z715,Z715⟩,⟨(R u65 Z1692 65),Z6938,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2671,Z3635⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4213 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,(R (R Z7237 u64 64) u128 128),Z2007,Z2007⟩,(R u117 Z2845 117)⟩,⟨⟨(R u68 Z366 68),(R Z4857 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1211,(R Z5780 u106 106),Z1211,Z1211⟩,⟨Z2217,Z7540,Z2217,Z2217⟩,(R u121 Z3026 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z5118 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1474,Z6787,Z1474,Z1474⟩,Z2419,Z3417⟩,⟨⟨Z743,(R (R (R Z5436 u32 32) u91 91) u96 96),Z743,Z743⟩,⟨Z1797,(R (R (R Z7035 u64 64) u111 111) u128 128),Z1797,Z1797⟩,Z2707,Z3719⟩⟩,⟨⟨⟨Z175,(R Z4739 u78 78),Z175,Z175⟩,⟨(R u117 Z1058 117),(R (R Z5646 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2040,Z7297,Z2040,Z2040⟩,Z2898⟩,⟨⟨(R u65 Z424 65),(R Z4890 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),Z5869,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2273,(R (R Z7666 u64 64) u128 128),Z2273,Z2273⟩,Z3098⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5212 u91 91) u106 106),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1518,Z6837,Z1518,Z1518⟩,(R (R (R Z2504 u110 110) u111 111) u128 128),Z3489⟩,⟨⟨Z793,(R (R Z5487 u91 91) u109 109),Z793,Z793⟩,⟨(R u4 Z1834 4),Z7072,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2738 117),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3833,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R (R Z5592 u32 32) u96 96),Z905,Z905⟩,⟨(R u117 Z1907 117),(R (R Z7136 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2763 53)⟩,⟨⟨Z277,(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),Z277,Z277⟩,⟨Z1124,(R Z5708 u106 106),Z1124,Z1124⟩,⟨Z2081,(R Z7395 u111 111),Z2081,Z2081⟩,(R u121 Z2942 121)⟩,⟨⟨Z517,(R (R Z4990 u32 32) u96 96),Z517,Z517⟩,⟨Z1337,Z6714,Z1337,Z1337⟩,⟨(R u46 Z2354 46),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u46 Z2354 46),(R u46 Z2354 46)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u46 Z671 46),(R (R Z5340 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1593,Z6910,Z1593,Z1593⟩,Z2634,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3881,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z969 u91 91),(R (R (R Z5610 u32 32) u96 96) u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1972 u110 110),Z7188,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4835 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1176,(R Z5760 u106 106),Z1176,Z1176⟩,⟨Z2151,(R (R Z7452 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z2979 121)⟩,⟨⟨(R u4 Z561 4),(R Z5032 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z6763 u64 64) u128 128),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u46 Z2371 46),(R (R Z7836 u64 64) u128 128),(R u46 Z2371 46),(R u46 Z2371 46)⟩,Z3372⟩,⟨⟨Z720,(R Z5381 u106 106),Z720,Z720⟩,⟨Z1724,(R (R Z6945 u64 64) u128 128),Z1724,Z1724⟩,Z2678,Z3644⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4428 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2016,(R Z7245 u111 111),Z2016,Z2016⟩,Z2859⟩,⟨⟨(R u68 Z373 68),(R (R Z4862 u78 78) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,(R Z5794 u109 109),Z1221,Z1221⟩,⟨(R Z2236 u111 111),(R (R Z7577 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 Z3037 121)⟩,⟨⟨Z603,(R (R Z5122 u32 32) u96 96),Z603,Z603⟩,⟨Z1495,Z6794,Z1495,Z1495⟩,Z2426,Z3425⟩,⟨⟨(R Z754 u111 111),(R (R (R Z5441 u32 32) u91 91) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1808,Z7042,Z1808,Z1808⟩,Z2714,Z3727⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4743 u78 78) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1069 117),(R Z5655 u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2054,(R Z7304 u111 111),Z2054,Z2054⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z431 65),(R Z4896 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R (R Z6446 u64 64) u128 128),Z1288,Z1288⟩,⟨Z2278,(R (R (R Z7686 u64 64) u111 111) u128 128),Z2278,Z2278⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z655,(R (R Z5236 u32 32) u96 96),Z655,Z655⟩,⟨Z1533,(R (R Z6847 u64 64) u128 128),Z1533,Z1533⟩,(R u57 (R u53 Z2518 53) 57),Z3501⟩,⟨⟨(R Z809 u96 96),(R (R (R Z5513 u32 32) u96 96) u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u68 Z1848 68),(R (R Z7081 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2742 117),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z914,(R (R Z5596 u32 32) u96 96),Z914,Z914⟩,⟨Z1924,(R (R Z7157 u64 64) u128 128),Z1924,Z1924⟩,(R u117 Z2783 117)⟩,⟨⟨Z302,(R (R (R Z4813 u32 32) u78 78) u96 96),Z302,Z302⟩,⟨Z1129,(R Z5715 u106 106),Z1129,Z1129⟩,⟨(R u57 Z2089 57),(R (R Z7410 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2946⟩,⟨⟨Z532,Z4997,Z532,Z532⟩,⟨Z1347,(R (R Z6730 u64 64) u128 128),Z1347,Z1347⟩,⟨(R u46 Z2358 46),Z7801,(R u46 Z2358 46),(R u46 Z2358 46)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z707,(R (R (R Z5344 u32 32) u96 96) u109 109),Z707,Z707⟩,⟨(R (R Z1600 u91 91) u96 96),Z6920,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,Z2659,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1976 u110 110),Z7192,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z345 4),(R (R Z4839 u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1180,(R (R Z5766 u106 106) u109 109),Z1180,Z1180⟩,⟨Z2190,Z7468,Z2190,Z2190⟩,(R u57 Z3001 57)⟩,⟨⟨(R u68 Z574 68),Z5044,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1445 u91 91) u96 96),(R Z6776 u111 111),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2409,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2409,Z2409⟩,Z3382⟩,⟨⟨Z725,(R Z5393 u109 109),Z725,Z725⟩,⟨Z1750,(R Z6998 u111 111),Z1750,Z1750⟩,Z2696,Z3683⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1018,(R (R Z5637 u32 32) u96 96),Z1018,Z1018⟩,⟨(R Z2027 u111 111),(R (R Z7264 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R Z2881 u64 64)⟩,⟨⟨Z384,(R (R Z4868 u78 78) u109 109),Z384,Z384⟩,⟨(R Z1232 u96 96),(R Z5829 u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2240 u111 111),(R Z7640 u111 111),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R Z3073 u64 64)⟩,⟨⟨Z622,(R (R Z5149 u106 106) u109 109),Z622,Z622⟩,⟨Z1499,Z6819,Z1499,Z1499⟩,(R u46 Z2458 46),Z3441⟩,⟨⟨Z758,(R Z5463 u91 91),Z758,Z758⟩,⟨Z1816,Z7056,Z1816,Z1816⟩,Z2718,Z3735⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z4748 u78 78),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1100,(R Z5670 u106 106),Z1100,Z1100⟩,⟨Z2062,Z7332,Z2062,Z2062⟩,(R Z2911 u128 128)⟩,⟨⟨Z459,(R (R Z4924 u32 32) u96 96),Z459,Z459⟩,⟨Z1310,(R (R Z6491 u64 64) u128 128),Z1310,Z1310⟩,⟨(R Z2290 u106 106),(R (R Z7704 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u46 Z659 46),(R (R Z5240 u32 32) u96 96),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z6862 u64 64) u128 128),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3528⟩,⟨⟨(R u65 Z845 65),(R (R Z5518 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R (R Z7106 u64 64) u128 128),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2748 117),Z3780⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19693 ok19693)
