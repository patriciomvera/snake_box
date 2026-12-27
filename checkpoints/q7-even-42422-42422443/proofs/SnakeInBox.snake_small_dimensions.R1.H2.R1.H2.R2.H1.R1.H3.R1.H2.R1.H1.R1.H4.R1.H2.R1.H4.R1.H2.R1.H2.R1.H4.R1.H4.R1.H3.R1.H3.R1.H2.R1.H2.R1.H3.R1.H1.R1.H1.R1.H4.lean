import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s16515 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117661569302606) (lf 155653) (lf 155653)) (lf 130304007577741) (lf 122610110881991) (lf 3342685)) (node (node (lf 9887652990688889487364) (lf 87970325725196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 12416516248) (lf 62129454243941) (lf 95666438012974)) (node (node (lf 3825410071) (lf 14764703764) (lf 3825410071) (lf 3825410071)) (lf 1441185969646010400) (lf 13577312605488242360368) (lf 918821190502891550)) (node (node (lf 88521290481808) (lf 118758396592166) (lf 88521290481808) (lf 88521290481808)) (lf 114912724082829) (lf 3326229) (lf 8321941556))) (node (node (node (lf 1335443) (lf 126458467762266) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 14967087323) (lf 3457393)) (node (node (lf 7600842271574581174406) (lf 720654007852498958) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4094124077) (lf 893003) (lf 8926396470)) (node (node (lf 1794207) (lf 8191246163922941165590) (lf 1794207) (lf 1794207)) (lf 98531217821735768226848774) (lf 7986798647) (lf 9371909846634584522782)) (node (node (lf 88859811120685952419553286) (lf 8560145030894435418160) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 52232238784583) (lf 3162407) (lf 17046683700))) (node (node (node (lf 1237127) (lf 1015928) (lf 1237127) (lf 1237127)) (lf 7583703087) (lf 69825364451359) (lf 3441021)) (node (node (lf 14026940559) (lf 91268994875406) (lf 14026940559) (lf 14026940559)) (lf 4228309023) (lf 1941613) (lf 981897977524863054)) (node (node (lf 18144022421519) (lf 8560118000500578123808) (lf 18144022421519) (lf 18144022421519)) (lf 5973352521) (lf 14093884496544902529086) (lf 94566321913900)) (node (node (lf 11342766245) (lf 7674728341350577111096) (lf 11342766245) (lf 11342766245)) (lf 8781650092566125297862) (lf 3473723) (lf 14362001462))) (node (node (node (lf 1384593) (lf 7674485122781442850828) (lf 1384593) (lf 1384593)) (lf 33538661720085) (lf 827491) (lf 10603446279)) (node (node (lf 30238650343447) (lf 828744798566531092) (lf 30238650343447) (lf 30238650343447)) (lf 140200551768223) (lf 7449927759) (lf 1015815)) (node (node (lf 105014166282383) (lf 6936768495413189017636) (lf 105014166282383) (lf 105014166282383)) (lf 6107553867) (lf 3211529) (lf 95665833558062)) (node (node (lf 12550774955) (lf 122058542137406) (lf 12550774955) (lf 12550774955)) (lf 114912791199888) (lf 3457357) (lf 12483067962)))) (node (node (node (node (lf 286739) (lf 9371927887421373104206) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 122060287959190) (lf 3391845)) (node (node (lf 7527046280383705464964) (lf 96766418878476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12416516248) (lf 66528037642341) (lf 1089588)) (node (node (lf 5972893717) (lf 6789122477532624715798) (lf 5972893717) (lf 5972893717)) (lf 13356277955) (lf 974899) (lf 837756400431480862)) (node (node (lf 93469629776035) (lf 8560118009296671146032) (lf 93469629776035) (lf 93469629776035)) (lf 114912724033677) (lf 3277079) (lf 1144016568389681204))) (node (node (node (lf 106501) (lf 139652607492186) (lf 106501) (lf 106501)) (lf 96218744414351) (lf 68725718605901) (lf 3424627)) (node (node (lf 2214731791) (lf 9529622542) (lf 2214731791) (lf 2214731791)) (lf 4094074925) (lf 909355) (lf 9060679734)) (node (node (lf 12550660243) (lf 120956346138646) (lf 12550660243) (lf 12550660243)) (lf 7896134315035445444742) (lf 1693419988264484920) (lf 10604118046)) (node (node (lf 1035920284480454790) (lf 108863462883376) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 100949364581849158054887438) (lf 3457327) (lf 8322482228))) (node (node (node (lf 598041) (lf 8322416740) (lf 598041) (lf 598041)) (lf 97318524526761) (lf 69825364353055) (lf 3359103)) (node (node (lf 11879587985) (lf 8191183109130111352846) (lf 11879587985) (lf 11879587985)) (lf 8523341855) (lf 7584194605) (lf 14362402902)) (node (node (lf 52229017165839) (lf 104464342564896) (lf 52229017165839) (lf 52229017165839)) (lf 14027399367) (lf 140203773386943) (lf 117659287601196)) (node (node (lf 11879653541) (lf 114361557975096) (lf 11879653541) (lf 11879653541)) (lf 8781650092566125265038) (lf 3375425) (lf 119855089664054))) (node (node (node (lf 1646761) (lf 738667307118788620) (lf 1646761) (lf 1646761)) (lf 34638441930775) (lf 13134568226422340206628) (lf 783720902222528556)) (node (node (lf 84023517438318590189256710) (lf 936836688792256532) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1144019321196232862) (lf 7449731119) (lf 8926396516)) (node (node (lf 12819095703) (lf 104464611000356) (lf 12819095703) (lf 12819095703)) (lf 13893198019) (lf 3195149) (lf 8043744282121173909550)) (node (node (lf 1417261) (lf 127556503011396) (lf 1417261) (lf 1417261)) (lf 6107586627) (lf 3260753) (lf 12483264570)))) (node (node (node (node (lf 1204357) (lf 13825441870) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 1549287205854838808) (lf 3539303)) (node (node (lf 81604190059559036492267526) (lf 104463000387596) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 11585104751533025091626) (lf 15638249640) (lf 8926396468)) (node (node (lf 12416393367) (lf 6789194535126662774806) (lf 12416393367) (lf 12416393367)) (lf 11953832472922519257092) (lf 13651140118577370775602) (lf 7896134291938117009438)) (node (node (lf 88255274378863047984037892) (lf 7305757426680649449520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 130305886822541) (lf 3178785) (lf 113258019799092))) (node (node (node (lf 1155205) (lf 1015908) (lf 1155205) (lf 1155205)) (lf 7010555477762724118670) (lf 14832853197) (lf 3424633)) (node (node (lf 3288473613) (lf 82472901722126) (lf 3288473613) (lf 3288473613)) (lf 12685107373) (lf 109412288176133264657432618) (lf 102263507779642)) (node (node (lf 1548449) (lf 91270202834976) (lf 1548449) (lf 1548449)) (lf 1646665) (lf 1040507) (lf 1035914782559731742)) (node (node (lf 3825541159) (lf 122057602613296) (lf 3825541159) (lf 3825541159)) (lf 114912858267791) (lf 3473717) (lf 12482723894))) (node (node (node (lf 1253511) (lf 8322482288) (lf 1253511) (lf 1253511)) (lf 97318457409680) (lf 140202699612319) (lf 3473791)) (node (node (lf 1543675923) (lf 107761669537806) (lf 1543675923) (lf 1543675923)) (lf 34638576082975) (lf 8389500973) (lf 119855828107354)) (node (node (lf 52231030431767) (lf 8560226086891635212320) (lf 52231030431767) (lf 52231030431767)) (lf 14564270277) (lf 140203706269886) (lf 11543740460)) (node (node (lf 15637815465) (lf 127555697705016) (lf 15637815465) (lf 15637815465)) (lf 62127843434569) (lf 3547567) (lf 1015862))) (node (node (node (lf 2885787659) (lf 9395404812) (lf 2885787659) (lf 2885787659)) (lf 93696104730989123407855638) (lf 128108608413863) (lf 94566926385196)) (node (node (lf 118208171532435) (lf 828759092217905172) (lf 118208171532435) (lf 118208171532435)) (lf 4228325425) (lf 17114718415) (lf 8926494840)) (node (node (lf 14966841503) (lf 6936768496512700645414) (lf 14966841503) (lf 14966841503)) (lf 1679437) (lf 3211535) (lf 981880383795314734)) (node (node (lf 33538393350157) (lf 127556637229126) (lf 33538393350157) (lf 33538393350157)) (lf 1777861) (lf 3277145) (lf 117661435084876)))) (node (node (node (node (lf 1335431) (lf 14362214486) (lf 1335431) (lf 1335431)) (lf 91277957943850287122169870) (lf 104576584825608357357961290) (lf 3285391)) (node (node (lf 113811198828687) (lf 120955675049996) (lf 113811198828687) (lf 113811198828687)) (lf 12819325099) (lf 15638003880) (lf 8926494772)) (node (node (lf 14564139161) (lf 8117396137233185439766) (lf 14564139161) (lf 14564139161)) (lf 47834058006599) (lf 8523800679) (lf 9371873817837565493278)) (node (node (lf 56628540203047) (lf 8191201142220318539824) (lf 56628540203047) (lf 56628540203047)) (lf 8707854109071898132620) (lf 3178789) (lf 819252))) (node (node (node (lf 188423) (lf 139653412798566) (lf 188423) (lf 188423)) (lf 8781505959783715618958) (lf 69825364451415) (lf 3219847)) (node (node (lf 5436219409) (lf 87970459942926) (lf 5436219409) (lf 5436219409)) (lf 4228341807) (lf 1958091) (lf 981896878013235276)) (node (node (lf 1810621) (lf 7674638256163890004000) (lf 1810621) (lf 1810621)) (lf 7047028807) (lf 1711436586065690684) (lf 95669054717996)) (node (node (lf 7046766629) (lf 103366441533496) (lf 7046766629) (lf 7046766629)) (lf 122609439694991) (lf 3522871) (lf 13825065014))) (node (node (node (lf 1253509) (lf 936853182742134846) (lf 1253509) (lf 1253509)) (lf 3959857203) (lf 140202699514015) (lf 837756401035460638)) (node (node (lf 1243006692703223812) (lf 120955809267726) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 69823216607263) (lf 8523751535) (lf 1089648)) (node (node (lf 10805829775) (lf 127554087092256) (lf 10805829775) (lf 10805829775)) (lf 15638143177) (lf 3514795) (lf 11677368366)) (node (node (lf 3959791659) (lf 127555966140476) (lf 3959791659) (lf 3959791659)) (lf 12396716465226405969936) (lf 3162439) (lf 113262180548666))) (node (node (node (lf 1155211) (lf 6051252709085342334988) (lf 1155211) (lf 1155211)) (lf 8120639543) (lf 1071984270166769830) (lf 963865986829303854)) (node (node (lf 963857191877664902) (lf 1044936275599491092) (lf 963857191877664902) (lf 963857191877664902)) (lf 4094107681) (lf 62129454063665) (lf 95668115193886)) (node (node (lf 2214846489) (lf 101166210285606) (lf 2214846489) (lf 2214846489)) (lf 51132458639373) (lf 3195157) (lf 11677958190)) (node (node (lf 95119232770189) (lf 127557845188696) (lf 95119232770189) (lf 95119232770189)) (lf 52232775721031) (lf 3440987) (lf 13691224140))))) (node (node (node (node (node (lf 155659) (lf 9371909873022863589454) (lf 155659) (lf 155659)) (lf 103915460010125) (lf 122610110881943) (lf 3318163)) (node (node (lf 9887797105876965343236) (lf 90169349013516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1515688) (lf 66527500755045) (lf 95666572230702)) (node (node (lf 5972893719) (lf 14898937876) (lf 5972893719) (lf 5972893719)) (lf 1441184869865881632) (lf 13577312604388730732592) (lf 10603642910)) (node (node (lf 2617548835) (lf 127554489745446) (lf 2617548835) (lf 2617548835)) (lf 112713566560397) (lf 3162391) (lf 139646432886836))) (node (node (node (lf 1597587) (lf 14630649946) (lf 1597587) (lf 1597587)) (lf 105015240155279) (lf 14967070923) (lf 3482023)) (node (node (lf 7600842271574514024582) (lf 747675606019375118) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8389107771) (lf 892971) (lf 9060614198)) (node (node (lf 1532051) (lf 108861718052886) (lf 1532051) (lf 1532051)) (lf 118211393151171) (lf 7986667575) (lf 119857371365406)) (node (node (lf 88859811120685952352403462) (lf 104465416306736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 44535523106831) (lf 3227943) (lf 126450683117620))) (node (node (node (lf 1368199) (lf 17046683768) (lf 1368199) (lf 1368199)) (lf 7583703085) (lf 69825364418639) (lf 3473789)) (node (node (lf 10805715085) (lf 6936768483318561112078) (lf 10805715085) (lf 10805715085)) (lf 8523341879) (lf 7584194661) (lf 13825515598)) (node (node (lf 34636831121431) (lf 101165807632416) (lf 34636831121431) (lf 34636831121431)) (lf 7047094345) (lf 14093884496544902398014) (lf 11543167020)) (node (node (lf 11879653543) (lf 8191246182614638837816) (lf 11879653543) (lf 11879653543)) (lf 8191291231262545068174) (lf 3506491) (lf 14630469686))) (node (node (node (lf 1646737) (lf 78074720927756) (lf 1646737) (lf 1646737)) (lf 11363464596172608782372) (lf 843875) (lf 10604306462)) (node (node (lf 30238650327059) (lf 990874387567788052) (lf 30238650327059) (lf 30238650327059)) (lf 105015844126878) (lf 7449927727) (lf 1106044)) (node (node (lf 122606352326799) (lf 96768029491236) (lf 122606352326799) (lf 122606352326799)) (lf 6107521091) (lf 3227913) (lf 102266258800686)) (node (node (lf 11745452195) (lf 127556100358206) (lf 11745452195) (lf 11745452195)) (lf 114912791167120) (lf 3457359) (lf 126456320278586)))) (node (node (node (node (lf 548899) (lf 126457662455886) (lf 548899) (lf 548899)) (lf 8707655931444491223180) (lf 999917878962077846) (lf 3424613)) (node (node (lf 1171471) (lf 8191183108030599725068) (lf 1171471) (lf 1171471)) (lf 1531963) (lf 62129454227529) (lf 425991)) (node (node (lf 3825475609) (lf 87970996813846) (lf 3825475609) (lf 3825475609)) (lf 13624729795) (lf 811091) (lf 112160789856286)) (node (node (lf 1351717) (lf 101166881374256) (lf 1351717) (lf 1351717)) (lf 121510062301325) (lf 3293463) (lf 13690830900))) (node (node (node (lf 172037) (lf 15435874404) (lf 172037) (lf 172037)) (lf 105015105904783) (lf 191321265094732) (lf 3539315)) (node (node (lf 3288473615) (lf 6051207674188580175886) (lf 3288473615) (lf 3288473615)) (lf 8389107765) (lf 811083) (lf 8926494774)) (node (node (lf 12550660235) (lf 122055857782806) (lf 12550660235) (lf 12550660235)) (lf 8486430125394151096454) (lf 1693419988264353848) (lf 10604183582)) (node (node (lf 1384489) (lf 114361021104176) (lf 1384489) (lf 1384489)) (lf 100949364644900102929465358) (lf 3522863) (lf 139646433460276))) (node (node (node (lf 598057) (lf 8322482276) (lf 598057) (lf 598057)) (lf 97318524526737) (lf 122610245099727) (lf 3383707)) (node (node (lf 14027071633) (lf 101164599672846) (lf 14027071633) (lf 14027071633)) (lf 34638576148527) (lf 8389501029) (lf 117656804786262)) (node (node (lf 52231030448159) (lf 8191246169420499304480) (lf 52231030448159) (lf 52231030448159)) (lf 14564270279) (lf 17114710238) (lf 981879284283686956)) (node (node (lf 12416524453) (lf 118759604551736) (lf 12416524453) (lf 12416524453)) (lf 8781650092016033906830) (lf 3408193) (lf 819254))) (node (node (node (lf 7379454317793767374980) (lf 747674506507747340) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 31339772698647) (lf 1892455) (lf 94567060111404)) (node (node (lf 84023517546404981246148614) (lf 990879885126008852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 4228358201) (lf 17114718439) (lf 126452897808486)) (node (node (lf 14966579351) (lf 114360215797796) (lf 14966579351) (lf 14966579351)) (lf 14698537163) (lf 3244301) (lf 117659421818926)) (node (node (lf 33538124898317) (lf 114362497499206) (lf 33538124898317) (lf 33538124898317)) (lf 6107586579) (lf 3178841) (lf 139650460008506)))) (node (node (node (node (lf 1335429) (lf 139651802185806) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 14564384969) (lf 3359083)) (node (node (lf 81605370651179753903570950) (lf 107761535320076) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 11585104750433446281258) (lf 128108541313192) (lf 9060614196)) (node (node (lf 14563877015) (lf 6936768487716607623190) (lf 14563877015) (lf 14563877015)) (lf 97926681079912863791333380) (lf 8523817079) (lf 8043708244528061857822)) (node (node (lf 774711505958748292) (lf 7674692308155511570480) (lf 774711505958748292) (lf 774711505958748292)) (lf 8707854109071898132676) (lf 3211553) (lf 14362001460))) (node (node (node (lf 1351813) (lf 17046683748) (lf 1351813) (lf 1351813)) (lf 8781505959783715651750) (lf 1810637) (lf 3449251)) (node (node (lf 5435957261) (lf 6493974567954688507918) (lf 5435957261) (lf 5435957261)) (lf 12685099180) (lf 1958125) (lf 102263641997370)) (node (node (lf 1810593) (lf 6789194540624220913696) (lf 1810593) (lf 1810593)) (lf 4899528773) (lf 1007707) (lf 86869472477214)) (node (node (lf 7046766631) (lf 127555160834096) (lf 7046766631) (lf 7046766631)) (lf 122609573945487) (lf 3408183) (lf 102262903357494))) (node (node (node (lf 1384583) (lf 11811971120) (lf 1384583) (lf 1384583)) (lf 97318457376912) (lf 140202699579599) (lf 3506559)) (node (node (lf 5570207763) (lf 108861181181966) (lf 5570207763) (lf 5570207763)) (lf 69823216705583) (lf 15906480301) (lf 1089636)) (node (node (lf 52231030431759) (lf 114359947362336) (lf 52231030431759) (lf 52231030431759)) (lf 15638012101) (lf 140203706269886) (lf 139649520484396)) (node (node (lf 15637881001) (lf 7674701321951836094524) (lf 15637881001) (lf 15637881001)) (lf 62127843434513) (lf 3195205) (lf 17046683702))) (node (node (node (lf 5033271307) (lf 6051207673089068548108) (lf 5033271307) (lf 5033271307)) (lf 1515577) (lf 131407143297191) (lf 94567060602924)) (node (node (lf 711652314142883974) (lf 846773490995822612) (lf 711652314142883974) (lf 711652314142883974)) (lf 4228325409) (lf 17114718383) (lf 6862963501421172195358)) (node (node (lf 122606218043535) (lf 8560081975002093977638) (lf 122606218043535) (lf 122606218043535)) (lf 51132727140421) (lf 3244303) (lf 126455514972206)) (node (node (lf 33538124849165) (lf 120960238452816) (lf 33538124849165) (lf 33538124849165)) (lf 14765719748) (lf 3342681) (lf 119860458373196)))) (node (node (node (node (lf 1204363) (lf 14362280022) (lf 1204363) (lf 1204363)) (lf 91277957943849737030778894) (lf 12765696389844770185290) (lf 3375473)) (node (node (lf 6420178585566483398790) (lf 122055186694156) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 104466222637226) (lf 909421) (lf 1089590)) (node (node (lf 1302675) (lf 101165136543766) (lf 1302675) (lf 1302675)) (lf 56630687948871) (lf 8523800663) (lf 8043744273325080887326)) (node (node (lf 88858040197222780681601030) (lf 8560136023695180660784) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8707854107422429315212) (lf 3195173) (lf 917556))) (node (node (node (lf 319495) (lf 983152) (lf 319495) (lf 319495)) (lf 8781505959233624260750) (lf 52232909938719) (lf 3375485)) (node (node (lf 9731956877) (lf 90169483231246) (lf 9731956877) (lf 9731956877)) (lf 4228341791) (lf 1958059) (lf 13691314252)) (node (node (lf 14832377997) (lf 8191147090228696973344) (lf 14832377997) (lf 14832377997)) (lf 5436416069) (lf 1711436586065559612) (lf 783720901484331052)) (node (node (lf 3825606697) (lf 7674701319752812838968) (lf 3825606697) (lf 3825606697)) (lf 131406606491847) (lf 3359035) (lf 113258019799094))) (node (node (node (lf 1384581) (lf 13959454800) (lf 1384581) (lf 1384581)) (lf 3959873587) (lf 1004422578034032798) (lf 927828393717252126)) (node (node (lf 10182836929063844724740) (lf 122055320911886) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 105015911243935) (lf 7584211023) (lf 917511)) (node (node (lf 12819112095) (lf 8560036937906308562980) (lf 12819112095) (lf 12819112095)) (lf 1663051) (lf 3547567) (lf 1035923578652360750)) (node (node (lf 3959808043) (lf 108864402407486) (lf 3959808043) (lf 3959808043)) (lf 114912791199944) (lf 3211591) (lf 117660227125306))) (node (node (node (lf 1171595) (lf 6493974566855176880140) (lf 1171595) (lf 1171595)) (lf 3825639465) (lf 127558852591782) (lf 11678031918)) (node (node (lf 963857191810515078) (lf 12348489748) (lf 963857191810515078) (lf 963857191810515078)) (lf 4094042145) (lf 13577312605488510992464) (lf 918821190502875166)) (node (node (lf 2214846481) (lf 104464745218086) (lf 2214846481) (lf 2214846481)) (lf 100344827939109294114947140) (lf 3227925) (lf 139649654702126)) (node (node (lf 103915728511141) (lf 127558113624156) (lf 103915728511141) (lf 103915728511141)) (lf 52232775720983) (lf 3473755) (lf 139651667968076))))) (node (node (node (node (node (lf 286731) (lf 119860592590926) (lf 286731) (lf 286731)) (lf 130303739076749) (lf 119311441649815) (lf 3514795)) (node (node (lf 9887797121270329483268) (lf 6936768482219049484300) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1515672) (lf 66528037642343) (lf 8925921332)) (node (node (lf 2214797333) (lf 15570108436) (lf 2214797333) (lf 2214797333)) (lf 1597507) (lf 974947) (lf 102265185058846)) (node (node (lf 2886000675) (lf 6936804530807277813808) (lf 2886000675) (lf 2886000675)) (lf 121510062301381) (lf 3211543) (lf 12482723892))) (node (node (node (lf 1597603) (lf 14630715482) (lf 1597603) (lf 1597603)) (lf 131404458762415) (lf 122060556427466) (lf 3359091)) (node (node (lf 1187857) (lf 828740400520003598) (lf 1187857) (lf 1187857)) (lf 33539064504365) (lf 909411) (lf 8926462006)) (node (node (lf 1532043) (lf 8191291199919214952470) (lf 1532043) (lf 1532043)) (lf 127008023044291) (lf 66527500640313) (lf 9371927861033094037534)) (node (node (lf 127005338427555) (lf 7674728336952530599984) (lf 127005338427555) (lf 127005338427555)) (lf 52232238784527) (lf 3309863) (lf 7517012020))) (node (node (node (lf 1630343) (lf 17046683772) (lf 1630343) (lf 1630343)) (lf 7583703081) (lf 52232641437727) (lf 3506557)) (node (node (lf 11879456909) (lf 7674638246268285353998) (lf 11879456909) (lf 11879456909)) (lf 4228243487) (lf 8389533805) (lf 13825531982)) (node (node (lf 52229017165847) (lf 103364830920736) (lf 52229017165847) (lf 52229017165847)) (lf 7047159881) (lf 14093884496544365527102) (lf 102266124582956)) (node (node (lf 12416524455) (lf 8191291218610912624696) (lf 12416524455) (lf 12416524455)) (lf 8781587041621250719886) (lf 3522875) (lf 1035947767908483126))) (node (node (node (lf 1384601) (lf 675616911396077580) (lf 1384601) (lf 1384601)) (lf 11363464596172608782356) (lf 57731139018789) (lf 86870479208478)) (node (node (lf 47832447049751) (lf 999881586956746772) (lf 47832447049751) (lf 47832447049751)) (lf 139650796044462) (lf 8523735119) (lf 17046741118)) (node (node (lf 122608365609119) (lf 7010591500505180471332) (lf 122608365609119) (lf 122608365609119)) (lf 13893214411) (lf 3260681) (lf 112161863598126)) (node (node (lf 12550791339) (lf 114362363281476) (lf 12550791339) (lf 12550791339)) (lf 114912656949392) (lf 3211601) (lf 12483166266)))) (node (node (node (node (lf 77978150488493595035746308) (lf 13825343566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8707709976289488486540) (lf 122060220711062) (lf 3457381)) (node (node (lf 43432789794827) (lf 101164465455116) (lf 43432789794827) (lf 43432789794827)) (lf 94905178124558541550665770) (lf 66528037642281) (lf 1105972)) (node (node (lf 5972959257) (lf 8117306065240637866006) (lf 5972959257) (lf 5972959257)) (lf 111063963566275) (lf 811059) (lf 918821193455861790)) (node (node (lf 55528894341157) (lf 7010609521500759752752) (lf 55528894341157) (lf 55528894341157)) (lf 130306155323533) (lf 3326231) (lf 13825065012))) (node (node (node (lf 303109) (lf 917604) (lf 303109) (lf 303109)) (lf 105015105872015) (lf 14832853197) (lf 3252619)) (node (node (lf 5435957263) (lf 6789077437138304417806) (lf 5435957263) (lf 5435957263)) (lf 8389107757) (lf 811051) (lf 12483338298)) (node (node (lf 981886983952547978) (lf 127553416003606) (lf 981886983952547978) (lf 981886983952547978)) (lf 8486466154191170060422) (lf 1693419987324829752) (lf 10604216350)) (node (node (lf 2751782949) (lf 118759067680816) (lf 2751782949) (lf 2751782949)) (lf 114912858300559) (lf 3375413) (lf 918836583665713206))) (node (node (node (lf 79791760605869320014184452) (lf 126452159610982) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 797232803100295312) (lf 140202699612375) (lf 3408255)) (node (node (lf 14027202705) (lf 103363622961166) (lf 14027202705) (lf 14027202705)) (lf 34638576148511) (lf 7315693613) (lf 14630821978)) (node (node (lf 34636696838159) (lf 108862389141536) (lf 34636696838159) (lf 34636696838159)) (lf 15638012103) (lf 17114710206) (lf 11543642156)) (node (node (lf 15637749925) (lf 120958627840056) (lf 15637749925) (lf 15637749925)) (lf 1712209) (lf 3473729) (lf 917558))) (node (node (node (lf 1138699) (lf 828739301008375820) (lf 1138699) (lf 1138699)) (lf 34638307581975) (lf 57731273252903) (lf 927836090298646572)) (node (node (lf 84023517546408279848181766) (lf 999887084514967572) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 4228358193) (lf 16040911055) (lf 126452897874022)) (node (node (lf 12819095695) (lf 127554355527716) (lf 12819095695) (lf 12819095695)) (lf 13893197963) (lf 3260685) (lf 119858445107246)) (node (node (lf 33538393350181) (lf 118760544075846) (lf 33538393350181) (lf 33538393350181)) (lf 14832836805) (lf 3211609) (lf 1144016568390221882)))) (node (node (node (node (lf 1138823) (lf 119861129461846) (lf 1138823) (lf 1138823)) (lf 34637770711055) (lf 14564384921) (lf 3391851)) (node (node (lf 81605370723245044590043142) (lf 108861046964236) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (lf 11585104751532957909034) (lf 128108541313192) (lf 8926462004)) (node (node (lf 12416458905) (lf 96767089967126) (lf 12416458905) (lf 12416458905)) (lf 918844288368394372) (lf 8121147479) (lf 113260301500446)) (node (node (lf 92370051022980) (lf 7969840213335401267248) (lf 92370051022980) (lf 92370051022980)) (lf 8117504253868195217548) (lf 3244321) (lf 14630469684))) (node (node (node (lf 1613957) (lf 15436021862) (lf 1613957) (lf 1613957)) (lf 8781442908838841073806) (lf 1826911) (lf 3473785)) (node (node (lf 3288604689) (lf 7674566188674247294990) (lf 3288604689) (lf 3288604689)) (lf 1564735) (lf 1941707) (lf 102263642095674)) (node (node (lf 1548429) (lf 6936768493214165762080) (lf 1548429) (lf 1548429)) (lf 5436416071) (lf 1007675) (lf 1035914783767707678)) (node (node (lf 3288670245) (lf 7674692312553558081592) (lf 3288670245) (lf 3288670245)) (lf 131405666967695) (lf 3424567) (lf 13690830902))) (node (node (node (lf 1646727) (lf 11812167728) (lf 1646727) (lf 1646727)) (lf 97318323159184) (lf 122609976598687) (lf 3539327)) (node (node (lf 1237139) (lf 114358739402766) (lf 1237139) (lf 1237139)) (lf 69823216705567) (lf 1957999) (lf 1106020)) (node (node (lf 10551960982613777367054) (lf 120957017227296) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 14564335817) (lf 3260675) (lf 94566322405420)) (node (node (lf 1400875) (lf 104466221613116) (lf 1400875) (lf 1400875)) (lf 62127843418185) (lf 3260741) (lf 8322482230))) (node (node (node (lf 2885804043) (lf 6789077436038792790028) (lf 2885804043) (lf 2885804043)) (lf 3825655861) (lf 130857454854342) (lf 95666571755566)) (node (node (lf 7895918115861830975622) (lf 11811553300) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4228259873) (lf 16040714415) (lf 94568603549726)) (node (node (lf 8191210140627843072142) (lf 96768163708966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 44535388872717) (lf 3260687) (lf 11677859886)) (node (node (lf 103915728511147) (lf 122059750096976) (lf 103915728511147) (lf 103915728511147)) (lf 1761367) (lf 3359067) (lf 126457528238156)))) (node (node (node (node (lf 1335435) (lf 14362312790) (lf 1335435) (lf 1335435)) (lf 97318524510351) (lf 12765696388745191374922) (lf 3408241)) (node (node (lf 7600770206283894702214) (lf 127552744914956) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 1548349) (lf 893027) (lf 1105974)) (node (node (lf 1302667) (lf 103364159832086) (lf 1302667) (lf 1302667)) (lf 98530627489893313900199942) (lf 8523800631) (lf 117658348077086)) (node (node (lf 88859811084653856798556166) (lf 103365904662576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8707854109071898083468) (lf 3260709) (lf 983092))) (node (node (node (lf 581639) (lf 1015920) (lf 581639) (lf 581639)) (lf 1450033) (lf 69825364451407) (lf 3391869)) (node (node (lf 10805715087) (lf 7305658328797149446158) (lf 10805715087) (lf 10805715087)) (lf 8523341883) (lf 1663147) (lf 112159112429644)) (node (node (lf 120958896832652) (lf 96767761055776) (lf 120958896832652) (lf 120958896832652)) (lf 5973286981) (lf 14020088513050138345532) (lf 837764092583641132)) (node (node (lf 7046832169) (lf 8560145035292481929272) (lf 7046832169) (lf 7046832169)) (lf 122609439662223) (lf 3391803) (lf 1144027563506122806))) (node (node (node (lf 1646725) (lf 5903597691702104670220) (lf 1646725) (lf 1646725)) (lf 33538930286613) (lf 1144036915530088606) (lf 981871589245796382)) (node (node (lf 1243022086067363844) (lf 127552879132686) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 140200551866543) (lf 7584210991) (lf 1106032)) (node (node (lf 14966595743) (lf 91270471270436) (lf 14966595743) (lf 14966595743)) (lf 5302231115) (lf 3383707) (lf 981880382318624814)) (node (node (lf 90067113590792198824411146) (lf 114361960628286) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 941365585509941392) (lf 3227975) (lf 119859250413626))) (node (node (node (lf 11476787339) (lf 6789122472035066576908) (lf 11476787339) (lf 11476787339)) (lf 8120639541) (lf 130857387475110) (lf 11678048302)) (node (node (lf 1677910037) (lf 12751192084) (lf 1677910037) (lf 1677910037)) (lf 3825606689) (lf 13577312605488510992432) (lf 10603626526)) (node (node (lf 1297054836638023696) (lf 108862791794726) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 100344827939109294114947084) (lf 3277077) (lf 95665834033198)) (node (node (lf 103915728511117) (lf 127558247841886) (lf 103915728511117) (lf 103915728511117)) (lf 48934106488855) (lf 3490139) (lf 112158508351564))))) (node (node (node (node (node (lf 548875) (lf 981897976786665550) (lf 548875) (lf 548875)) (lf 6936768500368374268044) (lf 122609976533143) (lf 3375461)) (node (node (lf 13758734477) (lf 7674638245168773726220) (lf 13758734477) (lf 13758734477)) (lf 12416516248) (lf 62129454243913) (lf 425989)) (node (node (lf 3825410069) (lf 6051252714582900473878) (lf 3825410069) (lf 3825410069)) (lf 4765294659) (lf 974931) (lf 837756399626174494)) (node (node (lf 11208532131) (lf 7674674293757002055728) (lf 11208532131) (lf 11208532131)) (lf 130306155323589) (lf 3227927) (lf 102262903357492))) (node (node (node (lf 7158066364012550996100) (lf 14630748250) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 131403519221903) (lf 1810525) (lf 3391859)) (node (node (lf 1140973581) (lf 999877188910219278) (lf 1140973581) (lf 1140973581)) (lf 68723570860085) (lf 909387) (lf 8053506055)) (node (node (lf 1794235) (lf 114359276273686) (lf 1794235) (lf 1794235)) (lf 127008023109831) (lf 1693419988264484952) (lf 10604019742)) (node (node (lf 783718705347707014) (lf 107763951239216) (lf 783718705347707014) (lf 783718705347707014)) (lf 52232104501263) (lf 3244331) (lf 126451354222644))) (node (node (node (lf 598033) (lf 126452159529060) (lf 598033) (lf 598033)) (lf 7583703057) (lf 69825364418591) (lf 3539325)) (node (node (lf 14026940557) (lf 96766553096206) (lf 14026940557) (lf 14026940557)) (lf 8523341871) (lf 7584194637) (lf 14362386518)) (node (node (lf 34636831121423) (lf 7674701306558673305632) (lf 34636831121423) (lf 34636831121423)) (lf 13490512069) (lf 115457101795695841518534718) (lf 837764097012875308)) (node (node (lf 15637749927) (lf 8560226100085774745656) (lf 15637749927) (lf 15637749927)) (lf 8781650092566125297806) (lf 3350935) (lf 119854821228598))) (node (node (node (lf 1646745) (lf 720652908340871180) (lf 1646745) (lf 1646745)) (lf 34638441930791) (lf 13134568226422340206660) (lf 86870345056286)) (node (node (lf 84022336846697872777953286) (lf 828750296124751892) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 139650796044446) (lf 8523735087) (lf 17046757502)) (node (node (lf 10671546511) (lf 103365099356196) (lf 10671546511) (lf 10671546511)) (lf 14698520779) (lf 3326217) (lf 113261375242286)) (node (node (lf 12550758563) (lf 120959433146436) (lf 12550758563) (lf 12550758563)) (lf 6107619411) (lf 3244369) (lf 12483231802)))) (node (node (node (node (lf 1138821) (lf 13825409102) (lf 1138821) (lf 1138821)) (lf 8707709974640019669132) (lf 1777753) (lf 3408231)) (node (node (lf 43433863667727) (lf 103363488743436) (lf 43433863667727) (lf 43433863667727)) (lf 11585104751533025091634) (lf 15638249672) (lf 6711312391)) (node (node (lf 10805780631) (lf 91269531746326) (lf 10805780631) (lf 10805780631)) (lf 1613893) (lf 679987) (lf 918821193724297246)) (node (node (lf 88253503491431971867082756) (lf 7231970450385677025328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 121509793800333) (lf 3490079) (lf 1035941170838618164))) (node (node (node (lf 565253) (lf 983140) (lf 565253) (lf 565253)) (lf 131403384938639) (lf 1810651) (lf 3408249)) (node (node (lf 2214731789) (lf 8191029986742780477454) (lf 2214731789) (lf 2214731789)) (lf 68723570810925) (lf 614443) (lf 12483354682)) (node (node (lf 1319053) (lf 7674584212968361459744) (lf 1319053) (lf 1319053)) (lf 8486466157489772093574) (lf 1024123) (lf 139648580960286)) (node (node (lf 3288670247) (lf 120958090969136) (lf 3288670247) (lf 3288670247)) (lf 122609573945543) (lf 3424565) (lf 981886979388424246))) (node (node (node (lf 1187975) (lf 126452159676518) (lf 1187975) (lf 1187975)) (lf 97318457409704) (lf 140202699612367) (lf 3441023)) (node (node (lf 1204243) (lf 104463134605326) (lf 1204243) (lf 1204243)) (lf 69823216705591) (lf 8389501005) (lf 14630838362)) (node (node (lf 52228882882575) (lf 8191291205416773091360) (lf 52228882882575) (lf 52228882882575)) (lf 14027399365) (lf 17114579134) (lf 11543707692)) (node (node (lf 12416589993) (lf 122058139484216) (lf 12416589993) (lf 12416589993)) (lf 62127843434573) (lf 3522881) (lf 983094))) (node (node (node (lf 1006739467) (lf 936825693675880460) (lf 1006739467) (lf 1006739467)) (lf 93696104730989123407855654) (lf 108203214782563297027211302) (lf 11543830572)) (node (node (lf 118208171548823) (lf 10737680404) (lf 118208171548823) (lf 118208171548823)) (lf 4228358177) (lf 16040911023) (lf 8926494832)) (node (node (lf 14966579343) (lf 6789194543922755797030) (lf 14966579343) (lf 14966579343)) (lf 14698504387) (lf 3162383) (lf 8486484154289517969454)) (node (node (lf 26941055082509) (lf 122059079008326) (lf 26941055082509) (lf 26941055082509)) (lf 1810649) (lf 3227993) (lf 113263388508236)))) (node (node (node (node (lf 1204359) (lf 9371927891819419615318) (lf 1204359) (lf 1204359)) (lf 91277957943850287122169894) (lf 119311374549144) (lf 3457387)) (node (node (lf 113811198697611) (lf 114358605185036) (lf 113811198697611) (lf 113811198697611)) (lf 12819341499) (lf 128108541313192) (lf 8053489671)) (node (node (lf 14563942553) (lf 7674674279463350894614) (lf 14563942553) (lf 14563942553)) (lf 1630279) (lf 8121147447) (lf 927828392710619166)) (node (node (lf 1368103) (lf 8117414165925346115632) (lf 1368103) (lf 1368103)) (lf 8707800064226900869260) (lf 3277089) (lf 119855089664052))) (node (node (node (lf 122887) (lf 15436054630) (lf 122887) (lf 122887)) (lf 8781505959783715651726) (lf 52232909938767) (lf 3187075)) (node (node (lf 5436088337) (lf 8191075022739054264334) (lf 5436088337) (lf 5436088337)) (lf 4228341815) (lf 1941675) (lf 1144016568389681159)) (node (node (lf 1810573) (lf 7305703374689027883040) (lf 1810573) (lf 1810573)) (lf 5973286983) (lf 1711436586065690716) (lf 8043564137036567134252)) (node (node (lf 3825541157) (lf 8560136028093227171896) (lf 3825541157) (lf 3825541157)) (lf 122609439695047) (lf 3473719) (lf 981897974504865846))) (node (node (node (lf 1187973) (lf 12617277500) (lf 1187973) (lf 1187973)) (lf 3691421747) (lf 140202699579551) (lf 86870344515614)) (node (node (lf 10182836929063844724740) (lf 118756785979406) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 69823216672799) (lf 7584211047) (lf 15436144742)) (node (node (lf 10805829783) (lf 122056528871456) (lf 10805829783) (lf 10805829783)) (lf 15638077641) (lf 3416479) (lf 918829986595897390)) (node (node (lf 3154485291) (lf 114361826410556) (lf 3154485291) (lf 3154485291)) (lf 12396576851988690042896) (lf 3342661) (lf 112162668904506))) (node (node (node (lf 9597722763) (lf 82472767504396) (lf 9597722763) (lf 9597722763)) (lf 66524279136309) (lf 130857454854310) (lf 837765197262700590)) (node (node (lf 963853893275631750) (lf 936849882931986452) (lf 963853893275631750) (lf 963853893275631750)) (lf 4094107697) (lf 62129722499121) (lf 774706005648179230)) (node (node (lf 1318945) (lf 8560118003799113007142) (lf 1318945) (lf 1318945)) (lf 51132727140365) (lf 3178773) (lf 11677925422)) (node (node (lf 97318390292621) (lf 127557308317776) (lf 97318390292621) (lf 97318390292621)) (lf 48934106587159) (lf 3391835) (lf 13691125836)))) (node (node (node (node (lf 1597579) (lf 139652339056726) (lf 1597579) (lf 1597579)) (lf 105015240155303) (lf 12765696389844703002698) (lf 3441009)) (node (node (lf 7600842263877932630150) (lf 675618010907705358) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094124085) (lf 1007725) (lf 126452897726518)) (node (node (lf 1532063) (lf 104463671476246) (lf 1532063) (lf 1532063)) (lf 98531217785703672605851654) (lf 7986798679) (lf 963857189729648670)) (node (node (lf 88859811120682653817520134) (lf 7674701315354766327856) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1695823) (lf 3309861) (lf 1015860))) (node (node (node (lf 1171591) (lf 17046683760) (lf 1171591) (lf 1171591)) (lf 3288719405) (lf 52232909873183) (lf 3416479)) (node (node (lf 11879456911) (lf 8191102044336818536462) (lf 11879456911) (lf 11879456911)) (lf 4228309039) (lf 130857723052202) (lf 112159246712908)) (node (node (lf 1302559) (lf 7674674284960909033504) (lf 1302559) (lf 1302559)) (lf 7047028805) (lf 14093884496544902529118) (lf 11543150636)) (node (node (lf 7046897705) (lf 104465953177656) (lf 7046897705) (lf 7046897705)) (lf 131406606491791) (lf 3440955) (lf 981902372551442486))) (node (node (node (lf 1253521) (lf 6493893502061884063756) (lf 1253521) (lf 1253521)) (lf 31339638464533) (lf 1144036915530023070) (lf 10604290078)) (node (node (lf 1237015) (lf 720658405899026452) (lf 1237015) (lf 1237015)) (lf 140200551866527) (lf 8523735143) (lf 1089660)) (node (node (lf 105014166282391) (lf 6789194542823244169252) (lf 105014166282391) (lf 105014166282391)) (lf 6107537483) (lf 3178761) (lf 11677384750)) (node (node (lf 11745468587) (lf 120959030493246) (lf 11745468587) (lf 11745468587)) (lf 941365585509941392) (lf 3260743) (lf 981886981670387770))) (node (node (node (lf 13624270987) (lf 7674566187574735667212) (lf 13624270987) (lf 13624270987)) (lf 66524279119913) (lf 1908841) (lf 1035923580867362862)) (node (node (lf 2214797335) (lf 13959299092) (lf 2214797335) (lf 2214797335)) (lf 1441185969646010416) (lf 13577312605488510795824) (lf 86869472083998)) (node (node (lf 10805829785) (lf 114360350015526) (lf 10805829785) (lf 10805829785)) (lf 114912724082885) (lf 3293461) (lf 442420)) (node (lf 130304812916909) (lf 52232641372183) (lf 3539291) (lf 8043744299713359953998))))))
set_option maxRecDepth 524288 in
private def p16515 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x260423689ec8b8b0c24196449f8a6a171203ec03f00f9127624f849c8c4b1314528407f8a6201fa311c5311545188629a8a068c3300e4547461782220a02305c4d3148518261658a3e8c0b14c453042918a6a0a42233c46108cd06460168190831f00b40c74313805e0c4a188c02f062102060148080810700a4041408580520212075c03901d503a601c80e881db00e407640e78072039a06dc02b01b5024601b8090812700dc0494095806e02520cec03b0339067e01d819e833700ec0cd41a38076068a06ec02b01b9068601d81a081b300ac06c431f807a0c7a18ec03d06390c8601e83208a8714c42a145e98c7e18222b0c64b0ac1003630c800c8bab18642ea459d8c3216722b6c6190ad915d630c85748bbf18642f445dd8c32177a2d1c62d0b45161e31685868af718b42bd45d18c5a17722dcc5d10b71163e302858e8c07188c30b46018c4618822f9c6330c6116be31985ae8baf18cc30545c78b8e18022e9c5c70bad169e2e385f28b4b180c2d2459f8c06167a2d0c6390ba5159e31b85a08a2318ac28845618c4a14420eec5a703b901362b3804c8abf158402645558abe0132006c555001917de22082d5051e143c2988291095e142425485470c9a18fc2fb841e94cb14c4532428d8a6a0a3214ac53505290a3e29a828e852714d414945378a5e14da29ec52f0a7928162978a048a8f14c42a3441b8a66106a20fc533083d10662998418883b14cc20e446988c211a2538c03f155515a6020856894d300fc53c4a2d89a629a2505c4f314e103ee02080fa861701141854025838e0092441c0c71459069e02181a68353010c0d4432d808a0cb2195c04506550ca60228328865f0114197409f807e027a051c03f014503d602080f481ef010407b40f9808203e2050c03f0141026e01f809a813b00fc04e408980620222079c04101e5064e0198192832b00cc0ca4315806a0c523bec52f14151d5601f8aac83e307c40f6888280ff0b642238aa280fb026c03e807f097d035e02680d70af2158239dc7550482090c39d47558efa08fc3aa4ab192e226141358912955f25144dc82fd13392ab606083ad155701fc04e4aa9807e010c11a4aa7904e11043964aa5808a102a551c4e30a32151a2a0c52f0a812a8626585398a5e14e254fc5b50c812a760ed8a408a7714bc29d4a0783b6281a51bc1f5097d150629c8a370a81178e31185e294bf191c2e782fe8c1b14bc52f85388b63098c30686230b612a6e12b827504dd285e50b851095232a440264a9987c2172254bc6230c1915be01b86370ade024a2b1c62d0ac6013254ac56f0c6e16440be45eb8bd6160e31b85828c4f18fc31385108acb159402645ed8bda15e631c8578952710a43fd4a91950a1582547c0d101d115a608980f288e711cc2b44a8d84e2193c2dac6330b6918a631986290a212a2e2c88a898c6e15ba2f7c5ef0c5a1652543c5e5150b18e42b44a83822e03240354a358da61b54035459b809a06442cd85608acb159406c86190af917c60268a350be12a06060806a9403280417f4a7f823201aa2e2c2910b8a107a2fec4f30bf917162e285d10bfd29f6275854c948b03240c04649819a01aa2ddc5d10b8912c62588a450b81150632485bb0a621504284828c94f70f8431d4a418a6a0adc520446f80d20952231c46308dd137e28c84df0a7d29e605f809c94ef073c1444a7586a601aa539ca35009929c616e85508c7b11c424a46178c2e12c22abc5570c7929be1e784fe949f14cc2678a4e94db079425f4a6b83ca0b7414d4a6789a6299a534c1e10562299e043820c8beb192c2fa45458a621512532c4e50a89298e31e863f0b95298628e854281f7035407d42518562093e1288061049d0db61b68369004d297e2d58a5d8a62146426f854094b713b4193847c8c270d9451745fd85ba15322aec55d0c2612c22acc5590bf929662678429141f10f429885370c7615742fa8649141d295e31f85f694ab090c27e45e18c461782529c63d0c7e18724b2c1bf03722592517c4d3145d29462988a4f8c92157431d84290a6d293626c8a4b8a6215022d5ca370c91156e2ad85aa94930bdc1374a4783b6085a142c285096111be18d846e948b188c30b4a43810e083a520c25b051928fe0ed825b052914fe298853e947b04641444a3b83b6090410b4a398bea28de325863a8b53188c2d44a358c321592519c0330382061c0ca4a318af211ce31c8592804b11c41a68024876f11cc25f430b876e0c2c1944a2f83c212fa516c031040a0e34044402580860092515c043038a01aa514c2e309e60b9a012c1a9004a0cb2513c349075e0f8a512c045069a01aa511c95909f2254a2cdc6390b35287e0e08a1e944304540c04a1f8086061c0d44013808607140d4801300d5176631b85d8943b14c428e82d70a8d286e1ab806a943318ec2ae85bb0c4a0a342568510893b12742518511051a285e31486330b7d285627a83ca87c3192c2dd43db87b6018c1f04a1384ea0c02508c5870c5a15ca507c53109ca0d8429f85070831173e2ad85ce941b112c1b58424941713441578538941319342dec63f0b79281e12c828c8c2b14c42fa85f70aba155c31d864d0a6e126c29f42858c7e1852141c28500ca0a0a502c4cf0a71280e2998290940317244ffc64b0c91124602f806504a9123e24780690921) (q (ReplayFast.packedGroup 6 0x24d45d8893511e62e145dc80cf1226044c0b480f4977b24d45d889351782264c5de80af0152221446183b302de2c625e0c935016e2ef25dfc39f07ad2ef649a88f317722e8c4894bbb86960ca25dcc0d117092ede0b38ad8976b04fc0a28ad912252ece1aa8416976304144794baf86f20c440038082975b004400b806a9757003c00a806a974705ac5d14ba9807203f42b24ba786aa0f8a2f3c5e70bca15ec542859f01b5013601e830700992e960a28a1e9747100c56c4ba1874a05240494b9f842a02420c3c1c1030d15960158564973b00ac08483410ac90c7e183846d063d2e6e0b68ab2973307fc1274b978062030c03543ad875a0ed425f4b9586aa0f922a9c4f10aa52e4e14f82b90c412e4622986309403147416182751402292a113c21d044e12fa5c7c25f01b52e361a984988bdf05f42f784108bdb042406c85ed08212e2e1dc8a7097130ef41944ad5822e2b545974b87877a29425c2c17d146203625c1c347077a2b0a50dc0cd14352e06017833d14e52dfe06880e696fb15f406c4b7b817601dc04d4b798abe15e406e4b7780ee027a5bac58901d1017e030805f05112dce033806905112d1e07485eb08211e9e3d284830f4d2ca613c877e86570ec41954a1f81fe03a246bc3b31631234622c845706aa27e41f148bb869e031c1c483e4915303341f1469789b2144c525468f88721f6a31ec34d0c790a6e01c829b116117c62f88410853700f4469803b11821a3c23888dd168e28cc46588bb0d2e235c1f888d1053622a2347c03d11a600ec460868f0352008435388d7143e22ec5a388cb0d2e23741a684948d2f149434b825f11511a9e0898b288d1f00f4469806900ca1a3c46b8405065a008c07b468f807623040e288cb038e2374292869704ea1a9a31ec1c70c790a6e12f84650d1d061e0c3819283cf079c14d4ab588fa2ad423a4b7189a6083a5b7c0bd15652db61f3841e96d71474525453f958e14fa51cca39083914de29b8a390c7d158612b85230ac1121e0dc848696d311342a949479272251c178893e96cf03944934111822203e25b2c6430c0213ea5b1c5570a712d461618a4a8a4f2d442934b61949612a41464b5f8a5217cc30f4a55899229525aec35306292a6654c82fe96b7090c17f4b5983b20a325abc187034d2d2e5a586508bd317a430e4b0b9616193a5aac48908d22d442944b538912119a5a8c5e90c5d2d3e08b8b4d819606025a5c60109f92d261538538833708540cd418f84be063a573c36509ea2b9a5a1cb430aa90e76089840501e90e561ce84b50729174e199830701b2174c1884595816e16542f3817d07ae04fc1cf8b18968f04440e28286968b09b4236819e9687160c2b380e7033604fc109809a968300a40598554967f02bc014803901a215922ccc4b7097a0e62245c35707c90f26183831087870f0c1e44487807600b40c18487033a159c2cc85550916064259ec4971677019420b4b39819a0f924fcc05f082d18ae31589f8966f031c1f14afd80ca2bf2566c43115992cd62798b3385c21542598c4b309720e62573c4d315cd174e2e98580965f045c20b459b89f227f2243c02d090e12042cd4b2d80d201841f1456981aa15a2595c06904a52c9e26282ab0a710e061c0838d097d012603c80888013034406c40058092011c0028009164d2ca620280f6964f0204592cb0101b12c8e1d7840706512c8630c8b1f8b0a2c762bc80d88b3f000c041457f8b3e15fa58dc06f163515c654285709607036c58180e89637024c2b88a8501052c6603b80bb01392c5e282850d162b292c504828c962707240ca4b1184ae09d41314b0f81922882586c183033e11ac24a4a75806a29d23c3c78705421d023a3c2a9053e1d1a585c5f30a51106621c8418961314241464b07815602a449c4b05816e02b445945c5868e171239ec2ad05460aac39e40a1817a0282581c5790b092be61608af890fb097c43e4b018ada15f257fc259053e0a3a57ec05f04a52bee3cd882d031a1d3257cc0e50a462bde13a8af584ae09c2571c51315c52bce276832708e92bc61ac849895df0634234460585ae1812576c2a70c412bae16881db05292ba60ef820c95cf077c25f4a138556284a572c2790a552b8e29b85ab0a8513462688ae289cb139450e4ae3855e14f2570c19912f52b7e135852a95bb12f41064adb84b60a3a56cc11301f12b5e1b2845a95ab018c0c04ad3862a0fca568c4af083d2b3e02f83e4959b0d9c30a42e7852e0b9a565c1e10535194e2ac86530a8510662898418959313ac2a5461589a6021c1cc44a189a20ab429c44198c2a106425084a70a6e16ac29f4ac78b5614e2562c259054e2b02561c30906512b0629c8abf94f60a3a55ec4eb06960d6423a4abb89d611f423a81c709312ae64a98ab7929a0e8c45c43138bb616841894ab5838e069a026c3110ba60132559c07b01352ab62ab862e95570354551c11101e508de11b823903c606a2547c1e5053529e653c841a814701ec0514a79947214f2534c36b085e1092530c07b14d1294603d809c885b0d9c2168424948713cc2a54a3f89e61542503c4cf0a6d26062678429130228e429b49ed8802105a4c0c3e708520d7c20c464b9172050c458463f86c2106231cc0d501e518de1af841a8c67074424b463189e2152a316c0bf01410f0e25c83c28c57) (ReplayFast.packedGroup 6 0xe40058bd3019e046c0d3801314e616141a185790423266c0e681d312c22e3c4c241a782e624d40598bc28237033c5be40138c32033c075802b02e624d401c8bd30236158c2aa856b0bb2004c0cac8c3022b04cc4cb812f110a0ddc0378082802704fc1cf8173126a037c00580610036026c0098991077a26640a8898d045a2884558401381be0c84235801312e22ac423681d31335004e032806100d2004c116811482e700e406f800b00c22f4c067801b01fe23cc0158195132602dc08d8a730aaa16242ec861901d62e9409f8143179626644c688c3173608b404e8b8712e22ac41cf899103a605cc190419591e603fc0678195163e287a0b9c46d1335058e017833b14e504ee1a5806a82370cec1a0898f07e2265204ac17311ad002e06a800a804b0d241d883288017002c4cd8025132a0d1404a88f317a6033c01189130072159408d83f507f60ff44cc899101b7036c1a48993016e02cc0568935110a230c1de81631631046e06c85810b4e0d142084115931a09a44c240db86520ebc5c48993015a230a012c00b1336036c4c98343004a24d404a88f3179202dc5e980cf0072159207aca730b2e05f206dc0db1322006c07a80c10762046c04e40f5804a0254005899b126a230c054803711e62f4c0678565067e0fc44c740db812a002c4cd88f317a6033c01e83390276264c1aa80db1226044c5ed8bac81b7006c4798025126a04ec4c98355012a002c4cd8bd3019e005c0088021032a03d405280af0af602a4035888501ce230c08c858b0b0a26142d2857901b6097c4b08883032607e41d68b770426069c1178114834f0d545ec40f5804a24d409d8993032a23cc005899b067200f404a802b17a603d20cac13f003605145e5899911860ecc060809c8277002c4cd8339007a009449a809511e62f4c06780b70ac904564b8846d034103d62aa8583019e039c01e8bd30016266c19c809511e600ac539857d019e036c13a8a3d1309009604a800b133623cc5e980170022045c012899306860354489803901ea264408a806b014a033c5d44115819e0d444c78be106862f4c067856481eb035448980390016266c01289930686045c04a8bd3002e00441a58b9700d6221405280bd1682230c544806f01ea26640a783a5012503d61a5811713d9025647980fd179100961aa8bdc801723cc00b835700160414084893504222652005c357032a258447980cf002e0044005899506b2084449a802500d6105c05d83f511862f2c58f86191791009600b8211126a0d645e7802b17a6033c01081130232244c4c2825f01b615dc2be8a890b06159c01282f31322263408a80f50af6069c5398213045a230c5e580950632186207ac0cf01b615dc2c180eb07ea03d208ac97115622c32005c357179e23cc5e980cf002203642bb857d0ace1754238813b06e20e244c7833d17020f24188899100160d34512863d092a25c4235819d033e084c08a8935015202dc461899307622dda08ac10f022a2ac209dc8f3179e0d5c067840f17a6122c4c98b9d016e24d409d899714ea0d341a98991176a263a53ac357027629d41f9448b86ae23cc5e78471091529d6011831488e32f4c06780a5018e2e744c94389819e03642c085a7179e2f4c00b838913262e741a080ad014a02dc461841114ea24d41fa810f12260fec1fe8999170626421abc8f3179e22142388995021212645e980cf06620d5c5eb856488e32f3c5e980cf002e00441ac83f1131e035448980fd01b215dc2c1847100d6105c05283f50aca0ccc19d8991132610045ee8999174a24d2238c0fd17a6045c238893513220ccc59f421186b22f52103c207096e08425f0c5d301660dcc442813b132d2f3e010803d007626445e7897097bf164c0be4bdd822e032c5d64471822e24d408c8025869a037c0678023004a2664200832d171211c44618ab11796039a012c0df028a2e9407383f5004a2ac25edc0a50ac92f661c083de97af02cc4c9457b81be005c0088021014a01ac08c8117130a2ac449a8269034e02a42bd4195804206525eac117172d2f4e0108283130a06dc4b081ab032901b6036899497a30ff42084bcf88e206a25e6c0d911e515ee2bd88c2979705045e4c0d512252f1e06880fd07ea2c825e2c38907b92f0e097888481e7055c0794bc1820a05145dc4bbd88a6154a5dbc117017a06025bfc0fd163e2dfa5dac3730ba501b607a8117025e04cc442806d1226055c07c406d91e6265c06880fd01b215f42ef856d1766264c0598377010601b403788c3017a056404e839f13260f5c1988b2e9767045c5d94bb182ba06022cac06f014e024a2bdc22d131903d6479893501ea2ed44cc813f17622edc09e80791746244c01c814102860344461898d01762e1c58c809b171626441df83b3045a08ac4c98971097e0cd405b80d90af602ec2ca856506e206b4044820512c12ede49a80f5176a266409f8bb107da10bc4c7845b17462edc489899302820ecc4614bb7826e2e8c442891306ea050406885d311860ef44c840f587de03d44c68935176223cc09e8031176e2e145dc80cf1226044c07b4bb7814a02dc054899311860d545db891301a203642bb858301ce09a4136898512e2046451540f5926a2ef44cc80f5014a02bc05b80a9110a264c4618077176e05b4489871d013a0ffc1d8899081eb))) (q (q (ReplayFast.packedGroup 6 0x17b21eec25b059e0f7257ac27715e913be277847496bf230c3d0449589b212525adc5af04c52d662598b3107360d3c1f14a17806a00c41cd455d833216fc2da826e8a4f076c2ae44af8912149c3044295895e12ac50b829496af0b3412d85f88c0f0f84303455d89d20d742ae4a7b86c229ea25dc54d0a9e13c422d420d89760832415c48910551116153844480f304f403c812c96ab1fe440883cf10792c7e58f878a962708445894b5382422c4a58fc79b079e1e32589cb1f14522c4a5a5c13908492d262798b688a2309c406f8408858f0b1c2884b45826205d259fcb0b0e9a08fc3ba4629967e1e1415587e8894f2cfc4dc44a58a6212921eec3dd094d14462738a4a895b16fc25644a5894a144431485bb095b193c5b044a5895a1292591cb230fd62d06163876296572cac5a08449088220125a0c829087e204a310c17500f6027a222c4450c412cfe151829f0f3d2cf659e879f05521d4259ec2ab055a1cfa599c139026a0e62595c72f0e4610f438a4b2992aa273417e89ae96470af415c877a849b070c1264a6d89e629b258fc44d0a9d2c760318b2a9637113c3184b1788ae153a58ac11f08b52c4e226854a961b0aec57f4a6783be299a585c24304821ce2583c2e1156b11642a94325864a2ad2582c20f0735142613e850895db13ac23a4ac789e62b1a27fc24109fd2b9613e8554958f115c59944ff89ba13fa284c2a90a112b0e13e8b289433145c572449d854614bc15b825b0a46127450c853895770f84558c4ad0a1a0a3254cc4d3010e2a1e58882ff031608f41054a7f84ea295253dc4e90c0529e613a826494eb010c022847c8fab12f4105477189ae1f523a5c74b047e1dc2531ca8707ad29562508a6314a929be5568b2694bf2a540494a31946205f2162c2c50a4929561568b5a94a7136c27e42918572076c1484a25856e2b6a2d8c4db13310f0627a83c08a1313240c68489144a11a428485b093330f3c27d498d8bd213ea0eac1d51481214615c898c8bff13ac23b45f98a6a17e42ff86290b7612b414a420f896a12f4107435b878e0d6c30147fd898e130c3fe470986ca0e6237bc02302590a8638482a10ded213e0cb8a9a909b136c53747d5890a13f23d4c84d0f5209d43ea484d84f22662424c8511092120c42643918912213a1c1c383072212fa512c4c316a9286e25984b907250c960228325004d27e60e489969337033412a499984fa1e024cbc0bf04a92656161872493270b242208542932329542dbc55d0c35085e0ed825b033209bc10b85a90b6d263e4b481f3112107b654b860108d207b427e436f86de10924c2c4d30735122e28b848a92c3258428982f7091225c6585869692c31364261869709122d2a46bc2a303b62a8453d8a40894f0a8c29c863b07c20af428e8a410952235a24fc4410a8a150c25484a70a0e127a49ac4d316e22c4c106491386be10a453c48f396be13f246bcac71495230e5a48a7b15d90a9612c82a516b1221613b85170a51125626284948bdf04342f7488381fe2ee2026c3330099205e0828b8488e30a7c2384231815e08c2347c68f0fb9202607f8b3e90070d6459e44a5894a2c5a392c4d916d51c860568ba0863f0cfc18f4719820a036237fc0a71635063e0db818e8c7b07345c6461983a628f2304c4c316a5176e0b78b868bb30d2459145a5815a2c1a2c5c0b91609139622484e48af703f430c456f8a6a18221c4c0bb071107060e08b56853700dc14d456b81762dda1a3c3471585155614f824108e11496155824114be2c9a24acac716d5122e13c852888e30ae454c8b92888b16ec323853a87bb126c2518b148793073c53f43bb8392064a1c4c077163213d404d437b81820ecc1abc16f14a10d4e27a83c4865702fc559432982fa2e142c880030add0c861b883dc86332aec2474209896612ec104423983a2286a118c3a502922c6a10cc4cf06be10a41bd421189e60b842a6407d817e01f20fcca5309fd07160e287210e3210dc39241c5838a200c21f8816838b111421d8808834f018c4fc419f847212ec118419589ba086208ac64d0b7a2b6a06dc0bd14a1035e2628b48819f03445bf406d81fa0022009c31d163a176a005cbc901ae004c1fa806d00260fd401c800b00d22f4c01183fd07f626444cc832907760cb406d8b89075e230c4c9834111e600ac2b1856b022a033c0e281d308ed04565e58115126905ce1bb811b80de046a067c98500260fec4cc83fd1322008c005806907ea0ca41d7899306822f4c01c80db11e600ac539858901be033c0738ab104d207040e3898d12c2266c0b8825f0a4a1bfa009c013130a04040b989350016019403080cf030204fc07485850af22f3208dc0a70105004e0b9893500160184009898d02b62882009c00b038a25c40e589610306074c4cd801300d22f4c011826d0236162c2d2819f168a066c23589910656230a08dc0cf01ae03aa009c9930026035e07e88f28027004c479401b83f212fa009c173126a004c00d80b3015a221446181591631006e015803900162f4c067811b003607140e081c7130a25844cd825f0686035a08dc5850b1215e408d401b805600e406f800b17a6033c075801b156215ac0e985630686266a08dc02b17a6046c539401b802605cc49a800b00c2006c30c813f013a065208dc00b019e0d0c10840138056) (ReplayFast.packedGroup 6 0x1660b48aaa80af043c06a80f280670f3c3ec403182120fec0a784110bd615ea011c4050d4e008c196401191ba278c10a8982801f003c0188011048219ea018c011047a003c018803300b216ac338820700ae1a24377800f0d0200c401988c3088a130426784270416139435e4059801e1a0415f86a080af0ac4358401180b60164144800f00ae094c008898a83e7267444481f312c511862618460885f0ddc4d243dd84be23d2169c2a3050f0b4c0ed846280bb136427e403580721f3a007c00f01ae1b4c24486d8801f035c019805b00ba12644b68905001e144c14386ef0dd2132c01a8690850f0f7434c828687bb0bac007428780b2016c14389d0806b098412f8528801f1b940078035160e197a01ac42f0dbe003c02c803500ba197c5638b35082e10d41f984270d8e1b3436186d307ce0f72217c6df001e00d4253842f07e5129e02c805d081e105c5638b490cce0b7432b84a30cb111362678912801f003c21385fd0d5a1b7c34d825b0582129a008c0110d2a09d4352400f89e6003c2a5401184f209f4342400f806a0fcc2fe805900ba105c09f8011001e113409646998d561a6413b86f08d8301bc053871f012114b6556852c8cbb077c12a44bd808600fc25e84b90475196e32d844108921b0232dc65b087a1972412c11b0746298a1efc0c106920ec41ef4645860e0c722bcca850af21912410c1411105206e09f8aaa86af02fc1ab480f827e05f2322c64501051fb613480ce8fcf03f450447cf81fa2daa39ac1b90ac91c7e2b880808e2f20843fa8429106d19d6136867486371cd438f831b0e2d181e2bc806c8a430ddc04244e3816e05f20afc0bf04462e6a064c0c9021e057a266c03f008608ea10bc52109c60b2c10b416182c22882152c4cd0c0e0a923c4c29f0fd91dde15582a30f111d3e213813c8d2f1a5c4224529971214a2395c36114f51a5e549882882bf057c0c0464580061c62308c3551501183e2628a0e8b7326bc4ef82f512a916ae11f82430d0110661f384188b1f133c2428b65140d15be46a83a713d513ae4fa89ef0746236a10dc36b04350bb62758a7485d7131426c85130ade163c17582ed11e5163e2b784c509b2144c34b89710b5619422b7c4c5161214e22adc51d05862a6a2a0c1270fc90d8e1b1841e8a3f01bc52f44e986ee0e9437f44e785f60bd44ea413b808a04ea0aac4e904b60adc291819902aa183c30885bd0ab616e454e8a49148d139625e84b7142d11de219813c88c7139c2a042cf8852281a10dc4f10795055628f846281af21044178825085e035c3bb8abb0e561f3c3a787e703b611dc41788250c8a163c2b785c10b7616a432a82cf10862e14407808f09d2086c0cc8835159210d4226815501ca206a167c82f104a139c27282cf1439035e3ce8abb0e5611dc41788250e9e1f9c12c82a701ae0a3c58985bf0f9e206c2da80e50a4609d413844778e9e11dc3f34abb905e0484412455d8a421572417c82f108129ee21f841a932313244c8482f905e1f3a41dc5350a72190c31d8abb14f520be41d872b01ae1d3c3f38b6910362b1c3bb88d7105d20ee3a787e705760a8c3ce82591582132c41742cf888e203c506881a81af20ec42187cf0e9e1f9c26c851d059e292c326855701ae1e7252ac2cf0e49191642086450e9e1f9c1518aa1105d247626285388e9f2c14575874f0f3a210441d8ba114a9233648e814111992e8613a87ce89c317f4127446389c2118a582c7cf0582047c395453f8a3214fa575c2b10f3a1f3c141827510820aac4dc4525857e1492329c653083511de16687ce839b11f40e684769333115c56445fb9196246c0a0894288cb14d423244a38546128a293c4d31609119621f85fa88c31184232861b0a4d17ee1b08a7b0b8217ec575850f083d149e26d899888cb14d4293424d934e11944b14221817e088412640db82b2036a5c4caad0a712c2626c85130c86190431d86010be627fc27e852905e21a5a4ccc489133116ae3008b888a87144c1518aa10c7627fc15e854289530af425445458b561512254c5450a8612a45844a7b83b629ea2fcc5f9083d2e7621e8a64972f120439a4b8f89b215125c6cafd14892afe06683de8a6f120455f43dd899614da1a6c51d07b907361a681cd09312e2617b84fc90971214240884a970f090429d4b8586d6113c2124b01960201b25c0c3a3124d2dfe46d814112552dde13e852896b710dc4c04b518a3a2d42048c06f0121134617a89be855f031412a418d89a20abc0c68b5b0c812dc621d89808c7f0f9c21b863e84330cf41a082188bef18042e040018bee00042f84b6b81a2159224fc2a3093d2d1e5a382a304b60adc52084a5107d2da61f3849c968f12944224aef884e129a520c4c51581128e50c862f093f16f42ab8a41094614e216ac2d5093d1ff626287fc899b13345774b4380762d0a514c1050ac9157612d855d153912c60ed84b115391e962a58a290a9d120e24284830f492c0e04c8a14957f135c27d4a0981a22c0a426c1db051914ee263884c894f0a8c55f853a84c70a7c13144a5894a0a0c13c84a68bef040c5a344ad89720e6a252c29d094a12b43cf4563868a158a24fc5f71412127a5b0c27904e108d625e8234895b145c1ee44a5853a145c167825b094a12b42f985b50b5e09dc44282650a5609c4068834507ee)) (q (ReplayFast.packedGroup 6 0x84096455f88521cb2230c0330a8a1c9c06b870b08c21c521eac3d50e15002e05a80b7130e0be400543c7855e1244034841686d3157c31188f6865b13c41e383c306d20cb228ac0b50b1508de2798236815702ac2c544af81ae1c7428a80d7095e1c9a055c0b901551a4608286908ddb04044734699852e0aca311c9c1122e271c19f81bd006914f629e8b9a8abf1bb4366855f016e04d434c84f90c451a66488895f131200e434c46ed91e213e447c455f926613e44a0423b8086070c03541fd84be241a0fdc87d10f1078e015803503fa097c48c88ad10ea05cc01b8a90830f07240fd8193049e0acc0c381e309e60a5c11d41fd806a00ac43988ab121a0ddc01b83250abd07960fe824f055e0acc27981c303ca0b7411d46e98222262a372c93d118e050448a4147828e233c4a48141123d1b7e0158b788db301ec0b6812c8d131a2406b46d3842a1b022d2c0b70b491b36083810501fa2422338c8b9110201bc3384575807e15d2363c04300d50c2e1858aec8d8709b406746bd927a267417c898a8d6326c41fd89148d5b1ab44fb833913d51ab61a1833513e11aae35580af016e221a355c87b016624e2342c36d1429029e34288b3014e21ea353c6a70d5602cc056885c8d5721fc05388b48d4f02bc05b80a910c11a964c382f3133d1a862d589148c9304fc2b444e9873e0f6a118c23110ce13a447442318c9208c444f88a5114609ac38142318d221a8411884a70e0621b4135886a84632194471823111c91a86253886e8d37262417989a084630ddc118469981a20d0c39a469591aa050449344e991be228447588ed029e13a2324c649113e05144534691821603fc47045a5815223522c5c5a50b162312344c48510551a1605780a910bd140e47a89151112020403788c68a03140c24d85008d03262c49e82f3134519ee12182410e6d19c644088ef0102242a325c8fb1236223432588ca8cdf08f4557866985f60bdc4a1466793920bf44a94663848619ba2a2c5450ec902ae05588b48cbf02c401a465b87fa17b232cc0ab01622172075c0d101d5195e496814111b9192e037808081bb041451880dc8c9305240a088e48c8b24142d5892c8c4b090c12086688bd703042f540f781aa03da0e0c22d0381188e17d89b68b572f1c20b41af8b56188c0de81af12ed188e2d5896f036626222d5c1b1037e06ec4b9452d92f206bc4c542a589120a921d0c2ab04fa14b429c42cb8f720b2c13a878c8597202c3ec876705961ee2003c3350742001a040cb0101010de61d385aa86e70de4311889906e6224a311c37506ee279a1bcc9e5112e0de44f9461189d60e941d088d283e7218c1d1889483e306dc0dd896283df07cc0f881ee8b6f14d40ed84dd0b6e13fa2f5c34f07c917762fa83e115a2280a007c03f001d16ae05380068af30d1408685f0818f031c1a78bc48a8f09642a34575817e01aa2aec55d10de02dc433455d816602bc474454784ae1ec22a2c775079e1d9a266c7e5006700cc3eb44b7896e12cc266453d84561d5425f434d854e0d32146c259053e0a32294c1331279045608a8a548a3309dc28b852a80cf019c56744e594ea1bb205ec0bd0bb51346081833717a113060b28a44894f029c54a8090851f143c14744638572118a167c35f059e10a451c4463854620ea22eca110b290a46262853d0c760f84148420f810e083c30a4235846a0d4a007c00f0c2104ee007813a8793003c1e44239801e08e2222c00f15050db6007836c885f003c5154027801e009a035c00f00d50fa61bc842e83df223c0f789668727069c5ca43638a8a24720a6c00f06aa19220a3c64b029a051c48540e78202039a018c34100610c9605785788623145c5b040f188aa03c20b0c0bd02c10b2e165855c834b03040d242d986661912011c34b00450ab61f483628437113c10d4091814e0242150c15916dd098e25c8b58841302bc5d741ed84b2098a026c51312e100be017804c82a71c8454582f0800f053c07e80d107fe001c5ba407f85420a8c15686f2803300644a4895702a622e200cc01913c2051c46d40198296052446740178dba0c443738017008a00fc1e1845d0cc60dac1e284ed09aa0d4c028804f00a60154364867d0dae01fc328864d152e18042ab86e3098a14e414e8a35090211a402e81ed031608f4104866e802f0e4c18886e70cc61aec36e8a0d0d9e00fc02283c3086a136400b84f506a612f415a8a750dae14642228546802f003c50686cf002e005400c867d05b21b5c276832485b30b6431184458c4a1b8a1c9c311008a00fc1b283c509da11141c9830f06a61b9c1e184350cc61b7433e86d705b2188c3288a9700a2013c0298055146a182406b4445896612d41e2431186221b9a221c0d101fa174a188c31101ae1a7425281270d5d102e35782a30dc50c4622f86e70cb6198c36786c506c20c74188844314ca193c32685f314ae102c0228041028224841d1892488171b3c0228043007e010445f88af083e141c1f386c90816103c06b8adf0d39110e01f8041028e050c457431d80a2013c0c04311808a00fc4a788b70746252a113c0bf156602741b28226800f15d42ee8093000e0c72178c14902f906961d8809c81e3003c27a832708fa2c0c0d2836d01e21032144c44308921c6a105c0f312920bc44a140f385fa134202dc33d0621) (ReplayFast.packedGroup 6 0x255c0a788b8846f0d5455f420590060dba04dc6bd147e18b203fc09b00fe002c36f8a0b0f49026e1c9809a83f304e4337409b8016069c04d807f0c62294204dc07f15b2002c56488030136002c564832d065e01fc27c871503ed026e56a807f80162cd436f81f900fe04cc04d41f980fe07e409e407f80162b2403f855302da0e4c1964201814e140a03fc0f703f204741ed800b15920cbc59a81a70dbe027c31080b100fd07e6005815b0a9d07de3568927112e23fc4f589f506f223520d7c1b7036225720d4c4c503f22472053c399014d041e082810b11f502ae1b989c911fe27ac4f281070ba501fe16f82b303d20a741ed8ac901020b2c30887ee805f0d541ca4021919a2512005c02f00fe1c6c05581370c4605bc58c83bd089e0dec5d18319025e2b9c1578aed026a1ccc2fe8a3d00f200840d4800b0f4606bc01a8754815700bc03f816f16320ef42278435026a0c64576820480ff0c64017813700fd026e141866e80ff08dc0178ba3034e1c6c055836701360d545d98b37071a105c27884bf0232021c2a68299026a095403f409b846e02ac38d81a7005e2e8c0fb82b50402113c3918087025e095404d420183ee152411b80ab06ce1c6c0d3802f08b604d41e2834b0dde2cbc08c808704aa21420fbc0ab046e2e8c2078835061e0d445978147095d02ae0d38237005e2e8c1c98135009204bc18d85490616113c211801b03ee02ac399836f09f22af45768715082e0d1c4d589d702320be41b441f783ee08021b7c8610d12195c38a89f6861700bc0d3812f00920e4c11b8ba306de0c2c57685ff076e13321b7c02f026a10d4102c54504090c6e017812f072608dc5d18a7d0976113c093832f0a9a13cc18d81470b4a118211bc02f02e205744688237106a0d4420b8119026a021c1e38850846f05c453e871b08a200bc21a8135147a0816344880a805f00bc219820506f61bb40174205863200bc21982051766069c09e8ba709e2153414b83f10d220aca102c02f05ea04f411b8367072e1a64017839506a2105c08c82f5174629f40a3820485eb2cbc099835107290a9632b8958846f2e8c09f817114fa1c6c4018a3d040b1a244f1892d120a1fb44e8409b89f20a92017c2370a9208140d383931746151421082f500f6057c1de809b045a11f41f883ef10060dcc344802e85eb0fbc18c8ba306de0e4c35382f5027a0acc0f486710842151411b85490e6a0c2c2464735873e2e8c1f8868906e6227446e86570dfd10862a2836f046e152410281a705ea0e4c5d1845b14a2108c21086a7056607a4246c71d0a050c6e0a3871513d627dc39a848d063508de1b78205034e0bd41c98ba307de04f415981e9046e13c42a644cd8e6e13e42af423794a21a9c0a38715010108160ae839302de1a9c0b8845108b21c6c17a8ba3086a151410281e908de0acc11b84cc840b192c06b827d0409218634489588fab24540a189a28d3722044aa837712a50bd638d8a3d07de0e4c1b7813d052e0ac453e846f10061f3c399873705ea1a6c1bb87d486df069c1b744f98e66195c37284f90d29217e11680a290bb1de43b684290ec91b0e12185028cd3268c48a89750d8623d203fcaaf00fe19a43724851967a2aba100c201097d1a5634a89528103235444b806f01010316062808704a9212e4a1890b04d624c211bca7d046d211e27c89e4908721ec37f88b286cf0d9c56b484186ca0d4a28ac515136520ee179898a8cb31b7c573846e873302d432c439789a60e641f68396906b286c2a6402f835e27444d989f713e227a44968101017200ba417c92d122a13e4493451592ea11b44d444ad896612b2055c515015520ae136826b137d099e48f890f04ce246a405c9d9120a274412e82048feb09d423847d581ae12143fa46cf8d761b8c21486ce8d7b088c316466f8cde1af23e7c889113a13e444b47a38d1224b23aac75511e90a9606b87270dea1bf415287048eab241427c88fe8e6f27cc4d784f913f5093612689b28e6b249c47f80358d5a00d2040c92711fe020444b45038a0619c417e864a85970f3c1654733944624f2398c3ef0dd91c8e0938b148e430c945ef43b783ee08041db47158e160f3c38a471f843e094a210c421027a0dbe08b8bb0803f0dbc00f471d83fe28da185cabd06151c6e0348b3a8a8b04642a2469186ca261225ac4b515b90836259820c8bef1a442fb432f86960cba376c3f107291b7e57e8b1d082d0e6626983988d9b07444cb412d975a2eac09642058f3e1e2c3ca89810f25006e102801a8d4b12d43ea4483890612243d1454596e6105a186c30d004d133626686a5128d13361598b1f099a1514120829f10a11a9636689bb05de26d217ac6a505fa0bd44dd425f84be23a2355c4c516ca24721c8c84b0722211a12fc93f04be24ba07bc11301ed00de01e803b006e22f2010c01d004102c635580b08d9b0bcc17c89d28bef1b3437688de83c7078c36f4293963e00cc2a2825909ba076c27e85f705251a6e34d82f505fa26f218cc35909320c6403286ee88df124423746ab816a1aaa058c6ab017202c443f46f7805600b40148868803f007c37b446f834e11bc20b432d87860d2c196446188c2162c4a846f3898a0e82378cac301ad162e2c58733090a1cc2377c34b13d9157e385855f0e45188e5bd84590ad5162e2448b968043)))) (q (q (ReplayFast.packedGroup 6 0x94c0e18a5b049e0ac40e88081177a044a040c00500fa01fc04c8b91041101fe03e803706320c9c202834b027e001420a807f0d12191203ec037000a027c03e8a61000a00dc04f807d034e100c20a8a77026a1a9c053808103d2093c1598213052e049c2fe814701ed029e09c8005026a069c2008403082600dc053818f015611d4152407d800a0d5c09f8401080610540028a7707ea04d409c8131023e1a9c03e85f7056605f40f480e906e2020632580810162035a04fc037000a08f414e809f14c203cc521854b1592079412784b900fe0ac41cb87fd0d120a4c4fb40f3800a027c0d3841514ee104c01b80f30272005c06b811d00321c5408589c8823b0a5c12240f3800a027c0d3841514ee00dc14e842d01ae2cac4e7810b003203cc0fa410b84fa1bf204fc415000a29dc209803703fe047c08e82b301ae07a404f8131026a1a9c0a6864b0162042a0a6c005047a10140b4814c83ff04d40ff409f807e02fc062809e83ff00dc39841f5849e0ac417440f394860ad411180f3080a07dc40983631021069e08b8a4481ef117c595895711b6226c07b8902829b2c5c14e81f710261ee43c684d91401044e591868913c5029e25c84b3166501f64a98ab7049500de0a68b4f000a0d54454807d006e033408980a7028e105411d8a5b035d044e002835511522ce40a68b4f00fa00dc0898365000a051c0d38415035f01fc1e341a7864e13b41e5414d800a0d54454807d006e11545a281138762103203ec00506aa22a459c807d09222b9c57e407d800a0d5445480cd0732296c01b8113169e01fc03e82a5078d01f611183b5173201f2089c00506aa22a4066839914b60e7c59c837100fe057c09f81350d1206ba01bc569026200141aa8b3911520d9420284031606093c15881f5010e07fc0f4813f04622ef40898041029a07240d580cd047608e41e4839f06e20eb401b820b040a069c37b8107067203d459180af112108c62028403000a0d5459c88a906ca2e44124824f056208c4174424984462852122c2b3018a0ba2118cb0304130944172400582720012100ca89012103a62c885930b062a14100811b01d222c2100c8710af621da0e3c36d078106be124889c834f225437f88d281d316442c98583150a167c07440f381e60b2a0c7cb310932123c0e3847c82170a6c4a940f384622dfa055c401082a104c1e3847507e212b2053c3b3063500160028113014e18e2002c131076e06bc0d381350c322ca41fa840f014e1864100847f000a02ac34d8263127902ae20780d7015602c45068b9102160bf407940b184fa2c7a055c88d13160ddc13140058162186449389ab1392225c4a988ff028606ec14d80d100da20244ee84010afa0a5c055859d056618f40f4896b000a063a100c5f7016211fc104869b06e618f437b82010cce0f54122866101e9098e27b80d70ff20e843c542098e1a1c3c37986fa834f04d40d7882f0e661cdc05887cf0eaa01b45e0857d034e15b42ea84010d5a08241f88262876f06bc09a86ec835f029c5a783b7026a029c20a81af06aa2bcc1e382a506f6003c1d883c5035625344858959110224f447783390cbd0a9634482a4878f162c32241af882a04d41aa83e30636017c1e381af0dc90f1e0d786a111e90f163d18689028a27f21dbc48f15e22cb40e38a5a85e302a41784153816e054a1b1c4d906c50de619a8378865f0414197439b816614821ccc1c30e3d0a2621e8288872705b442f40eb81fa03aa000c10300010de60598824865f02bc28f42f589ae163a175c931121e050446042378da6268a105c8dd113a0044360420192c60cbc1ee898a814f0a0c053410b81ae1a5c17587f881e70ddc44440a7814e059c0ac816d027e082c11b40a7826a04c4079839f027e029c0b4820b0215029e1cf813f0bee06bc05340f382620de409f820102d2101417a837107b607dc34d80f30215080608f820086f305740b88ba3027e06bc11b436f9132240446c892908ba15ea1b4c16906b3082c340432f922a1f9c47a432d8886269a17ac20b05ea20ec4d1431b81822e9a18cc455078507f60fe88de8617134c352839a85eb22cc49d8937074e210a14dc9f511fe2f04493426393d2211c4d3410b931624f408580a7814e2224463851f1279092e34d820484931bfc46e4237931623d44d187ed1229081645c86ff110106be05386c2834f27d42cd89b0830f263423440f7820a129a062c24b049201aa04dc7dd08521fa2005c0f7001501fe1ac86328017002c318809b00fe06bc38d80c48137002c0d381af0136061c5648237040908c60a48145116106be03f81870e3604d40d741f78c2215bc27541e385ee274205cc355166d02b605680b9118d06be51e866e834f002c0c3807f050604d459a86df0cdd061e097807f81ee01fc219826305ea01fc00581870cb2026a0c3c29b061601fc0058ac9091e098c17a81a70e361b7c32c846f042628fc10f832f174e07a409e8a3d0d5a07dc11886a70ce2192c0c385f7035e078a131c07f08660c2c17a800b00fe069c1318551063204f45598a51052e2b9c1594319801601fc0d382630aa20c2c09e8545052e080615981e90401098e278826286172b5417ac00b166a1b7c03f843305ea047408f813d00162cd40d3871b147a0acc0f4820102da154c04f42f597660bd403f42cb9216) (q (ReplayFast.packedGroup 6 0x72c09f8159025e056c09888c7111207bc11b40a580ae245406888f4802723d41988355069e0d244d689a71352042418383a707f2004a04ac01b02f9024e00d8816810b04cc4d74083964a05ca03cc12f1111002603d80ff0036034440b8009015e15dc4448583026a15ec1ff80c5135205b40d2401f978223d2001c9ad003626c4001891507f6087447a400391ea03540bb80710006231c00f808311122dec58c8135151e29a403c4083803626bc4d68003118e0fcc08680af0e420dc41bb85eb1355000e1f989ad1362043400d80a905e2205c2c880031512054c04989ab073e0e9c1a780c713522224184872106e22b4a039c91507f60872038c11f00e204d4314899c80e3222403889ad021a006c4d780af02fa164c54289ab068205cc2f788c702de059c3584071935a043400d8889015e23d4390888306e224540b581671362231c27480e680c723d40248bc11361012600d837b02e2231c4d180c5026a01b4444401b827e05dc03186e5122a05144d8837b1356025403d809d007223d40688a2900c6245447a80d1003622240bb86e5028a26c41bd89ab012a04fc03d809d0faa21544298049135e04e44ce807113661c642be858100e6169c1b88375134e03a41f689a909a226b2039c56d0bbe02141eb83d9010607ac26d8073132101c60dc81b312c607044ba404980c6245447a80d100362224052827302ee1b940a289b106f626ac04a813f00f602740a1885510a6109c09e829d05fe17341bb83250e3217942be83d707b215b426d839b01061324038401b80c624540a289b102ee1b943ea813f01760e245bd8b8b0bb608b411588f5135225d408781ad12c6006c024837107060cb2087c063122a05dc09f86e511ea03440a289b106f626ac04a807b013a00e451440a582ee19bc0528135111102960318915028a26c40bb86e5027e19bc3ea88f501a204e44d7898b06f626ac04a807b013a00e406683771452033c13d83930bce2efa04ac341066a0cec4d689a9134e0ef4200834680c704fc3248095136205240a588c71346007e06a8aa302ee19bc14b81390db2007c2128a6907e610b453880630629025632489ad014a0fd420389a911ea00ac04a8337007a033408785f0812b02dc05780a91356222404a88c6821f206c4c580cf146607c2082c33d066e269c4d483090bb1029609f80fa813b029405b809d076626aa066c10511e9032633780590189007621980cd056207843058a2d0392021c00e8231044a0fca00ec4330562047c5168087003a2c3c09e401d810e10cc1ca8251003a0784158811f09a6033425f8613145a089c0f38127021e0d9c1fa83f10de211dc06481ba821f021c219839506e204f406481a7148a102408783470de2271444588c906f2270a087c43508ee069c087854b03890896219802f088a11da010c1770bf60be401040cd89720ac412881e7019a10cc30a40cd945a089415881e10c160724066825284a3078415880871269011e2c88411008e05f2125c6070b250926460826b116109160208aa484770f8415d828f0bb908e61f089ff054610f4254409b8136035a11ac5350961027e26385b08137115c145809f094a115c21a828b0fa2150c04d4191853e045615e811483130b0c15e82c90f5a047c38040e385ae147412b82ab04ea08d411c84a1154214e424d8a4b0312193c32a80e30b5e16d42e78b1104ca156c50981b5030606442bf871884730b5c28e86410c76191c2da89ff0b9e2bdc3028145142508d613a82ab14020bfc24d8b630b95043e087840884630e1c1bf84be843b040c0688b208417273c4a181451235071e4f08949028a247a0e2c1c5038e0714144843908821c42104c2c104f20aac12b826503fe038c2f640a7857a029a102c9950f5d080608280f483ff145c57a41f58cf61d2a0e3c289038d079619b85ee837727244e588fb12360d040dd41d185ae1c92013c1e7004d071e3ff84470e2506fe26e81be83870a8c14841bf857228ea0ddc0d10bd906de39e87470f0d06c627a8234831f099c134818e835f06fc0d881b712b5033e067852c825725ec415891e804f04ac013418f84da25e20b1c0b702c5000601c800083130b0c28e8a8d16a1061e15e8b40829b1e9c06b412388a22cd208ec4c3030d044e1c8884882170adc12d84a3093a127c1fb85b3062103de13a852481e7136435540cf836206ec4ba406d819e01b415f82010aed019e0338b4c81d30c245ae40e782920cba062c4e7133a0bbc4d140b184d2039a055c9e1028624aa038c07300e2180a053c2c30f5d027e3f58b470fa5026e41987e1094a1f2a04bc83f0fca12943e6409181361f5a040c923125a11b4487402f86a200ba03fc03f008a0f0a03ec2df162d00de15c884c8033046c2b88090800b001403e80190802104c20a807f007e02fc1df83b90aea08ec0e48037043a025c06282b3024606241f8830c80ff01f400c844b08060204002807f034e0e7c1fa8147026a04e4053855f06dd00de38e824e803301f4040800500fe069c01b8413082a006401f80bf0aea08ec0e4807b0656087406282b3024606240e38323004d006620a8413000a0f0c00c8405064e06ba040c00500fe01f401b808108a6104c20a8139002e0472040c00500fe01f401b8413082a2e440fa82230786011408e407f80fa001403f8099017e) (ReplayFast.packedGroup 6 0x23d400d800f1352015c48a8bb7135a0cdc32d401b8006029449e400f800624f400980a5000624f403c89af000624f405e88c711ea000c49e8057122a03f406c80830afa26ac2b680cb06920ebc190811a8013000c49e8057122a00244d68103014a23d400f89b100460ff44d48013135e04bc05e88890036003a011c8f5000624f400489ad00ae087448a401f91ea00244d68003127a015c039401b800624f40658057122a0ff451389a8801300244d78013800614a2007c9ab0106231a004c003127a045c0038009169a26aa004c0070012262c007899d11ea097437e400f800604c449e4009800e000c49e80090e160ddc44480c3144100262138003127a045c02b8915025e00bc2d588f4800705dc00480130e9e26bc00189ad11ea003c4d58009111202bc066801b07da269c1ba8720802723d400789ab0012222405780cd003604e44d783770e41003e00189ad001e23d41aa8009111202bc0148007019a006c0bb8013118e00fc03d80c106f606944d889a9003e245406883ff143e162401e806b023207e200fc007000615a44d64013801e00244448003135a001c00d8013122a2e8c56c80d5073a26c41fa89a9074e16542b985d105b200ea009c009111223d40578820801f23d400480070036000c4d68177027a003c48a8ad9000a1ca2007c009111202bc0244009800626b4003800f163204dc47a8013141a2b6448a801f06f600244d8401f800626b4003800f026e2c640098a0d15b2245447a801b135602dc4414013800e23d400189ad0036004c4d580b7102e03442b489148027001c0078137135e04d405d83890036031429e838d0abd003e00189ad118e004c1cf800f13620e9405c89aa802723d446380a9019a006c194400f91ea000c4d68ba3122a034446380a90125000e47a8003001e007c00980c4801f02bc0078888803f006c0118059003d008e00981770cdd004e47a80d7026a2224057801b0026007e4418914802704d444480af0052000c00380cd0036198439080dd027226bc1bb89ab020a17bc07a83f504fe1ba2007c0070152231c03b809c8007001c00783f513620fec48a840f02ee04440fc8002801f103c00d8003019a05dc0078013122a04e406440138036004a007c58d0b06169c0234007827e001c49e801f118e00b448a800f135a008c44480af006226ac0b7807113620fec01283df070a269c19e85ee804b003c4d6802d122a007c463816f13620fec003893d00462224057813f03ca26a2011c023006226aa011c01f118e00e41fa800f135a00b448a83fb13620ff44d48b83134e008c2d083df004a0dc4182805a8073001c49e802d122a03fc09f805f0b061644034801f118e00e402f858d0b4e003c4d6802d122a0f7c26889a88073017c2c685a70b12003c4d68007127a00b448a80ff007201c4030804b0821017e0168915027e004a011c02d122a04fc2c280130b0a017c4d1802d122a018c13689750046164c00789ad000e24f407f801f118e04fc1fd83fd136226a41de856b045208bc032806989c626aa032c38107bd018e00789ad000e24f4016891501fe007c463813f01ce03b202fc01f02da231a011c007127a22240578593005a245407f880e801f007c4638023006226ac00781191316007c4638007127a0bcc0b689a2809303fc1258094806300b448a88f501a2001c49e80b7027e205a016c01f02ce231a00fc007127a00b40b4891502e226c4054801e805b00c401689148063001c49e808b027e037c07f8175018a04e409a88f5009226bc44489ab02e611cc271402d800e008c30b8358800f001c0ae89b0802715ec47a400791ea0564463802d13560e94056815b1346004c4d6811700ae2454011813f01a2001c4d48045069604ec5ea88890b2a15cc2c380b100be262a016c15b134605644638013135a045c02b89150046032c1aa86c700d625d40cf82150ce9004e0bf815b134605644638057122a0fec2078435004623d406880311356032c009806b0d8e09144ba819f042a19e2011c023005a2224097813504e619ba016c02d122a04fc031815902b6231c4d1806d11e9018e09f893d015e220c47a406187160e3c4d58163134d00f601e81ab14e60cdc19989ad00770fb44d3402d804609cc02b83688047262c063893d00de26ac05b81d30046018c0e58963005a01840348065085e25d401d81ab027e0334539859709c501be0118069166e262c0e581d3004622ec12689a700c626cc030806900ca10bc4ba839f07ca0dc403789a9060e0c4c18f406f9316074c01181cb00d2018409f80c7127a018c4b1802d00ca10bc4ba803b03560ec446380a9019a03d2031c9b306860cfc4d588bb134d008e4c581d3136601bc1a189ab0046031c49e8889015e05a4031891480df04fc0d5898b00c201a4032842f12ea00ec0e58963005a031c49e8889015e03d4066893c8047031c49e8889015e072c4b1802d00c201a4032842f12ea060c01d81d3136606ac09f89a30046231c037891501d226b408680cd021104361a1833f067226ac4d389a907620c242028bba821302bc4ba803b01e903a6086834501e901be09f806e81cf0fec0b789b080df037c030806900ca10bc3344023815e25d401d89b300de08545cf85730b46066c0ce826d08d6145448a8023135a04342b140c780c201a4032842f12ea))) (q (q (ReplayFast.packedGroup 6 0x14a032c82d0e9a063441e406380c605a44ef406381de055c0314027804e1f32031c2b512aa16e41798a7713990066299801880c3093c0fa800280bf0c3c1e686090bd2140200fc2570a66145c07283e703fe16cc52b801f0c4d016e02d80ab12ad016e0a8814b121501660e6848e80030a8c12d82b704f2145c08584a3093e16cc2e5862f04e20c0417f848b016a06f41a2800080ab00543b1401984b60b341f3829500320f9c5ab40538c2a021c352404f91fa09844b44017825e081c1068283146607342478017009e010200bc207041a28cc0e68113002e01461558040802f005c0a6404f83c6000a025c20d0a95006e127801a80930acc0db8040808f153c22c84ba808b25940d789bc805b10fc0164043831e04aa020c2830de226e2008c1e9002100fe120880c80630b441b0843f08ca142c282850d0bf100be018802e804b0adc13a8a86803b034c20e400d801a2df200cc43b16d9005600a87dd003a1fa43ec8b5b003100763f487dd007600645b8802280331fa41b887db158e2c4c5c880910fba008c3ec8a070c7617d439540158fd200540908022802b005406b87850f6218a450286410b5e16d42f98519110a0d1410440158f0a00543d840118486004200bc4830f3900561558af9153e2812008c24f0005001e0038024801f001c00e400b800e03c2004c4c30a6d001e004800f000e013c0228043007e014c02a83e507c60d94005899b000600440cf84f5142a2aa421a82990d6a011c35940118c4a19cc11f868280170024003804f00aa0f8c1f2800f00a6004400a84f504a628b40058002802b0d94022803f145e0f2c35a86b308161f8c21a84d9098a14fa008c3650012001c1e68045008613b451784790d6a1acc205847f01e5003e0048007009e01140218055057a1a3457f85bb0caa297436b83e309da11f2005c6b3048219da004c6e7000e013c02a800917220f8a004c6c905da1b5c02980550dba002c36a849309020102003c0110dce011401f801700122104362800900221b7400a8049010e00fc022801710820dc40038019001d0126027805304aa198c001401983ee016c22f813f003100263718017002a1b7426286cf00121b1403f84f500a210d415a8ae30091002600a86cf0dba183c00486b8802f019436e40158022005c35d86dd000e011401f80090d8a0dac1a9867c80130dc400a81e90dba131c003803f001e011402181f700b20d741e7843510b627ac025853b0b62002423f846d08f619fa025c4d90a62187430d828513fe01d40c28995171e137c0d182bd0b460772004c045007e07dc21a86dd079e01640308371002a07a42638007001e010c11e8247033e0ad40048b8f00962ae432886c101fe0bec300805b13ae16c4101848712d5005636e8007007e003c02780450086005402982550112000c31282430362067c33681f700b6002402586c080b7011401f81f3112d011e0278043007e014c12a8003033e011c15a82ab06c50146022803f097a0d4a008c01100ce016c028804f008a00fc0298055027e018c0964011802201a4022803f001e012c0fb800900bd01a602d8011008a00fc007805f008a00fc0fb82ed00d61bac359866508ae0b8403486ca80d7008c00382e10cf901060228043008227c431583fd010101a634181550d45016e02d80690cfa0bb436b805b0d3a00440218ae080b71a7417682df05ba01ac375868303321994028804f008600fc020805a80d70b74032c0070cf900460328011057e1a8a008c065056a0bb40298055092e0afc1768043007e1aa4008869e80cb0ad4032867d00d312f425b8a6c80cb019433e82b90d5d019e362802308b201fa008c4850021019615a804f008600fc029819f097a12dc279865d097d018e10d86c480c300fc007804500822e04491405f93ba0e8c4ed405b83020baa02cc03f001e0114021897d074625fa025c03f008a2ae400780410d2a05041d1892280931b4435f8a4f09be139200bc4310242005a023c66b04861a4a003c04f00a6084c12080068077116459a803d107a00ec01e87e5007a011c3e688d71059011e3ba803d807a1164025403d960e13c422c803d008e0164120804880b31d7c12d805785462902025c2b50aa5012615184c5057214e40ed84dd0a6a190c31d85a90c020f840ca84ff1562022c1e6835a808f011c22c8b350ef1011e109803d0fa21de412087f50f3d00f601d87e90076116401e8ac90fc500f601d87b101ae12143c28a6f110900ee16f8ab48073136c1ae83cf075500c63bb8788805f1ddc3d5402d854608ec31d891c804f0b0415b8706804b026422a82db0252079c01383230d09008e39486fd00461c143968b270c760f841538a250e05008e37e802305621cb4394870301ee2c9c37c863b14d627fc4ca872e80471bf406b86f50e521424393401f89562db2007c00f11960144029828080371cec001401385ee000a007c0430082092434e400982ca0c72003c2530007000c49e8085000624f402b89150012001c4d8814f118e23d40688151134605844c582a1045a25d41358101019e084c097888901b603642bb85810b06159c2e380eb03420fd41ff843b08d626a421585c507620fa2003c013135e006c001893d00ae2454003812f11ea222407e80d90afa15b400788c70106046c4d5837100cd003e001893d000e) (ReplayFast.packedGroup 6 0x17d41b0843716d9005600a875f08c61ec200cc36b024e112c3148076802b03dc3b181d500490046291884e801b211400881210fa200340088021004600541ed80fb16ce207200acb1b0023209c006881d0fa200443f48015004600f43bc82e1056e00a200ac02d0022008c01e8b5507b61fa426e835f098e216c314823480231fa42918018801b00441ed8b55001a00b42638b53004e00bc01182e3002a0b043f488590b6e1de2017c00d0ef21fa412087a90fa2085c4cc8836804f0d741af8806802b1f2401887ba8023003401e8070801b2e44013802d002a2b1c3e888110dc2008c3d48827005e096c15b835d002218a4586823b0b8216fc2e185ad0bc616d42ac8039083e0ab4046850707d607b4034827104de060c070800c80631ecc0188760805f10fc413402d8ff200bc01687fa8003145c13c800704b60adc24f80010216128c2d985cb0c5e09bc180848b036605ec2bc402f803a005c3eb802f0026096c01182bb00ad00be090802f00f218ec1f080170fae00cc5c9876480671d5c03a81c2805f2b1c3f88123002e1f5c3f98b690f6900b600e8189005e008c08f802c805f00b4093802f171e19342ab87f9164e1e2a017c4410fe500b63da87d70ff20d343c5402987b62d544ee4021879a0084566806680432c6c58f8121003a2d54262801700660a9c29c863b07c22894009401f85762b12008c0110f3d004e011801d002e1f443d8877f0576131456240118f2a00b43c6400f803a0ac40088051002e211400787f9001e004409380d70a261364413835f00260ad4525864f0be62ddc24488308027209c2898017023e008c55387d104ee0b5c00f804d13c2194c40e847f090a117c5798716802302443cf40098f321e74219800f0912130c00980110012062c23485d70c3e00843ce8041005e061c4b04021801e021c2698ae9047a010402e802e8027130c3ce84890866021c14e802108ce11a4187818b072a0c2c1e6823d0a02187c30e85f30aae004a010c29d098612242eb8a970c8218d4009c53909161e02004c4c30f3a1224219808709a600440c58a3308d2175c30f8009079a18541ca8709096a18f411e85ff0ee2294c3c740098f3a1224261818b08d2175c30f8a33023a002428084d509ba08f402c8a670bfe1d6a008c489010e081c293820f047a017a001c1e90486000c2488049002e29dc00882b5023e04d409880230c720b24160805b00da051c3c182f3017e1b344fc85db06f609ec0fe806f006a23ba008c1e90486000c04080230092005c2488a770c72049400882e7026a04c44a4891f112223f4083814700b605ec0688029017e1b3411089f90bb60dec022897b008625a43568183168500460f480110486000c04084910c72008c53b807f00820aa40098781043e088c0108a45109500fe5778a0c802f005c2fe824f056200fc03f8778802f049c2fe806b008e00fc03e8017009610d4027404b856204dc025401780f60ac4020807b007e01f442e80830562005c4aa408385f6000a035c13f00d501f600e85fd001e093c585800280f7047c01f8023003a1de43af87390eb20b0453f4047808e000a027c7790eda1d94003844c808f007439d824300e500fe023807b023e008c02782830de200fc07d820a809f049c22d4047803a01ec1098b1b023e18c402382830482000c57e84c101f2008c378804e80f7084c03e8b91003a0a0c01186f100f6023c05188ca80f72044162878c807f008c10980a1171a232c001808f007d019600381a88077001c30640278bfa2c4a012c29f00490036015800c803b00ec00e82c10f9900763cd8083004e20f403d86410b5e022c32385cf0c7617d42f986430bc200ec04487e50db61f3413a8257162201a450982ff02f205ec0da80650fee0d7c00e85650432286406b4065801e0192045c83d011210a43fb87e5001e1f3457d8b10804f00ec1458083027e1f340138adb0b76191c03dc83d00f620b2042c52f0efa158431d403b8116008c0498ac70eea008c08f8023012600ec3f28089107a0214231880c8127008c06b811f012d0246158807e8117008c40c811f01221f92044c08b0fca022440c80918f9a035c085883c8117049c41140899046049c5a9808905161502044c09701ad021641e84cb1059020e003883c809f057c2fd40138c5223f414e81e7009e26fc17c825d129204bc5658013000e0eec4c78740809f0a7400981e7000e073c0418193009e1d04157898e81070a7456540138506004c4df4081823e012203fc0070081013e027804080f7001c5504079800e247203bcb4b0081016e02d81c680e7019c01187530e7e038c3a14067809213842fe8066800f0aac03b878b099e01e403b80730c520aac14e879d00ea281c31d89ff0f421e542898419141e0b1c4c987930f1a1d64003802280f301dc15580790f16153c21a82ab00e601dc03a8a070c7617d431b879480f31bc415a82ab0f3a01cc03b807500f601e4283850f07ce01fc1af8a070c8218ec2da85f30bea14ac20d840f086a1dfc288879280ff0aac03b878a80f30aac03b807880f70aac039879480f30b3c3c540778c52003c59e40758f1610a43ca4073824e18a2038c2e3177901be12f80b303f61572036c91b0286250a035c11f004501a612b8a7880cf2cfc001405389b62a5c300846909f6294c0c583cd047a)) (q (ReplayFast.packedGroup 5 0x84c002801b001e1fa2004c1210426001400d800915ca035a004c2b90f561e443cb80091739002e3f487a908e1002615c81db0ca2193430085bd170e0a340044005800e2474005863b13fe00144ca811f002208e43d84011810200440168433000e247432184c5001618ec4ff8005132a1f2c029848902421f1a008c12100160014003891d0c7627fc4ca8a590f8500160408015000a04fc0038011123a19042d786470b9e002c26d84c50c86180427e806507a20f4c29d802d023e021c26983cd086616643e9806904ea2c44012802b060606e435b8200800b00540408121002220a4003891d0c8e173c32085af04820014214802d023e021c269877b0fd6077c01287d2800b09040408021005a047c2198121002220a40058007123a18ec2fa863f0082207c3f580050136018c204402182420044414800b000e24741b081e90c8618042f185e109b6131409f83cf013e0df423f86c107520c5c3bd883309de120441c401580221e82004c0090059002e0178011000e010409080151052131448e86430c7616a44ff89950016009c0308a4d06c600ec158851b0052008452d81970eba06fc10240218d1e0b4c3b4400b8242004400a8829005e002c0088121002a20a408f80a68017001c48e863b13fe2654526851b0042002c3df402f8242004400a8829000e247431d89ff132a1eda014c76f050e1f8a013c11f030d008600384c5092a00ec3e24015823e004400380150fd6247431d89ff132a1ec200ac011000e0104262828b002a000c02480211646009c1438b5e804f1d643bd834d0ebd008609f821301322b9c0168429026a008436081391131008609c88d8802b1e34003891d0c760f840088aff057a0adc3de40118242001c00b803d002200543c687d9123a096431d83e1006e1d9c563880116d21ee200ac03d1009004600b8121000e005403380210c8218ec32380110b5e0f842e7802d010e134c3ca87dd04b200dc3b681df004a1f0a010cb270f29004600b86430c8218042da853b170e08f402a87950eda13cc1708ac703be1f0c1198815056e004200ac07906c2136c00b8007098a14bc32180150566215c3018021004e118c0ec8738804f1d8c0eb8744804313141b084db0a5e180c00b8ac700421d143c287db07ce02143d8402183b21d241f3849d0e8500563218021005a021c00a402183d218042f185e106c2136c262813f079e2e1c04f842906fa11fc36083ab075210d418b8aed166a1dcc17a80d6802b002426986470b9e18ec1f086410b5e005c00384c500422b1c00a40218012134c32385cf0c8216bc00b84c500421f6c231876b03be00943e040218c76) (ReplayFast.packedGroup 4 0xe8009000202440014001801a002c00480050046000416480070892111c007877f0f721f042a3803e801f00340038001000a008c22384490fb600643ec40078012001c002802300020b241b1400d80160024003800500460004164836308821f0a005c00900021314002802303a219342ab80070a71002600080090fd21e7c0c887d08013049c004800100061e5c3e48191001e1f7a004c009001e000a004c001000a008c31482d50fd1000e00180090ea1000e59e80028013001403980070005000600280230016004c160801100121314562800500261a2c34380010f390026005801100120034002801300460b043cf8275053e155458685bf07c216bc2e4877905fe090c3a884d3010e077c0124011801600243f48005002600440168785000e008c1608b2701ee09d453f86410c8e1d8c03985af0b9e077c54c4011800a004c02a80f70f09002e4228009000a008c26287a1003e1faa004c0050012001c0208003056201ca004c0171089000e0018040800b0024008800500361e7c3bc8241001e002a008c0050102047c3f4800515ce047c0068629022a1f42004c005001221143e8811f0fd218a408a4009801200141088778801300141208009002e002c3cf40098012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16515 : (runProg 6 (evenMask 217) (s16515,get4 s16515 0) p16515).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h48 h64 h74 h77 h78 h91 h96 h106 h112 h120 h122
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u13 := (R u77 Z599 77)
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u128 := (R (R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124) u126 126)
  have good : Claims4 f s16515 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5718 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1118,Z2220,Z3749⟩,⟨⟨(R Z249 u14 14),(R (R Z6792 u64 64) u128 128),(R Z249 u14 14),(R Z249 u14 14)⟩,(R (R (R Z1441 u90 90) u91 91) u96 96),Z2667,(R Z4238 u120 120)⟩,⟨⟨(R u4 Z554 4),(R (R (R Z7169 u64 64) u74 74) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,(R (R u32 Z1629 32) u64 64),(R Z2884 u64 64),(R Z4954 u91 91)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z7626 u64 64) u128 128),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1954,Z3420,(R (R (R Z5325 u90 90) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5818 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,(R u77 Z2325 77),Z3829⟩,⟨⟨Z332,(R Z6886 u74 74),Z332,Z332⟩,(R u32 Z1502 32),(R u53 Z2724 53),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u78 (R u77 Z629 77) 78),Z7275,(R u78 (R u77 Z629 77) 78),(R u78 (R u77 Z629 77) 78)⟩,Z1790,(R u57 Z3014 57),Z5028⟩,⟨⟨Z942,Z7658,Z942,Z942⟩,Z1982,Z3498,(R (R (R Z5402 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z5850 u48 48) u112 112) u124 124) u126 126),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u32 Z1191 32),Z2417,Z3876⟩,⟨⟨(R u68 Z367 68),(R (R Z6970 u64 64) u128 128),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u32 Z1559 32),Z2753,Z4524⟩,⟨⟨Z710,Z7442,Z710,Z710⟩,(R u4 Z1836 4),(R Z3233 u64 64),(R (R Z5086 u90 90) u126 126)⟩,⟨⟨(R u68 Z999 68),Z7706,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2024,Z3594,(R (R (R Z5474 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z6725,(R u68 Z169 68),(R u68 Z169 68)⟩,Z1305,(R u57 (R u53 Z2512 53) 57),(R (R Z4095 u48 48) u112 112)⟩,⟨⟨Z499,(R Z7042 u74 74),Z499,Z499⟩,Z1599,(R u53 Z2818 53),(R (R (R Z4667 u48 48) u112 112) u126 126)⟩,⟨⟨Z739,Z7502,Z739,Z739⟩,(R u53 Z1885 53),Z3352,(R (R Z5220 u91 91) u126 126)⟩,⟨⟨(R u117 Z1058 117),(R (R Z7795 u64 64) u128 128),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2080 u112 112) u120 120),Z3675,(R (R (R Z5566 u48 48) u112 112) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5731,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1124,(R (R Z2238 u105 105) u123 123),Z3776⟩,⟨⟨Z277,(R (R Z6828 u64 64) u128 128),Z277,Z277⟩,(R (R (R Z1446 u90 90) u96 96) u124 124),Z2677,(R (R (R Z4286 u48 48) u90 90) u112 112)⟩,⟨⟨(R u4 Z561 4),Z7191,(R u4 Z561 4),(R u4 Z561 4)⟩,(R u65 Z1689 65),(R u57 Z2922 57),(R Z4977 u126 126)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z7641,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1963,Z3427,(R Z5339 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5822 u48 48) u112 112),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1167,Z2356,Z3837⟩,⟨⟨(R u4 Z339 4),(R (R (R Z6900 u64 64) u74 74) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u32 Z1511 32),(R u53 Z2729 53),(R (R Z4360 u91 91) u124 124)⟩,⟨⟨(R u77 Z637 77),(R (R Z7289 u64 64) u128 128),(R u77 Z637 77),(R u77 Z637 77)⟩,Z1813,(R (R Z3074 u58 58) u64 64),(R (R (R Z5038 u48 48) u112 112) u120 120)⟩,⟨⟨(R Z967 u91 91),(R (R Z7672 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2000,Z3540,(R (R (R Z5415 u90 90) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z5858 u114 114) u120 120) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,Z1209,Z2421,Z3880⟩,⟨⟨(R u68 Z377 68),Z6989,(R u68 Z377 68),(R u68 Z377 68)⟩,(R u32 Z1563 32),(R u53 Z2757 53),(R (R Z4596 u48 48) u112 112)⟩,⟨⟨Z714,(R (R Z7460 u64 64) u128 128),Z714,Z714⟩,(R u68 Z1851 68),Z3257,(R (R Z5158 u48 48) u112 112)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7722 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2028,Z3614,(R (R Z5486 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z6734 u74 74),(R u68 Z173 68),(R u68 Z173 68)⟩,Z1347,(R Z2582 u58 58),Z4124⟩,⟨⟨Z515,(R Z7076 u74 74),Z515,Z515⟩,(R Z1603 u96 96),(R u53 Z2822 53),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨(R u77 Z743 77),(R (R Z7538 u64 64) u128 128),(R u77 Z743 77),(R u77 Z743 77)⟩,(R u117 Z1909 117),Z3373,Z5277⟩,⟨⟨Z1076,(R (R Z7817 u64 64) u128 128),Z1076,Z1076⟩,(R u57 Z2100 57),Z3692,(R (R (R Z5570 u48 48) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5736 u48 48) u112 112) u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R (R Z2264 u42 42) u48 48),Z3792⟩,⟨⟨Z302,(R (R Z6855 u64 64) u128 128),Z302,Z302⟩,(R Z1471 u13 13),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R Z4298 u90 90) u120 120)⟩,⟨⟨(R u68 Z580 68),Z7227,(R u68 Z580 68),(R u68 Z580 68)⟩,(R Z1734 u42 42),(R (R u57 Z2929 57) u58 58),Z5003⟩,⟨⟨Z887,Z7645,Z887,Z887⟩,Z1969,Z3469,(R (R Z5371 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R (R Z5841 u48 48) u112 112) u114 114) u126 126),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,Z1176,(R u78 Z2383 78),Z3860⟩,⟨⟨(R u4 Z346 4),(R (R Z6916 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u78 Z1534 78),(R u53 Z2736 53),(R Z4406 u120 120)⟩,⟨⟨(R u78 (R u77 Z681 77) 78),(R (R Z7422 u64 64) u128 128),(R u78 (R u77 Z681 77) 78),(R u78 (R u77 Z681 77) 78)⟩,Z1818,(R u57 (R u53 Z3116 53) 57),(R Z5042 u114 114)⟩,⟨⟨(R u4 Z978 4),(R (R Z7686 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2010,Z3568,(R (R (R Z5424 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z5869 u120 120) u124 124) u126 126),(R u68 Z161 68),(R u68 Z161 68)⟩,(R (R Z1232 u96 96) u120 120),Z2443,Z3884⟩,⟨⟨(R u1 Z389 1),(R (R Z7015 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1567,(R u53 Z2762 53),(R Z4640 u124 124)⟩,⟨⟨Z724,Z7477,Z724,Z724⟩,(R u68 Z1859 68),(R (R Z3261 u125 125) u128 128),(R (R (R Z5176 u48 48) u112 112) u126 126)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7732 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2036,Z3620,(R (R (R (R Z5492 u48 48) u91 91) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R (R Z6747 u64 64) u74 74) u128 128),(R u1 Z181 1),(R u1 Z181 1)⟩,Z1364,Z2649,(R Z4174 u120 120)⟩,⟨⟨Z532,(R Z7107 u74 74),Z532,Z532⟩,(R u32 Z1611 32),(R u117 Z2846 117),(R (R Z4722 u124 124) u126 126)⟩,⟨⟨(R u77 Z747 77),Z7568,(R u77 Z747 77),(R u77 Z747 77)⟩,Z1924,Z3384,(R Z5288 u120 120)⟩,⟨⟨Z1090,(R (R Z7832 u64 64) u128 128),Z1090,Z1090⟩,(R u122 (R u106 Z2176 106) 122),Z3729,(R (R Z5673 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5798 u48 48) u112 112) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1153,Z2316,Z3823⟩,⟨⟨Z327,(R (R Z6880 u64 64) u128 128),Z327,Z327⟩,(R u77 Z1487 77),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R Z4306 u90 90) u126 126)⟩,⟨⟨(R u68 Z592 68),Z7244,(R u68 Z592 68),(R u68 Z592 68)⟩,Z1770,(R u57 Z3010 57),Z5011⟩,⟨⟨Z935,Z7649,Z935,Z935⟩,Z1974,Z3488,(R (R (R (R Z5397 u48 48) u90 90) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5846 u48 48) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,Z1180,Z2413,Z3868⟩,⟨⟨(R u4 Z353 4),(R (R Z6945 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u32 Z1555 32),(R u117 Z2744 117),Z4484⟩,⟨⟨(R u78 (R u77 Z688 77) 78),Z7428,(R u78 (R u77 Z688 77) 78),(R u78 (R u77 Z688 77) 78)⟩,(R u4 Z1828 4),(R (R Z3180 u58 58) u64 64),(R (R Z5066 u48 48) u112 112)⟩,⟨⟨(R u4 Z986 4),(R (R Z7696 u64 64) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2018,Z3579,(R (R (R Z5457 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z6577,(R u68 Z165 68),(R u68 Z165 68)⟩,(R u57 Z1242 57),Z2447,Z4066⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z7033 u64 64) u128 128),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,Z1573,(R u53 Z2808 53),(R (R (R Z4658 u48 48) u112 112) u120 120)⟩,⟨⟨(R u77 Z733 77),(R (R Z7488 u64 64) u128 128),(R u77 Z733 77),(R u77 Z733 77)⟩,(R u68 Z1864 68),Z3337,(R (R (R Z5201 u48 48) u90 90) u112 112)⟩,⟨⟨(R u53 Z1032 53),(R (R Z7768 u64 64) u128 128),(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R Z2056 u48 48),Z3642,(R (R Z5535 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z206 65) 77),Z6779,(R u77 (R u65 Z206 65) 77),(R u77 (R u65 Z206 65) 77)⟩,(R u32 Z1401 32),(R Z2662 u113 113),Z4220⟩,⟨⟨(R Z544 u91 91),(R Z7126 u74 74),(R Z544 u91 91),(R Z544 u91 91)⟩,(R u32 Z1618 32),Z2878,(R (R Z4930 u48 48) u112 112)⟩,⟨⟨(R u32 Z764 32),(R (R Z7587 u64 64) u128 128),(R u32 Z764 32),(R u32 Z764 32)⟩,Z1942,Z3413,(R (R (R Z5296 u48 48) u112 112) u126 126)⟩,⟨⟨Z1108,(R (R Z7848 u64 64) u128 128),Z1108,Z1108⟩,Z2194,Z3737,(R (R (R Z5691 u48 48) u112 112) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5724,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1119,Z2222,Z3756⟩,⟨⟨(R Z250 u14 14),(R (R Z6805 u64 64) u128 128),(R Z250 u14 14),(R Z250 u14 14)⟩,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z2668,(R Z4240 u120 120)⟩,⟨⟨(R u4 Z555 4),(R (R (R Z7171 u64 64) u74 74) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,(R (R u32 Z1632 32) u64 64),(R Z2885 u64 64),(R (R (R Z4959 u48 48) u91 91) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z7632 u64 64) u128 128),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1957,Z3422,(R (R Z5326 u90 90) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5819 u48 48) u112 112) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1163,(R u77 Z2336 77),Z3830⟩,⟨⟨Z333,(R Z6888 u74 74),Z333,Z333⟩,(R u32 Z1504 32),(R u53 Z2725 53),(R (R Z4356 u91 91) u120 120)⟩,⟨⟨(R u78 (R u77 Z631 77) 78),(R (R Z7277 u64 64) u128 128),(R u78 (R u77 Z631 77) 78),(R u78 (R u77 Z631 77) 78)⟩,Z1802,(R u57 Z3015 57),(R (R Z5029 u48 48) u112 112)⟩,⟨⟨Z943,(R (R Z7659 u64 64) u128 128),Z943,Z943⟩,Z1984,Z3501,(R (R Z5403 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5851 u48 48) u112 112) u124 124),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u32 Z1197 32),Z2418,Z3877⟩,⟨⟨(R u68 Z371 68),Z6972,(R u68 Z371 68),(R u68 Z371 68)⟩,(R u32 Z1560 32),(R u53 Z2754 53),(R (R Z4526 u48 48) u112 112)⟩,⟨⟨Z711,(R (R Z7443 u64 64) u128 128),Z711,Z711⟩,(R u4 Z1837 4),(R Z3234 u64 64),(R (R (R Z5095 u48 48) u91 91) u112 112)⟩,⟨⟨(R u68 Z1002 68),Z7715,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2025,Z3595,(R (R (R Z5481 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z6730 u64 64) u128 128),(R u68 Z170 68),(R u68 Z170 68)⟩,(R Z1310 u58 58),(R u57 (R u53 Z2518 53) 57),(R (R Z4096 u48 48) u112 112)⟩,⟨⟨Z505,(R Z7049 u74 74),Z505,Z505⟩,(R (R Z1600 u91 91) u96 96),(R u53 Z2819 53),(R (R (R Z4668 u48 48) u112 112) u126 126)⟩,⟨⟨Z740,(R (R Z7511 u64 64) u128 128),Z740,Z740⟩,(R u53 Z1888 53),Z3353,(R (R Z5228 u48 48) u112 112)⟩,⟨⟨(R u117 Z1062 117),(R (R Z7796 u64 64) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R (R Z2081 u112 112) u120 120),Z3684,(R (R Z5567 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5733 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1125,(R Z2240 u123 123),Z3778⟩,⟨⟨Z281,Z6836,Z281,Z281⟩,Z1447,Z2678,(R (R (R Z4287 u48 48) u90 90) u112 112)⟩,⟨⟨(R u4 Z563 4),(R (R Z7201 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,(R u65 Z1698 65),(R u57 Z2926 57),(R (R Z4995 u48 48) u112 112)⟩,⟨⟨Z864,(R (R Z7642 u64 64) u128 128),Z864,Z864⟩,Z1965,Z3428,(R (R (R Z5356 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z5838 u48 48) u112 112) u114 114),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1169,(R (R (R Z2370 u14 14) u42 42) u48 48),Z3841⟩,⟨⟨(R u4 Z340 4),Z6903,(R u4 Z340 4),(R u4 Z340 4)⟩,(R u32 Z1513 32),(R u53 Z2731 53),(R (R Z4362 u91 91) u126 126)⟩,⟨⟨(R u77 Z639 77),(R (R Z7291 u64 64) u128 128),(R u77 Z639 77),(R u77 Z639 77)⟩,Z1814,(R (R Z3075 u58 58) u64 64),(R (R (R Z5039 u48 48) u112 112) u124 124)⟩,⟨⟨Z970,(R (R Z7677 u64 64) u128 128),Z970,Z970⟩,Z2001,Z3543,(R (R Z5417 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z5860 u114 114) u124 124) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,Z1211,Z2438,Z3881⟩,⟨⟨(R u68 Z378 68),(R (R Z6991 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1564,(R u53 Z2758 53),(R Z4608 u120 120)⟩,⟨⟨Z715,Z7471,Z715,Z715⟩,(R u68 Z1853 68),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z5168 u120 120)⟩,⟨⟨(R u68 Z1010 68),(R (R Z7726 u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2029,Z3615,(R (R (R (R Z5488 u48 48) u91 91) u112 112) u114 114)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z6735 u74 74),(R u68 Z174 68),(R u68 Z174 68)⟩,Z1349,Z2613,(R Z4128 u90 90)⟩,⟨⟨Z517,(R Z7078 u74 74),Z517,Z517⟩,(R u32 Z1607 32),(R u117 Z2843 117),(R Z4696 u120 120)⟩,⟨⟨(R u77 Z744 77),(R (R Z7556 u64 64) u128 128),(R u77 Z744 77),(R u77 Z744 77)⟩,(R u117 Z1911 117),Z3375,(R (R Z5278 u48 48) u112 112)⟩,⟨⟨Z1084,(R (R Z7822 u64 64) u128 128),Z1084,Z1084⟩,(R u57 Z2102 57),Z3725,(R (R Z5571 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5737 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u106 Z2270 106),Z3801⟩,⟨⟨Z303,(R (R Z6862 u64 64) u128 128),Z303,Z303⟩,(R Z1472 u13 13),(R (R Z2715 u114 114) u120 120),(R (R Z4300 u90 90) u120 120)⟩,⟨⟨(R u68 Z581 68),Z7228,(R u68 Z581 68),(R u68 Z581 68)⟩,Z1735,(R u57 Z3000 57),Z5004⟩,⟨⟨(R Z911 u90 90),Z7646,(R Z911 u90 90),(R Z911 u90 90)⟩,Z1971,Z3470,(R (R (R Z5383 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z5842 u48 48) u112 112) u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,Z1177,(R u106 (R u78 Z2392 78) 106),Z3861⟩,⟨⟨(R u4 Z347 4),Z6934,(R u4 Z347 4),(R u4 Z347 4)⟩,(R (R (R Z1548 u90 90) u96 96) u126 126),(R u117 Z2737 117),(R Z4408 u120 120)⟩,⟨⟨(R u78 (R u77 Z682 77) 78),Z7423,(R u78 (R u77 Z682 77) 78),(R u78 (R u77 Z682 77) 78)⟩,(R u4 Z1822 4),(R u57 (R u53 Z3122 53) 57),(R (R Z5044 u114 114) u124 124)⟩,⟨⟨(R u4 Z980 4),(R (R Z7687 u64 64) u128 128),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2012,Z3574,(R (R Z5429 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z6489 u64 64) u128 128),(R u68 Z162 68),(R u68 Z162 68)⟩,(R (R Z1233 u96 96) u120 120),Z2444,Z3885⟩,⟨⟨(R u1 Z396 1),(R (R Z7021 u64 64) u128 128),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1568,(R u117 Z2789 117),(R (R (R Z4650 u48 48) u112 112) u114 114)⟩,⟨⟨Z725,(R (R Z7478 u64 64) u128 128),Z725,Z725⟩,(R u68 Z1860 68),(R (R Z3263 u123 123) u125 125),(R (R Z5177 u48 48) u112 112)⟩,⟨⟨(R u68 Z1016 68),Z7735,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2040,Z3633,(R (R (R Z5493 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z6750,(R u1 Z182 1),(R u1 Z182 1)⟩,Z1394,Z2658,(R Z4176 u120 120)⟩,⟨⟨(R Z540 u91 91),(R Z7108 u74 74),(R Z540 u91 91),(R Z540 u91 91)⟩,(R u32 Z1612 32),(R u117 Z2847 117),Z4907⟩,⟨⟨Z749,Z7576,Z749,Z749⟩,Z1935,Z3385,(R (R Z5293 u48 48) u112 112)⟩,⟨⟨Z1093,(R (R Z7839 u64 64) u128 128),Z1093,Z1093⟩,(R u106 (R (R Z2184 u74 74) u105 105) 106),Z3732,(R (R Z5680 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z5799 u48 48) u112 112) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1155,(R Z2319 u13 13),Z3826⟩,⟨⟨Z328,(R (R Z6882 u64 64) u128 128),Z328,Z328⟩,(R (R Z1495 u89 89) u125 125),(R u53 Z2721 53),(R (R (R Z4342 u48 48) u91 91) u112 112)⟩,⟨⟨(R u78 (R u77 Z626 77) 78),(R (R Z7247 u64 64) u128 128),(R u78 (R u77 Z626 77) 78),(R u78 (R u77 Z626 77) 78)⟩,Z1782,(R u57 Z3011 57),Z5021⟩,⟨⟨Z938,Z7650,Z938,Z938⟩,Z1975,Z3489,(R (R (R (R Z5399 u48 48) u90 90) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R (R Z5847 u48 48) u112 112) u120 120) u124 124),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1181,Z2414,Z3873⟩,⟨⟨(R u68 Z361 68),(R (R Z6958 u64 64) u128 128),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u32 Z1556 32),(R u117 Z2745 117),(R (R Z4488 u48 48) u112 112)⟩,⟨⟨(R u78 Z693 78),Z7431,(R u78 Z693 78),(R u78 Z693 78)⟩,(R u4 Z1831 4),(R (R Z3181 u58 58) u64 64),(R Z5071 u126 126)⟩,⟨⟨(R u4 Z987 4),Z7699,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2020,Z3589,(R (R Z5462 u91 91) u126 126)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z6669 u64 64) u128 128),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u57 Z1248 57),(R Z2449 u112 112),Z4080⟩,⟨⟨(R Z464 u42 42),(R (R Z7035 u64 64) u128 128),(R Z464 u42 42),(R Z464 u42 42)⟩,Z1593,(R u53 Z2809 53),(R (R (R Z4659 u48 48) u112 112) u120 120)⟩,⟨⟨(R u77 Z734 77),Z7499,(R u77 Z734 77),(R u77 Z734 77)⟩,Z1871,Z3339,(R Z5203 u90 90)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7781 u64 64) u128 128),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2077 u112 112) u120 120),Z3644,(R (R Z5552 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u77 (R u65 Z212 65) 77),Z6781,(R u77 (R u65 Z212 65) 77),(R u77 (R u65 Z212 65) 77)⟩,(R u32 Z1405 32),(R (R Z2663 u113 113) u123 123),(R (R Z4226 u48 48) u112 112)⟩,⟨⟨(R Z545 u91 91),(R (R (R Z7127 u64 64) u74 74) u128 128),(R Z545 u91 91),(R Z545 u91 91)⟩,(R u32 Z1620 32),(R Z2880 u64 64),(R Z4940 u90 90)⟩,⟨⟨(R u32 Z766 32),(R (R Z7604 u64 64) u128 128),(R u32 Z766 32),(R u32 Z766 32)⟩,Z1945,Z3415,(R (R Z5297 u48 48) u112 112)⟩,⟨⟨Z1113,(R (R Z7851 u64 64) u128 128),Z1113,Z1113⟩,Z2196,Z3738,(R (R Z5692 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5725 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1121,Z2224,Z3763⟩,⟨⟨(R Z254 u14 14),Z6819,(R Z254 u14 14),(R Z254 u14 14)⟩,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z2671,(R (R Z4254 u90 90) u91 91)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z7172 u64 64) u74 74) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1659,(R u57 Z2920 57),(R (R Z4972 u48 48) u112 112)⟩,⟨⟨(R u1 Z823 1),Z7633,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1961,Z3424,(R (R (R Z5333 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5820 u48 48) u112 112) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1164,(R (R Z2342 u105 105) u125 125),Z3833⟩,⟨⟨Z334,(R Z6890 u74 74),Z334,Z334⟩,Z1505,(R u53 Z2726 53),(R (R Z4358 u91 91) u124 124)⟩,⟨⟨(R u78 (R u77 Z633 77) 78),Z7280,(R u78 (R u77 Z633 77) 78),(R u78 (R u77 Z633 77) 78)⟩,Z1805,Z3072,Z5035⟩,⟨⟨Z956,Z7661,Z956,Z956⟩,Z1986,Z3505,(R (R (R Z5404 u90 90) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z5852 u48 48) u112 112) u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u32 Z1200 32),Z2419,Z3878⟩,⟨⟨(R u68 Z372 68),Z6976,(R u68 Z372 68),(R u68 Z372 68)⟩,(R u32 Z1561 32),(R u53 Z2755 53),(R (R Z4528 u48 48) u112 112)⟩,⟨⟨Z712,(R (R Z7452 u64 64) u128 128),Z712,Z712⟩,(R u4 Z1838 4),(R Z3235 u64 64),(R (R Z5108 u48 48) u112 112)⟩,⟨⟨(R u68 Z1004 68),Z7720,(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2026,Z3596,(R Z5483 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z6731 u74 74),(R u68 Z171 68),(R u68 Z171 68)⟩,(R Z1311 u58 58),Z2576,(R Z4108 u120 120)⟩,⟨⟨Z512,(R Z7050 u74 74),Z512,Z512⟩,(R (R Z1601 u91 91) u96 96),(R u53 Z2820 53),(R (R Z4670 u48 48) u112 112)⟩,⟨⟨Z741,Z7513,Z741,Z741⟩,(R u117 Z1900 117),Z3355,(R (R Z5251 u48 48) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7807 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R (R Z2082 u112 112) u120 120),Z3690,(R (R (R Z5568 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1126,(R (R Z2241 u105 105) u123 123),Z3780⟩,⟨⟨Z296,(R (R Z6838 u64 64) u128 128),Z296,Z296⟩,Z1469,Z2684,(R (R (R Z4288 u48 48) u90 90) u112 112)⟩,⟨⟨(R u4 Z564 4),Z7211,(R u4 Z564 4),(R u4 Z564 4)⟩,(R (R Z1706 u105 105) u113 113),(R u57 Z2927 57),(R Z4999 u124 124)⟩,⟨⟨Z882,Z7643,Z882,Z882⟩,Z1966,Z3430,(R (R (R Z5366 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R (R Z5839 u48 48) u112 112) u114 114) u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1172,(R u106 Z2379 106),Z3854⟩,⟨⟨(R u4 Z341 4),Z6906,(R u4 Z341 4),(R u4 Z341 4)⟩,(R u32 Z1515 32),(R u53 Z2732 53),(R (R Z4394 u48 48) u112 112)⟩,⟨⟨(R u77 Z651 77),(R (R Z7292 u64 64) u128 128),(R u77 Z651 77),(R u77 Z651 77)⟩,Z1815,(R (R Z3078 u58 58) u64 64),(R (R (R Z5040 u48 48) u112 112) u126 126)⟩,⟨⟨(R u4 Z973 4),(R (R Z7681 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2007,Z3563,(R Z5419 u91 91)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5864 u120 120) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1229 u96 96),Z2439,Z3882⟩,⟨⟨(R u68 Z379 68),(R (R Z7000 u64 64) u128 128),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1565,(R u53 Z2760 53),(R (R Z4622 u48 48) u112 112)⟩,⟨⟨Z722,(R (R Z7473 u64 64) u128 128),Z722,Z722⟩,(R u68 Z1854 68),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z5174 u48 48) u112 112) u120 120)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7729 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2030,Z3617,(R (R (R (R Z5490 u48 48) u91 91) u112 112) u120 120)⟩⟩,⟨⟨⟨Z175,(R Z6737 u74 74),Z175,Z175⟩,Z1358,Z2623,Z4148⟩,⟨⟨Z518,(R Z7079 u74 74),Z518,Z518⟩,(R u32 Z1608 32),(R u117 Z2844 117),(R Z4700 u124 124)⟩,⟨⟨(R u77 Z745 77),(R (R Z7566 u64 64) u128 128),(R u77 Z745 77),(R u77 Z745 77)⟩,(R u117 Z1913 117),Z3376,(R (R Z5285 u48 48) u112 112)⟩,⟨⟨Z1087,(R (R Z7826 u64 64) u128 128),Z1087,Z1087⟩,(R u106 Z2173 106),Z3726,(R Z5586 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5789 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1146,(R u106 Z2272 106),Z3803⟩,⟨⟨Z306,(R (R Z6868 u64 64) u128 128),Z306,Z306⟩,(R Z1473 u13 13),(R (R Z2716 u114 114) u124 124),(R (R Z4302 u90 90) u124 124)⟩,⟨⟨(R u68 Z589 68),(R (R Z7237 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,(R Z1761 u114 114),(R u57 Z3002 57),(R (R Z5005 u48 48) u112 112)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z7647,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z1972,Z3471,(R (R (R Z5390 u48 48) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z5844 u48 48) u112 112) u124 124),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,Z1178,Z2401,Z3862⟩,⟨⟨(R u4 Z351 4),Z6940,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1553,(R u117 Z2740 117),(R Z4416 u126 126)⟩,⟨⟨(R u78 (R u77 Z686 77) 78),Z7424,(R u78 (R u77 Z686 77) 78),(R u78 (R u77 Z686 77) 78)⟩,(R u4 Z1825 4),(R u57 (R u53 Z3123 53) 57),(R Z5048 u124 124)⟩,⟨⟨(R u4 Z982 4),Z7691,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2013,Z3575,(R (R (R Z5447 u48 48) u91 91) u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z6491 u64 64) u128 128),(R u68 Z163 68),(R u68 Z163 68)⟩,(R (R Z1234 u96 96) u120 120),Z2445,Z3886⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R Z7026 u64 64) u128 128),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,Z1569,Z2806,(R (R (R Z4652 u48 48) u112 112) u114 114)⟩,⟨⟨(R Z731 u13 13),(R (R Z7485 u64 64) u128 128),(R Z731 u13 13),(R Z731 u13 13)⟩,(R u68 Z1862 68),Z3323,(R (R Z5188 u120 120) u126 126)⟩,⟨⟨Z1023,(R (R Z7740 u64 64) u128 128),Z1023,Z1023⟩,Z2042,Z3637,(R (R (R Z5506 u91 91) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z187 1),Z6753,(R u1 Z187 1),(R u1 Z187 1)⟩,(R u32 Z1395 32),(R (R Z2660 u113 113) u123 123),(R Z4196 u91 91)⟩,⟨⟨Z541,(R (R (R Z7117 u64 64) u74 74) u128 128),Z541,Z541⟩,(R u32 Z1614 32),(R u117 Z2848 117),(R (R Z4914 u48 48) u112 112)⟩,⟨⟨Z756,(R (R Z7577 u64 64) u128 128),Z756,Z756⟩,Z1937,Z3386,(R (R (R Z5294 u48 48) u112 112) u120 120)⟩,⟨⟨Z1104,(R (R Z7841 u64 64) u128 128),Z1104,Z1104⟩,Z2189,Z3733,(R (R Z5688 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5800 u48 48) u112 112) u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1158,(R Z2320 u13 13),Z3827⟩,⟨⟨Z329,(R (R Z6883 u64 64) u128 128),Z329,Z329⟩,Z1500,(R u53 Z2722 53),(R (R (R Z4344 u48 48) u91 91) u112 112)⟩,⟨⟨(R u78 (R u77 Z627 77) 78),(R (R Z7256 u64 64) u128 128),(R u78 (R u77 Z627 77) 78),(R u78 (R u77 Z627 77) 78)⟩,Z1787,(R u57 Z3012 57),(R (R Z5022 u48 48) u112 112)⟩,⟨⟨Z940,(R (R Z7651 u64 64) u128 128),Z940,Z940⟩,Z1976,Z3493,(R (R (R (R Z5400 u48 48) u90 90) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R (R Z5848 u48 48) u112 112) u120 120) u126 126),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1182,Z2415,Z3874⟩,⟨⟨(R u68 Z365 68),Z6964,(R u68 Z365 68),(R u68 Z365 68)⟩,(R u32 Z1557 32),(R u117 Z2751 117),(R Z4498 u120 120)⟩,⟨⟨(R u78 (R Z704 u74 74) 78),(R (R Z7433 u64 64) u128 128),(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,(R u4 Z1833 4),(R Z3182 u64 64),(R Z5074 u90 90)⟩,⟨⟨(R u4 Z989 4),Z7703,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2021,Z3591,(R Z5463 u91 91)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z6716,(R u68 Z167 68),(R u68 Z167 68)⟩,Z1300,(R Z2450 u112 112),Z4092⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z7036 u64 64) u128 128),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,Z1594,(R u53 Z2810 53),(R (R (R Z4660 u48 48) u112 112) u120 120)⟩,⟨⟨(R u77 Z735 77),(R (R Z7500 u64 64) u128 128),(R u77 Z735 77),(R u77 Z735 77)⟩,(R u53 Z1874 53),Z3341,(R Z5214 u91 91)⟩,⟨⟨Z1044,(R (R Z7786 u64 64) u128 128),Z1044,Z1044⟩,(R Z2078 u112 112),Z3645,(R (R Z5559 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6782,(R u65 Z213 65),(R u65 Z213 65)⟩,(R u32 Z1407 32),(R (R Z2665 u113 113) u123 123),(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u4 Z548 4),(R (R (R Z7144 u64 64) u74 74) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,(R u32 Z1623 32),(R Z2881 u64 64),(R (R (R Z4945 u48 48) u90 90) u112 112)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z7617 u64 64) u128 128),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,Z1948,Z3417,(R (R Z5308 u120 120) u126 126)⟩,⟨⟨Z1116,(R (R Z7852 u64 64) u128 128),Z1116,Z1116⟩,Z2198,Z3739,(R (R Z5696 u114 114) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5730 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1123,Z2233,Z3775⟩,⟨⟨(R u78 Z274 78),Z6823,(R u78 Z274 78),(R u78 Z274 78)⟩,(R (R (R Z1444 u90 90) u91 91) u124 124),Z2672,(R (R (R Z4285 u48 48) u90 90) u112 112)⟩,⟨⟨(R u4 Z560 4),Z7188,(R u4 Z560 4),(R u4 Z560 4)⟩,(R u1 Z1663 1),(R u57 Z2921 57),(R Z4975 u120 120)⟩,⟨⟨(R u65 Z840 65),Z7637,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1962,Z3425,(R (R Z5338 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5821 u48 48) u112 112) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1165,Z2348,Z3835⟩,⟨⟨(R u4 Z335 4),(R Z6898 u74 74),(R u4 Z335 4),(R u4 Z335 4)⟩,Z1507,(R u53 Z2728 53),(R (R Z4359 u91 91) u124 124)⟩,⟨⟨(R u78 (R u77 Z635 77) 78),(R (R Z7282 u64 64) u128 128),(R u78 (R u77 Z635 77) 78),(R u78 (R u77 Z635 77) 78)⟩,Z1808,(R (R Z3073 u58 58) u64 64),(R (R (R Z5036 u48 48) u112 112) u114 114)⟩,⟨⟨(R Z964 u91 91),(R (R Z7666 u64 64) u128 128),(R Z964 u91 91),(R Z964 u91 91)⟩,Z1995,Z3521,(R (R Z5408 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5855 u114 114) u126 126),(R u4 Z154 4),(R u4 Z154 4)⟩,(R u32 Z1202 32),Z2420,Z3879⟩,⟨⟨(R u68 Z373 68),(R (R Z6981 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u32 Z1562 32),(R u53 Z2756 53),(R (R Z4594 u48 48) u112 112)⟩,⟨⟨Z713,Z7455,Z713,Z713⟩,(R u68 Z1848 68),Z3237,(R Z5113 u126 126)⟩,⟨⟨(R u68 Z1006 68),Z7721,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2027,Z3613,(R (R Z5485 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z6733 u74 74),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1346,(R Z2581 u58 58),(R Z4110 u124 124)⟩,⟨⟨Z514,(R Z7071 u74 74),Z514,Z514⟩,(R (R Z1602 u91 91) u96 96),(R u53 Z2821 53),(R (R Z4672 u48 48) u112 112)⟩,⟨⟨(R u77 Z742 77),(R (R Z7530 u64 64) u128 128),(R u77 Z742 77),(R u77 Z742 77)⟩,(R u117 Z1905 117),Z3359,(R (R Z5261 u48 48) u112 112)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7814 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2095 57),Z3691,(R (R (R Z5569 u48 48) u112 112) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5735 u48 48) u112 112) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1127,Z2242,Z3786⟩,⟨⟨Z301,(R (R Z6847 u64 64) u128 128),Z301,Z301⟩,(R Z1470 u13 13),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R Z4291 u90 90) u114 114)⟩,⟨⟨(R u68 Z577 68),(R (R Z7226 u64 64) u128 128),(R u68 Z577 68),(R u68 Z577 68)⟩,Z1712,(R u57 Z2928 57),(R Z5000 u126 126)⟩,⟨⟨Z885,Z7644,Z885,Z885⟩,Z1968,Z3465,(R Z5368 u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R (R Z5840 u48 48) u112 112) u114 114) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,Z1174,(R u106 (R u78 Z2381 78) 106),Z3859⟩,⟨⟨(R u4 Z345 4),Z6914,(R u4 Z345 4),(R u4 Z345 4)⟩,Z1518,(R u53 Z2735 53),(R (R Z4396 u48 48) u112 112)⟩,⟨⟨(R u78 (R u77 Z680 77) 78),Z7405,(R u78 (R u77 Z680 77) 78),(R u78 (R u77 Z680 77) 78)⟩,Z1816,(R u57 (R u53 Z3110 53) 57),(R (R Z5041 u48 48) u112 112)⟩,⟨⟨(R u4 Z976 4),(R (R Z7684 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2008,Z3566,(R Z5423 u91 91)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5866 u124 124) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,(R (R Z1230 u96 96) u120 120),Z2441,Z3883⟩,⟨⟨Z387,(R (R Z7008 u64 64) u128 128),Z387,Z387⟩,Z1566,(R u53 Z2761 53),(R (R Z4624 u48 48) u112 112)⟩,⟨⟨Z723,Z7476,Z723,Z723⟩,(R u68 Z1857 68),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z5175 u48 48) u112 112) u124 124)⟩,⟨⟨(R u68 Z1013 68),(R (R Z7731 u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2033,Z3619,(R (R (R (R Z5491 u48 48) u91 91) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6742 u74 74),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1363,Z2639,(R (R Z4164 u48 48) u112 112)⟩,⟨⟨Z526,(R (R (R Z7081 u64 64) u74 74) u128 128),Z526,Z526⟩,(R u32 Z1609 32),(R u117 Z2845 117),(R (R Z4714 u120 120) u126 126)⟩,⟨⟨(R u77 Z746 77),Z7567,(R u77 Z746 77),(R u77 Z746 77)⟩,(R u117 Z1914 117),Z3382,Z5287⟩,⟨⟨Z1088,(R (R Z7831 u64 64) u128 128),Z1088,Z1088⟩,(R u122 (R u106 Z2174 106) 122),Z3727,(R (R Z5656 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5795,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1151,(R (R Z2293 u112 112) u124 124),Z3806⟩,⟨⟨Z323,(R (R Z6873 u64 64) u128 128),Z323,Z323⟩,(R u77 Z1476 77),(R (R Z2717 u120 120) u124 124),(R (R Z4303 u90 90) u124 124)⟩,⟨⟨(R u68 Z590 68),Z7242,(R u68 Z590 68),(R u68 Z590 68)⟩,Z1765,(R u57 Z3003 57),(R Z5009 u124 124)⟩,⟨⟨Z917,Z7648,Z917,Z917⟩,Z1973,Z3472,(R (R Z5395 u90 90) u126 126)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z5845 u48 48) u112 112) u126 126),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,Z1179,Z2412,Z3866⟩,⟨⟨(R u4 Z352 4),Z6943,(R u4 Z352 4),(R u4 Z352 4)⟩,(R u32 Z1554 32),(R u117 Z2741 117),Z4419⟩,⟨⟨(R u78 (R u77 Z687 77) 78),Z7427,(R u78 (R u77 Z687 77) 78),(R u78 (R u77 Z687 77) 78)⟩,(R u4 Z1827 4),(R (R Z3179 u58 58) u64 64),Z5065⟩,⟨⟨(R u4 Z984 4),Z7695,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2014,Z3577,(R Z5456 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z6565 u64 64) u128 128),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u57 Z1239 57),Z2446,(R Z4062 u91 91)⟩,⟨⟨(R Z461 u14 14),(R (R Z7030 u64 64) u128 128),(R Z461 u14 14),(R Z461 u14 14)⟩,Z1572,(R u53 Z2807 53),(R (R Z4656 u48 48) u112 112)⟩,⟨⟨(R u77 Z732 77),(R (R Z7487 u64 64) u128 128),(R u77 Z732 77),(R u77 Z732 77)⟩,(R u68 Z1863 68),Z3331,(R Z5196 u90 90)⟩,⟨⟨(R u53 Z1027 53),(R (R Z7758 u64 64) u128 128),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R Z2052 u48 48),Z3641,(R (R Z5525 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z6763 u64 64) u128 128),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1398,(R (R Z2661 u113 113) u123 123),Z4200⟩,⟨⟨(R Z543 u91 91),(R Z7122 u74 74),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u32 Z1617 32),Z2875,(R Z4919 u126 126)⟩,⟨⟨Z758,Z7586,Z758,Z758⟩,Z1939,Z3412,(R (R (R Z5295 u48 48) u112 112) u124 124)⟩,⟨⟨Z1105,(R (R Z7842 u64 64) u128 128),Z1105,Z1105⟩,Z2193,Z3735,(R (R (R Z5689 u48 48) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5801 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1160,(R Z2321 u13 13),Z3828⟩,⟨⟨Z330,(R Z6884 u74 74),Z330,Z330⟩,(R u32 Z1501 32),(R u53 Z2723 53),(R Z4352 u91 91)⟩,⟨⟨(R u78 (R u77 Z628 77) 78),(R (R Z7264 u64 64) u128 128),(R u78 (R u77 Z628 77) 78),(R u78 (R u77 Z628 77) 78)⟩,Z1788,(R u57 Z3013 57),(R Z5026 u124 124)⟩,⟨⟨Z941,Z7654,Z941,Z941⟩,Z1977,Z3495,(R (R (R (R Z5401 u48 48) u90 90) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u32 Z1184 32),Z2416,Z3875⟩,⟨⟨(R u68 Z366 68),Z6968,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u32 Z1558 32),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R Z4504 u124 124)⟩,⟨⟨Z705,Z7438,Z705,Z705⟩,(R u4 Z1834 4),(R Z3232 u64 64),(R (R (R Z5081 u48 48) u90 90) u112 112)⟩,⟨⟨(R u4 Z990 4),(R (R Z7704 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2023,Z3593,(R Z5473 u91 91)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z6719,(R u68 Z168 68),(R u68 Z168 68)⟩,Z1302,(R Z2451 u112 112),(R (R Z4094 u48 48) u112 112)⟩,⟨⟨Z493,(R Z7038 u74 74),Z493,Z493⟩,Z1595,(R u53 Z2817 53),(R (R (R Z4666 u48 48) u112 112) u126 126)⟩,⟨⟨Z737,Z7501,Z737,Z737⟩,(R u53 Z1879 53),Z3351,(R (R (R Z5215 u48 48) u91 91) u112 112)⟩,⟨⟨(R u117 Z1053 117),(R (R Z7793 u64 64) u128 128),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2079 u120 120),Z3647,(R Z5564 u126 126)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6787,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1409,Z2666,Z4236⟩,⟨⟨(R u4 Z551 4),(R (R (R Z7162 u64 64) u74 74) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,(R (R u32 Z1628 32) u64 64),(R Z2883 u64 64),(R (R Z4949 u90 90) u124 124)⟩,⟨⟨(R u78 Z785 78),(R (R Z7622 u64 64) u128 128),(R u78 Z785 78),(R u78 Z785 78)⟩,Z1951,Z3418,(R (R (R (R Z5320 u48 48) u90 90) u91 91) u112 112)⟩,⟨Z1117,Z2207,Z3741,Z5717⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16515 ok16515)
