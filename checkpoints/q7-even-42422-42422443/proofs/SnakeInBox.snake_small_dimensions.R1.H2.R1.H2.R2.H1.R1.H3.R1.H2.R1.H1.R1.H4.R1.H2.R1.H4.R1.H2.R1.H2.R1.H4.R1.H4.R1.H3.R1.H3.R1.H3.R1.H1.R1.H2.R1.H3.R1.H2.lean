import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s27442 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457381) (lf 90119) (lf 90119)) (node (lf 10625473221738958618640) (lf 131953610063926) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 34638307647519) (lf 990869989656068110) (lf 34638307647519) (lf 34638307647519)) (lf 136905372803301)) (node (node (lf 1138699) (lf 15435874311) (lf 1138699) (lf 1138699)) (node (lf 12416589993) (lf 138553095848026) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 7010591492808599076886) (lf 15638143177) (lf 15638143177)) (lf 16040911023)) (node (node (lf 10403111059) (lf 8855211861385427648542) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221903) (lf 1080989262411497568) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832672917) (lf 8117360113933724549152) (lf 14832672917) (lf 14832672917)) (lf 8523735103)) (node (node (lf 18143888236565) (lf 9371909854331165917228) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639127) (lf 7969822179145682452492) (lf 12416639127) (lf 12416639127)) (node (lf 53332690034767) (lf 8117423177522647384120) (lf 53332690034767) (lf 53332690034767)) (lf 3227943))) (node (node (node (lf 1335435) (lf 3424627) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 131953878499386) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1144019321196298398) (lf 6493974571253223391252) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 909355)) (node (node (lf 80999653353768227677749252) (lf 139647037456480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550758539) (lf 136355548954736) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 6051252716781923729434) (lf 51132458639373) (lf 51132458639373)) (lf 958515)) (node (node (lf 84023517546408279848181766) (lf 112160789856286) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 91882494582086001678942224) (lf 5903624713299868942348) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311441649815) (lf 7969849211738563002400) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 33537050976269) (lf 11677728814) (lf 33537050976269) (lf 33537050976269)) (node (lf 1116994424628740264) (lf 5682263785514463297550) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 52232641437727) (lf 882809986878046270) (lf 52232641437727) (lf 52232641437727)) (lf 3506485))) (node (node (node (lf 188423) (lf 3408255) (lf 188423) (lf 188423)) (node (lf 56628540203047) (lf 9372062984415078187066) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758963909) (lf 8117396136133673811988) (lf 13758963909) (lf 13758963909)) (lf 8389501029)) (node (node (lf 81605370723245044590043142) (lf 1144016568389681180) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 95119232770189) (lf 963883576398102606) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 8117396139432208695322) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2089175)) (node (node (lf 5972893717) (lf 9371909846634584522782) (lf 5972893717) (lf 5972893717)) (node (lf 3691421747) (lf 5903651734897633214476) (lf 3691421747) (lf 3691421747)) (node (lf 16711885001) (lf 7010609514903689986084) (lf 16711885001) (lf 16711885001)) (lf 3162383)) (node (node (lf 52229017165839) (lf 102266661453876) (lf 52229017165839) (lf 52229017165839)) (node (lf 104466222637226) (lf 8559964868217642598414) (lf 104466222637226) (lf 104466222637226)) (lf 107598678076773038304280612) (lf 3547567))) (node (node (node (lf 598041) (lf 95666572099630) (lf 598041) (lf 598041)) (node (lf 3288670247) (lf 136353267253326) (lf 3288670247) (lf 3288670247)) (node (lf 1646665) (lf 7010456384819777716246) (lf 1646665) (lf 1646665)) (lf 1957999)) (node (node (lf 9731956877) (lf 981897974504865820) (lf 9731956877) (lf 9731956877)) (node (lf 34637904994343) (lf 1035945568885276758) (lf 34637904994343) (lf 34637904994343)) (node (lf 16174932169) (lf 7010501426313609642016) (lf 16174932169) (lf 16174932169)) (lf 1024123)) (node (node (lf 32437673631771) (lf 8043618180232095678508) (lf 32437673631771) (lf 32437673631771)) (node (lf 101167217803412) (lf 8117288045344570212364) (lf 101167217803412) (lf 101167217803412)) (node (lf 1810525) (lf 8560118009296671146032) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 88521357582479) (lf 8855401024664405458996) (lf 88521357582479) (lf 88521357582479)) (node (lf 103916399665325) (lf 6936714440123032567822) (lf 103916399665325) (lf 103916399665325)) (lf 131407143297191) (lf 3473751)))) (node (node (node (node (lf 155659) (lf 3457383) (lf 155659) (lf 155659)) (node (lf 10805821592) (lf 927841585239539766) (lf 10805821592) (lf 10805821592)) (node (lf 105015911309487) (lf 7969669061156398088212) (lf 105015911309487) (lf 105015911309487)) (lf 9150666052579048063176)) (node (node (lf 10403029131) (lf 16644087928) (lf 10403029131) (lf 10403029131)) (node (lf 3154485291) (lf 16107044960) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 7010609507207108591638) (lf 6107553867) (lf 6107553867)) (lf 1974385)) (node (node (lf 83417800140907063963435012) (lf 783713203023888414) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131403384938639) (lf 76972458491916) (lf 131403384938639) (lf 131403384938639)) (node (lf 14765555860) (lf 7010591498306157215776) (lf 14765555860) (lf 14765555860)) (lf 8523849849)) (node (node (lf 15944730714125) (lf 1144008871808598060) (lf 15944730714125) (lf 15944730714125)) (node (lf 12282290327) (lf 7969840193544191967244) (lf 12282290327) (lf 12282290327)) (node (lf 69825498701911) (lf 990893079400251448) (lf 69825498701911) (lf 69825498701911)) (lf 3457325))) (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 9298086856935755857978) (lf 99517413499043) (lf 99517413499043)) (node (lf 13356277955) (lf 7969714097152671875092) (lf 13356277955) (lf 13356277955)) (lf 109412288176133264657432618)) (node (node (lf 112711552835723) (lf 927828389891653660) (lf 112711552835723) (lf 112711552835723)) (node (lf 26941055082509) (lf 139654620758136) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980293) (lf 7010483408616565243930) (lf 13758980293) (lf 13758980293)) (lf 13651140117477859147826)) (node (node (lf 118209782210711) (lf 10603986974) (lf 118209782210711) (lf 118209782210711)) (node (lf 97318524526737) (lf 7010429357724455305228) (lf 97318524526737) (lf 97318524526737)) (node (lf 1777753) (lf 8117450185926272122912) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 138550143057966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1116994424494424216) (lf 6936642382528994508814) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 6510338141) (lf 8117540274411494113342) (lf 6510338141) (lf 6510338141)) (lf 3211577))) (node (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 96218610196643) (lf 119860458373196) (lf 96218610196643) (lf 96218610196643)) (node (lf 1630279) (lf 846758100114833428) (lf 1630279) (lf 1630279)) (lf 8389500973)) (node (node (lf 6420178585566483398790) (lf 14630469660) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304007577765) (lf 981897974907617358) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 8117414153830718210074) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1761463)) (node (node (lf 10268893333) (lf 1116979577060327454) (lf 10268893333) (lf 10268893333)) (node (lf 33538930286629) (lf 7010456379322219577356) (lf 33538930286629) (lf 33538930286629)) (node (lf 52233044189211) (lf 855774095462613028) (lf 52233044189211) (lf 52233044189211)) (lf 3195157)) (node (node (lf 52228882915351) (lf 113261777895476) (lf 52228882915351) (lf 52228882915351)) (node (lf 104466155389082) (lf 6936669404126758780942) (lf 104466155389082) (lf 104466155389082)) (lf 129757943210148) (lf 3375437))) (node (node (node (lf 1253511) (lf 1080966172666970119) (lf 1253511) (lf 1253511)) (node (lf 3825541157) (lf 14362083414) (lf 3825541157) (lf 3825541157)) (node (lf 5973286981) (lf 6493974572352735019030) (lf 5973286981) (lf 5973286981)) (lf 7584210991)) (node (node (lf 10805715085) (lf 117654187327516) (lf 10805715085) (lf 10805715085)) (node (lf 34637770743823) (lf 9371972927815693402198) (lf 34637770743823) (lf 34637770743823)) (node (lf 131955221430472) (lf 6494001599448057430048) (lf 131955221430472) (lf 131955221430472)) (lf 2072701)) (node (node (lf 102815008776339) (lf 119858310889516) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930791) (lf 8117306059743079727116) (lf 34638441930791) (lf 34638441930791)) (node (lf 68725718605901) (lf 846773493277622320) (lf 68725718605901) (lf 68725718605901)) (lf 3178785)) (node (node (lf 105014032031887) (lf 9371927873127721943092) (lf 105014032031887) (lf 105014032031887)) (node (lf 103916332548268) (lf 7010555459613533536270) (lf 103916332548268) (lf 103916332548268)) (lf 66527500755045) (lf 3293529)))) (node (node (node (node (lf 1138821) (lf 3391851) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 1144014369366736950) (lf 2617548835) (lf 2617548835)) (node (lf 140200551866543) (lf 6493947549655459119124) (lf 140200551866543) (lf 140200551866543)) (lf 9150666052579047833768)) (node (node (lf 11476787339) (lf 16912539772) (lf 11476787339) (lf 11476787339)) (node (lf 11745468587) (lf 126459138850916) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 7969849206241004863510) (lf 13758980235) (lf 13758980235)) (lf 16175194345)) (node (node (lf 99516071190675) (lf 9371756724247253647390) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781442908838841073806) (lf 5903597691702104670220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 7010609512704666730528) (lf 48934106488855) (lf 48934106488855)) (lf 8523817057)) (node (node (lf 51129237069837) (lf 819750796135940142) (lf 51129237069837) (lf 51129237069837)) (node (lf 11511025036863824265240) (lf 8117423153333391573004) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 69825498701855) (lf 8560145037491505184828) (lf 69825498701855) (lf 69825498701855)) (lf 3457327))) (node (node (node (lf 303109) (lf 3375485) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 981886979791339578) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 6936723450620822208532) (lf 1613893) (lf 1613893)) (lf 1958091)) (node (node (lf 7527046280383705464964) (lf 837764092583575580) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651620) (lf 981896875395989580) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832738501) (lf 8117306067439661121562) (lf 14832738501) (lf 14832738501)) (lf 8389566565)) (node (node (lf 7896026205551489900678) (lf 138549069316126) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030833321) (lf 666609716973174796) (lf 132503030833321) (lf 132503030833321)) (node (lf 12691900407449987498008) (lf 8117540257918819696672) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3260681)) (node (node (lf 18144022454295) (lf 981880382721572910) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124558541550665754) (lf 5903633721598635327502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321753) (lf 990899676470018116) (lf 6510321753) (lf 6510321753)) (lf 3326265))) (node (node (node (lf 139271) (lf 1105948) (lf 139271) (lf 139271)) (node (lf 127005875364007) (lf 131955086458956) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 882786897133862932) (lf 127008023060679) (lf 127008023060679)) (lf 16175177933)) (node (node (lf 7600842271574514024582) (lf 16107044892) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 130304812884109) (lf 1144027563506270286) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893165199) (lf 8117459189826991996954) (lf 13893165199) (lf 13893165199)) (lf 8121032761)) (node (node (lf 10805780629) (lf 9298275992726942973982) (lf 10805780629) (lf 10805780629)) (node (lf 93091568025198314593337380) (lf 6051252709085342334988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 104576584816600607743361050) (lf 792724800190939174) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162391)) (node (node (lf 34636696838159) (lf 126455917625396) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570860085) (lf 6493974567954688507918) (lf 68723570860085) (lf 68723570860085)) (lf 57731273252903) (lf 3539277))) (node (node (node (lf 1646725) (lf 14362402902) (lf 1646725) (lf 1646725)) (node (lf 7046897705) (lf 136353804124246) (lf 7046897705) (lf 7046897705)) (node (lf 1646791) (lf 7969714098252183502870) (lf 1646791) (lf 1646791)) (lf 8523735119)) (node (node (lf 1319057) (lf 1135026961187029020) (lf 1319057) (lf 1319057)) (node (lf 91277957943849737030778894) (lf 1035947767908532314) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131955221397648) (lf 8117315077937450762272) (lf 131955221397648) (lf 131955221397648)) (lf 114852565098911132447113276)) (node (node (lf 120409073901723) (lf 131952938975276) (lf 120409073901723) (lf 120409073901723)) (node (lf 11437260579666835947558) (lf 7010510422517748121612) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 53332555702301) (lf 855780692532379696) (lf 53332555702301) (lf 53332555702301)) (lf 3293473)) (node (node (lf 855771900802187414) (lf 102266795671606) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 138551150149804) (lf 7010591488410552565774) (lf 138551150149804) (lf 138551150149804)) (lf 108807751488355205487820840) (lf 3440987)))) (node (node (node (node (lf 1138823) (lf 3408241) (lf 1138823) (lf 1138823)) (node (lf 93469629776035) (lf 117660227125306) (lf 93469629776035) (lf 93469629776035)) (node (lf 140200551833759) (lf 7969687075554907602964) (lf 140200551833759) (lf 140200551833759)) (lf 893003)) (node (node (lf 7453250302387237781643) (lf 1080977167783411719) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11745452195) (lf 131956831289446) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 891795195900248086) (lf 14698504387) (lf 14698504387)) (lf 16175145137)) (node (node (lf 1237015) (lf 837756398552432670) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 6936615359831718608908) (lf 1450033) (lf 1450033)) (node (lf 12617996333166656897094) (lf 846764697184600096) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 8389533793)) (node (node (lf 51129505521685) (lf 112161863598126) (lf 51129505521685) (lf 51129505521685)) (node (lf 136901614297269) (lf 8117459182130410602508) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451407) (lf 8117540273311982485564) (lf 69825364451407) (lf 69825364451407)) (lf 3309873))) (node (node (node (lf 1351813) (lf 3506557) (lf 1351813) (lf 1351813)) (node (lf 8412526037914533249156) (lf 1144016568389992506) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 8117360107336654782484) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613)) (node (node (lf 43433863667727) (lf 12080021532) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292645) (lf 1135019264605683788) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832738445) (lf 8117360110635189665818) (lf 14832738445) (lf 14832738445)) (lf 2040039)) (node (node (lf 3825410071) (lf 927828391100006430) (lf 3825410071) (lf 3825410071)) (node (lf 8855234388183685070992) (lf 6936651388628737638412) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14564384969) (lf 1044923081460269088) (lf 14564384969) (lf 14564384969)) (lf 3195149)) (node (node (lf 18144022421519) (lf 9372026949020989390894) (lf 18144022421519) (lf 18144022421519)) (node (lf 105016045559979) (lf 7010438366023221690382) (lf 105016045559979) (lf 105016045559979)) (lf 843875) (lf 3473723))) (node (node (node (lf 598021) (lf 11543085063) (lf 598021) (lf 598021)) (node (lf 8486322024707362447494) (lf 117661569302606) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 8486430125394151096454) (lf 5903651740395191353366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906676909)) (node (node (lf 3288473615) (lf 981896874993221660) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488486540) (lf 9150566962934502342742) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071970524325265550) (lf 6125057710773940551712) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16712016057)) (node (node (lf 14563942553) (lf 8855220876281263800364) (lf 14563942553) (lf 14563942553)) (node (lf 101716973625493) (lf 7010483400919983849484) (lf 101716973625493) (lf 101716973625493)) (node (lf 14765744282) (lf 8117423167627042734118) (lf 14765744282) (lf 14765744282)) (lf 3293463)) (node (node (lf 86441664369572614550798358) (lf 139650057355316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33538661785629) (lf 7969714093854136991758) (lf 33538661785629) (lf 33538661785629)) (lf 131407277777095) (lf 3457359))) (node (node (node (lf 1384601) (lf 786439) (lf 1384601) (lf 1384601)) (node (lf 15637749927) (lf 125358956118106) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 738672808569372694) (lf 14564270277) (lf 14564270277)) (lf 17114734831)) (node (node (lf 1812111379) (lf 1144052852273938460) (lf 1812111379) (lf 1812111379)) (node (lf 105015240155303) (lf 9371972930014716657754) (lf 105015240155303) (lf 105015240155303)) (node (lf 6107586579) (lf 6936768493214165762080) (lf 6107586579) (lf 6107586579)) (lf 16980345020)) (node (node (lf 981871590588432522) (lf 8855355984270085161004) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105015777091735) (lf 8117360102938608271372) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353243) (lf 990888681353740336) (lf 16980353243) (lf 16980353243)) (lf 3260709)) (node (node (lf 1318945) (lf 117659958689846) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 7969849201842958352398) (lf 69823216705591) (lf 69823216705591)) (lf 128108608659625) (lf 3318163))))) (node (node (node (node (node (lf 155655) (lf 3359079) (lf 155655) (lf 155655)) (node (lf 10625756950164884619280) (lf 136351656640566) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 69823216672815) (lf 1044913185855619086) (lf 69823216672815) (lf 69823216672815)) (lf 132506789388457)) (node (node (lf 1006739467) (lf 16107217008) (lf 1006739467) (lf 1006739467)) (node (lf 15637815465) (lf 139652607492186) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 7969822184643240591382) (lf 1663051) (lf 1663051)) (lf 17114718415)) (node (node (lf 84672462880915) (lf 6715398556030482104350) (lf 84672462880915) (lf 84672462880915)) (node (lf 96218744414351) (lf 1144039658134208608) (lf 96218744414351) (lf 96218744414351)) (node (lf 14765719748) (lf 792721501656055840) (lf 14765719748) (lf 14765719748)) (lf 8523604031)) (node (node (lf 18143888236557) (lf 981879283209945132) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642742935) (lf 8117396131735627300876) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825498701915) (lf 855785090578890808) (lf 69825498701915) (lf 69825498701915)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3473779) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 136351925076026) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1144019321196232862) (lf 6789122476433113088020) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 811083)) (node (node (lf 81000833945388945089052676) (lf 1080990361923141639) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 6862972516324592599178) (lf 138554572243056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285601153092) (lf 6493974574551758274586) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 811091)) (node (node (lf 118208171548823) (lf 113260301500446) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914795094032) (lf 6493920523659648335884) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14564384919) (lf 8117423164328507850784) (lf 14564384919) (lf 14564384919)) (lf 3195139)) (node (node (lf 51129237020685) (lf 126455514972206) (lf 51129237020685) (lf 51129237020685)) (node (lf 1116994424628740248) (lf 5903624714399380570126) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825364418591) (lf 7969885257028256448574) (lf 69825364418591) (lf 69825364418591)) (lf 3408183))) (node (node (node (lf 319495) (lf 3441023) (lf 319495) (lf 319495)) (node (lf 88858040197222780681601030) (lf 9372080998813587701818) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15369576645) (lf 828743701605318676) (lf 15369576645) (lf 15369576645)) (lf 7315693645)) (node (node (lf 96217938927759) (lf 13690830876) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915460059277) (lf 9150548944137946316878) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 828747000140202010) (lf 1695823) (lf 1695823)) (lf 2089143)) (node (node (lf 3825475609) (lf 981871586628550686) (lf 3825475609) (lf 3825475609)) (node (lf 3959857203) (lf 6493947545257412608012) (lf 3959857203) (lf 3959857203)) (node (lf 16711884953) (lf 7969840206738331500580) (lf 16711884953) (lf 16711884953)) (lf 3244303)) (node (node (lf 52231030448159) (lf 7600896326860307644468) (lf 52231030448159) (lf 52231030448159)) (node (lf 104466222637210) (lf 5903651735997144842254) (lf 104466222637210) (lf 104466222637210)) (lf 128108474179749) (lf 3195205))) (node (node (node (lf 598057) (lf 100064618610742) (lf 598057) (lf 598057)) (node (lf 3825541159) (lf 138552290541646) (lf 3825541159) (lf 3825541159)) (node (lf 4899528773) (lf 7969687076654419230742) (lf 4899528773) (lf 4899528773)) (lf 7584211047)) (node (node (lf 10805715087) (lf 113256140750876) (lf 10805715087) (lf 10805715087)) (node (lf 26941189316623) (lf 1080981565830070358) (lf 26941189316623) (lf 26941189316623)) (node (lf 16174932113) (lf 8117306070738196004896) (lf 16174932113) (lf 16174932113)) (lf 1040507)) (node (node (lf 50029859676187) (lf 112161729380396) (lf 50029859676187) (lf 50029859676187)) (node (lf 103366241058964) (lf 720652912501719052) (lf 103366241058964) (lf 103366241058964)) (node (lf 53332555817037) (lf 7010609521500759752752) (lf 53332555817037) (lf 53332555817037)) (lf 3522845)) (node (node (lf 105014166282383) (lf 9371909858729212428340) (lf 105014166282383) (lf 105014166282383)) (node (lf 139100906021045) (lf 738668410522861582) (lf 139100906021045) (lf 139100906021045)) (lf 15503777959) (lf 3490135)))) (node (node (node (node (lf 286731) (lf 3228009) (lf 286731) (lf 286731)) (node (lf 10805821584) (lf 963870382258569270) (lf 10805821584) (lf 10805821584)) (node (lf 105015911309471) (lf 8117243013746342936596) (lf 105015911309471) (lf 105015911309471)) (lf 9150666052579048063144)) (node (node (lf 11476770955) (lf 16644104312) (lf 11476770955) (lf 11476770955)) (node (lf 3959791659) (lf 16643981408) (lf 3959791659) (lf 3959791659)) (node (lf 13893214411) (lf 7305757412386998288406) (lf 13893214411) (lf 13893214411)) (lf 7584210993)) (node (node (lf 10182728842672787832836) (lf 6862999530218191224862) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 131404458745999) (lf 792716004433461270) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 7969822190140798730272) (lf 1761367) (lf 1761367)) (lf 8523849841)) (node (node (lf 33537051025429) (lf 9372062976718496792620) (lf 33537051025429) (lf 33537051025429)) (node (lf 855785096552431766) (lf 8117414146134136815628) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 53332690001951) (lf 7231979464182001549372) (lf 53332690001951) (lf 53332690001951)) (lf 3506477))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 9371873833230728282170) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713411) (lf 8117288049742616723476) (lf 13624713411) (lf 13624713411)) (lf 1958125)) (node (node (lf 112711552868493) (lf 981871586225405980) (lf 112711552868493) (lf 112711552868493)) (node (lf 33538393350157) (lf 139654889193596) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832738507) (lf 7969714100451206758426) (lf 14832738507) (lf 14832738507)) (lf 8389599349)) (node (node (lf 6715326495144419672198) (lf 126454441230366) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030849709) (lf 7305577262904345001996) (lf 132503030849709) (lf 132503030849709)) (node (lf 66526963769431) (lf 882793494203629600) (lf 66526963769431) (lf 66526963769431)) (lf 3383707)) (node (node (lf 85837127663781805736280076) (lf 139649654702126) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1531963) (lf 7010429358823966933006) (lf 1531963) (lf 1531963)) (node (lf 6510338137) (lf 972881979425620030) (lf 6510338137) (lf 6510338137)) (lf 3227961))) (node (node (node (lf 1368199) (lf 3342721) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 13690994764) (lf 100617059377319) (lf 100617059377319)) (node (lf 56630687948871) (lf 7231979442191768993812) (lf 56630687948871) (lf 56630687948871)) (lf 7315497005)) (node (node (lf 7600770206283894702214) (lf 786460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103915728511117) (lf 9150566958536455831630) (lf 103915728511117) (lf 103915728511117)) (node (lf 13893198023) (lf 846761398649716762) (lf 13893198023) (lf 13893198023)) (lf 1144050660230742198)) (node (node (lf 10805780631) (lf 1134993975838244894) (lf 10805780631) (lf 10805780631)) (node (lf 33538930286613) (lf 7969687071156861091852) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961290) (lf 990882084283973668) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3227925)) (node (node (lf 34636696870927) (lf 117659824472116) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 7010456380421731205134) (lf 1548349) (lf 1548349)) (lf 127558718357668) (lf 3391821))) (node (node (node (lf 1384583) (lf 13691297868) (lf 1384583) (lf 1384583)) (node (lf 7046766629) (lf 125358687682646) (lf 7046766629) (lf 7046766629)) (node (lf 7047028805) (lf 6789122477532624715798) (lf 7047028805) (lf 7047028805)) (lf 8523735143)) (node (node (lf 11879456909) (lf 1135024762163740700) (lf 11879456909) (lf 11879456909)) (node (lf 34637770711055) (lf 9372026971011221946454) (lf 34637770711055) (lf 34637770711055)) (node (lf 113263389507728) (lf 6936723457217891975200) (lf 113263389507728) (lf 113263389507728)) (lf 8389566525)) (node (node (lf 120407194820755) (lf 11543511084) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638441930775) (lf 738667311011233804) (lf 34638441930775) (lf 34638441930775)) (node (lf 51133398229021) (lf 7231979457584931782704) (lf 51133398229021) (lf 51133398229021)) (lf 3211553)) (node (node (lf 105014031999119) (lf 1080962874132398132) (lf 105014031999119) (lf 105014031999119)) (node (lf 138551150198964) (lf 7969786151448175050766) (lf 138551150198964) (lf 138551150198964)) (lf 57731273498697) (lf 3342681)))) (node (node (node (node (lf 1204357) (lf 3457387) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 9372026953419035902006) (lf 11208532131) (lf 11208532131)) (node (lf 140200551866527) (lf 6789095454835348815892) (lf 140200551866527) (lf 140200551866527)) (lf 9150666052578913616040)) (node (node (lf 13624270987) (lf 17046741118) (lf 13624270987) (lf 13624270987)) (node (lf 11611234467) (lf 131956697071716) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 8117423158830949711894) (lf 13893198019) (lf 13893198019)) (lf 16175194289)) (node (node (lf 12147925139) (lf 100066161770526) (lf 12147925139) (lf 12147925139)) (node (lf 8781505959783715651726) (lf 6051171644292049518604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 52232641470535) (lf 7231970441589584003104) (lf 52232641470535) (lf 52232641470535)) (lf 8523751521)) (node (node (lf 51131384569883) (lf 102266258800686) (lf 51131384569883) (lf 51131384569883)) (node (lf 11511308765289750265880) (lf 855760901323079692) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 52232909938767) (lf 882808887366418492) (lf 52232909938767) (lf 52232909938767)) (lf 3211569))) (node (node (node (lf 565253) (lf 3391869) (lf 565253) (lf 565253)) (node (lf 125906229502117) (lf 9150566947541339553850) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530236715075) (lf 7010510426915794632724) (lf 55530236715075) (lf 55530236715075)) (lf 1958059)) (node (node (lf 918828891447050372) (lf 11543085084) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 90673421238059478307651596) (lf 9298140910026889052236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15906480325) (lf 8117315074638915878938) (lf 15906480325) (lf 15906480325)) (lf 8389566517)) (node (node (lf 7896026205551422750854) (lf 139648580960286) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 132503030833297) (lf 5682272791614206427148) (lf 132503030833297) (lf 132503030833297)) (node (lf 12691900403601495359512) (lf 972865486751203360) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3293449)) (node (node (lf 18144022454287) (lf 1026916379263762478) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550600218) (lf 6493929531958414721038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321697) (lf 990910671586295896) (lf 6510321697) (lf 6510321697)) (lf 3359035))) (node (node (node (lf 204807) (lf 10604306462) (lf 204807) (lf 204807)) (node (lf 6715398561535624495238) (lf 136353133035596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211393151171) (lf 8117459186528457113620) (lf 118211393151171) (lf 118211393151171)) (lf 16175177901)) (node (node (lf 1187857) (lf 16643981340) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 981902372954128470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040714383) (lf 8117540254620284813338) (lf 16040714383) (lf 16040714383)) (lf 8120901689)) (node (node (lf 12416393365) (lf 9372062969021915398174) (lf 12416393365) (lf 12416393365)) (node (lf 93091568025198314593337364) (lf 6493974566855176880140) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 104576584825607806998102042) (lf 8560081975002093977638) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211543)) (node (node (lf 52228882882575) (lf 131953475846196) (lf 52228882882575) (lf 52228882882575)) (node (lf 33539064438813) (lf 6789122473134578204686) (lf 33539064438813) (lf 33539064438813)) (lf 13208364209916567371846) (lf 3359055))) (node (node (node (lf 1253521) (lf 14630821978) (lf 1253521) (lf 1253521)) (node (lf 11342766245) (lf 138552827412566) (lf 11342766245) (lf 11342766245)) (node (lf 14564270279) (lf 8117288050842128351254) (lf 14564270279) (lf 14564270279)) (lf 8523735087)) (node (node (lf 1450129) (lf 1144034160575987740) (lf 1450129) (lf 1450129)) (node (lf 97318524510375) (lf 1080983764853325914) (lf 97318524510375) (lf 97318524510375)) (node (lf 131955087179920) (lf 747685505382268960) (lf 131955087179920) (lf 131955087179920)) (lf 139104127525053)) (node (node (lf 120409073868947) (lf 136350985551916) (lf 120409073868947) (lf 120409073868947)) (node (lf 11437260579666835947542) (lf 6936768482219049484300) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 68725987057693) (lf 8560145030894435418160) (lf 68725987057693) (lf 68725987057693)) (lf 3178789)) (node (node (lf 855771900802187406) (lf 837769592691966006) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 1564735) (lf 828740403070435342) (lf 1564735) (lf 1564735)) (lf 108807751488355205353373736) (lf 3473755)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (node (lf 140200551768223) (lf 8117261028144852451348) (lf 140200551768223) (lf 140200551768223)) (lf 892971)) (node (node (lf 1155085) (lf 117656804655190) (lf 1155085) (lf 1155085)) (node (lf 12550791339) (lf 136354877866086) (lf 12550791339) (lf 12550791339)) (node (lf 14698504331) (lf 972859989193064470) (lf 14698504331) (lf 14698504331)) (lf 1085498367919587504)) (node (node (lf 47832447049751) (lf 8855274911780210950174) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688749) (lf 7010402336126691033100) (lf 62125695688749) (lf 62125695688749)) (node (lf 12617996333166656897046) (lf 8560136014899087638560) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 8121098337)) (node (node (lf 33537319477261) (lf 113261375242286) (lf 33537319477261) (lf 33537319477261)) (node (lf 136901614280873) (lf 8117540246923703418892) (lf 136901614280873) (lf 136901614280873)) (node (lf 52232909873183) (lf 972880879913992252) (lf 52232909873183) (lf 52232909873183)) (lf 3375413))) (node (node (node (lf 1613957) (lf 3539325) (lf 1613957) (lf 1613957)) (node (lf 8412526040113556504708) (lf 9371972912422530613306) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931139) (lf 6936804515414115024916) (lf 13758931139) (lf 13758931139)) (lf 7584194661)) (node (node (lf 81604190059559036492267526) (lf 12214255644) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511147) (lf 1144026463994642508) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906480269) (lf 792718203121172506) (lf 15906480269) (lf 15906480269)) (lf 2040023)) (node (node (lf 5972893719) (lf 9371873817837565493278) (lf 5972893719) (lf 5972893719)) (node (lf 1080961229026328720) (lf 7010438364923710062604) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16711885015) (lf 7010555471708161441828) (lf 16711885015) (lf 16711885015)) (lf 3244301)) (node (node (lf 34636831121431) (lf 9372062977818008420398) (lf 34636831121431) (lf 34636831121431)) (node (lf 105016045559963) (lf 7969669057857863204878) (lf 105016045559963) (lf 105016045559963)) (lf 1876069) (lf 3506491))) (node (node (node (lf 204817) (lf 1026915279751708679) (lf 204817) (lf 204817)) (node (lf 8486322024707295297670) (lf 119860592590926) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466154191170060422) (lf 6493947550754970746902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16980484301)) (node (node (lf 2214731789) (lf 112156629106716) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 9298140915524447191126) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893214409) (lf 6493992592248802672672) (lf 13893214409) (lf 13893214409)) (lf 16711884985)) (node (node (lf 14564139161) (lf 98967589650476) (lf 14564139161) (lf 14564139161)) (node (lf 103915996881045) (lf 7231844329804901122060) (lf 103915996881045) (lf 103915996881045)) (node (lf 120960977551514) (lf 855775194974240806) (lf 120960977551514) (lf 120960977551514)) (lf 3326231)) (node (node (lf 88521357615255) (lf 9298086853637220974644) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 8117288046444081840142) (lf 68723570810925) (lf 68723570810925)) (lf 15638257863) (lf 3490127))) (node (node (node (lf 1646745) (lf 1106016) (lf 1646745) (lf 1646745)) (node (lf 11879653541) (lf 126458467762266) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 747680007824130070) (lf 15638012101) (lf 15638012101)) (lf 16175194319)) (node (node (lf 1812127763) (lf 6862963501421172195358) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 9372026973210245202010) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832836805) (lf 7010555469509138186272) (lf 14832836805) (lf 14832836805)) (lf 139104060407996)) (node (node (lf 981886983952621714) (lf 8043744281021662281772) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819308727) (lf 792710506539778060) (lf 12819308727) (lf 12819308727)) (node (lf 16980353229) (lf 1044931877553291312) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 18144022470681) (lf 119858981978166) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576082975) (lf 8117423154432903200782) (lf 34638576082975) (lf 34638576082975)) (lf 136905372803303) (lf 3514795))))) (node (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (node (lf 88521290481808) (lf 138550679928886) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216672799) (lf 5903633724897170210836) (lf 69823216672799) (lf 69823216672799)) (lf 136905372803273)) (node (node (lf 1812045835) (lf 16107044871) (lf 1812045835) (lf 1812045835)) (node (lf 15637881001) (lf 15301640288) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 8117396137233185439766) (lf 5302231115) (lf 5302231115)) (lf 17114718383)) (node (node (lf 1220629) (lf 95668115193886) (lf 1220629) (lf 1220629)) (node (lf 105015105904783) (lf 1144040757645852768) (lf 105015105904783) (lf 105015105904783)) (node (lf 14765719700) (lf 8560081971703559094304) (lf 14765719700) (lf 14765719700)) (lf 14093884496544365527102)) (node (node (lf 33537319477275) (lf 9371927868729675431980) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819292327) (lf 828739303558807564) (lf 12819292327) (lf 12819292327)) (node (lf 53332690034719) (lf 891813887597920312) (lf 53332690034719) (lf 53332690034719)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608580) (lf 138550948364346) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1144019320927797406) (lf 6936696429023057936404) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 811051)) (node (node (lf 81000834017446539126980612) (lf 1144046255204073479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 139654083887216) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601153036) (lf 6789122479731647971354) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 811059)) (node (node (lf 118208171532435) (lf 117658348077086) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124826914660876304) (lf 6789068428839538032652) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430036119) (lf 855771896439357472) (lf 14430036119) (lf 14430036119)) (lf 3227907)) (node (node (lf 51131384569877) (lf 131953073193006) (lf 51131384569877) (lf 51131384569877)) (node (lf 9150418326558640242840) (lf 6124985643284297842702) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 69825364353055) (lf 8117459209618201296958) (lf 69825364353055) (lf 69825364353055)) (lf 3424567))) (node (node (node (lf 581639) (lf 3473791) (lf 581639) (lf 581639)) (node (lf 88859811084653856798556166) (lf 113263388508236) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369609413) (lf 7010609506107596963860) (lf 15369609413) (lf 15369609413)) (lf 7315693613)) (node (node (lf 113810124955787) (lf 13825064988) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915728511141) (lf 9298122896727891165262) (lf 103915728511141) (lf 103915728511141)) (node (lf 12322920488879339946054) (lf 7010609509406131847194) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1892567)) (node (node (lf 5972959257) (lf 9150566932148176764958) (lf 5972959257) (lf 5972959257)) (node (lf 3959873587) (lf 6789095450437302304780) (lf 3959873587) (lf 3959873587)) (node (lf 1117012018962432152) (lf 846766896207855652) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 3260687)) (node (node (lf 17044242358287) (lf 9371783757939645825076) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844155546) (lf 6493947546356924235790) (lf 855787295844155546) (lf 855787295844155546)) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 79791760605869320014184452) (lf 1080963973643681799) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046766631) (lf 139651802185806) (lf 7046766631) (lf 7046766631)) (node (lf 5973286983) (lf 8117261029244364079126) (lf 5973286983) (lf 5973286983)) (lf 8523751535)) (node (node (lf 11879456911) (lf 1144027563506122780) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994319) (lf 1135024762163822678) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174915785) (lf 738678306127511584) (lf 16174915785) (lf 16174915785)) (lf 1007707)) (node (node (lf 50031738724379) (lf 113261241024556) (lf 50031738724379) (lf 50031738724379)) (node (lf 846777897163456660) (lf 6936714439023520940044) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 68725987057755) (lf 7969840213335401267248) (lf 68725987057755) (lf 68725987057755)) (lf 3408159)) (node (node (lf 87421577519247) (lf 981883681256456244) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021037) (lf 8117315068041846112270) (lf 139100906021037) (lf 139100906021037)) (lf 1908841) (lf 3227993)))) (node (node (node (node (lf 286739) (lf 3309929) (lf 286739) (lf 286739)) (node (lf 10805772432) (lf 981884780768084022) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866551) (lf 675621314274443284) (lf 140200551866551) (lf 140200551866551)) (lf 8855486620552901755048)) (node (node (lf 13624254603) (lf 16912523388) (lf 13624254603) (lf 13624254603)) (node (lf 3959808043) (lf 16912449632) (lf 3959808043) (lf 3959808043)) (node (lf 13758980291) (lf 7969840199041750106134) (lf 13758980291) (lf 13758980291)) (lf 7584161841)) (node (node (lf 10182836929063844724740) (lf 98966650126366) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7010555477762724118670) (lf 120952923603036) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775721031) (lf 8117396142730743578656) (lf 52232775721031) (lf 52232775721031)) (lf 8523849825)) (node (node (lf 51129237069845) (lf 98967723868206) (lf 51129237069845) (lf 51129237069845)) (node (lf 1515577) (lf 846753702068322316) (lf 1515577) (lf 1515577)) (node (lf 69825498701903) (lf 8117423179721670639676) (lf 69825498701903) (lf 69825498701903)) (lf 3522861))) (node (node (node (lf 106501) (lf 3187075) (lf 106501) (lf 106501)) (node (lf 125906229436579) (lf 8043744288718243676218) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624729795) (lf 720657310548230164) (lf 13624729795) (lf 13624729795)) (lf 1941707)) (node (node (lf 774698310208405636) (lf 86867861291036) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538124849165) (lf 8043744298613848326220) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980237) (lf 8117288053041151606810) (lf 13758980237) (lf 13758980237)) (lf 8121131109)) (node (node (lf 7895918115861830975622) (lf 131951999451166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849705) (lf 7969660049559096819724) (lf 132503030849705) (lf 132503030849705)) (node (lf 12691900407449987498056) (lf 8117459193125526880288) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3211529)) (node (node (lf 85837127663780156267462668) (lf 927837187193028654) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 34638710399003) (lf 666610816484802574) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332690018337) (lf 990896377935134782) (lf 53332690018337) (lf 53332690018337)) (lf 3277113))) (node (node (node (lf 1630343) (lf 131950321729543) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 125358016593996) (lf 100617059360931) (lf 100617059360931)) (node (lf 98530627489893313900199942) (lf 8117423157731438084116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175177957)) (node (node (lf 7600842263877932630150) (lf 15301640220) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103915460010125) (lf 9371927887421373104206) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893197967) (lf 8117423161029972967450) (lf 13893197967) (lf 13893197967)) (lf 2039929)) (node (node (lf 12416393367) (lf 1144001175227203614) (lf 12416393367) (lf 12416393367)) (node (lf 31339638464533) (lf 8117261023746805940236) (lf 31339638464533) (lf 31339638464533)) (node (lf 104576584825608357357961242) (lf 6789194543922755797030) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277077)) (node (node (lf 52228882915343) (lf 119858847760436) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 8117261024846317568014) (lf 33539064504365) (lf 33539064504365)) (lf 129757741613220) (lf 3440973))) (node (node (node (lf 1646727) (lf 13690830855) (lf 1646727) (lf 1646727)) (node (lf 3825606697) (lf 126458199326806) (lf 3825606697) (lf 3825606697)) (node (lf 7047159881) (lf 6936696430122569564182) (lf 7047159881) (lf 7047159881)) (lf 7449927759)) (node (node (lf 1187981) (lf 1144031961552699420) (lf 1187981) (lf 1187981)) (node (lf 91277957943850287122169894) (lf 9372081014206750490710) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1080977173958426768) (lf 7010510433512864399392) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 8389500989)) (node (node (lf 102815008776331) (lf 125355869110316) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772698647) (lf 6494001588452941152268) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725718605853) (lf 7969849220534656024624) (lf 68725718605853) (lf 68725718605853)) (lf 3244321)) (node (node (lf 7010483411371519295630) (lf 1144013269855109172) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 138551150198956) (lf 8117360104038119899150) (lf 138551150198956) (lf 138551150198956)) (lf 66528037642343) (lf 3359067)))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 112162668904506) (lf 11476967587) (lf 11476967587)) (node (lf 105015642808479) (lf 6936669407425293664276) (lf 105015642808479) (lf 105015642808479)) (lf 909421)) (node (node (lf 11476885643) (lf 17046757502) (lf 11476885643) (lf 11476885643)) (node (lf 12550774955) (lf 136354743648356) (lf 12550774955) (lf 12550774955)) (node (lf 14698537163) (lf 855766398881218582) (lf 14698537163) (lf 14698537163)) (lf 16175177961)) (node (node (lf 12147957909) (lf 819742000042917918) (lf 12147957909) (lf 12147957909)) (node (lf 8781505959783715618958) (lf 6124958620587021942796) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 47834326425623) (lf 7969840204539308245024) (lf 47834326425623) (lf 47834326425623)) (lf 8389599345)) (node (node (lf 18143888187405) (lf 837765194645454894) (lf 18143888187405) (lf 18143888187405)) (node (lf 11511308765289616048152) (lf 8117450174931155845132) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 69825364451415) (lf 7969885255928744820796) (lf 69825364451415) (lf 69825364451415)) (lf 3244337))) (node (node (node (lf 1155205) (lf 3416479) (lf 1155205) (lf 1155205)) (node (lf 6641602578041397330052) (lf 9371927876426256826426) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 55530505183301) (lf 6936768486617095995412) (lf 55530505183301) (lf 55530505183301)) (lf 1663147)) (node (node (lf 918828891648401540) (lf 1135001672419213340) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 90673421238057828838834188) (lf 1026932871938179148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758931085) (lf 7010555466210603302938) (lf 13758931085) (lf 13758931085)) (lf 7852564533)) (node (node (lf 1677910037) (lf 7896134291938117009438) (lf 1677910037) (lf 1677910037)) (node (lf 797232803100295312) (lf 5903633720499123699724) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 103972048137830297584074776) (lf 990879885260718112) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3326217)) (node (node (lf 34636831121435) (lf 1035923578652721198) (lf 34636831121435) (lf 34636831121435)) (node (lf 94905178115550791936065562) (lf 6789077437138304417806) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288929) (lf 8560280160873489334360) (lf 6510288929) (lf 6510288929)) (lf 3391803))) (node (node (node (lf 335879) (lf 963857190736281630) (lf 335879) (lf 335879)) (node (lf 8486285992611741450374) (lf 138552156323916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023109831) (lf 972858889681436692) (lf 127008023109831) (lf 127008023109831)) (lf 16980484325)) (node (node (lf 1140973581) (lf 16912449564) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486564) (lf 8412697199984778100822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 113813078204559) (lf 972862188216320026) (lf 113813078204559) (lf 113813078204559)) (lf 13872496542763149099064)) (node (node (lf 14563877013) (lf 9372080983420424912926) (lf 14563877013) (lf 14563877013)) (node (lf 103916265447589) (lf 6789122472035066576908) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733373595) (lf 8560118003799113007142) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 52231030431767) (lf 136351522422836) (lf 52231030431767) (lf 52231030431767)) (node (lf 68723570860077) (lf 6936696425724523053070) (lf 68723570860077) (lf 68723570860077)) (lf 13208364209916567371814) (lf 3408207))) (node (node (node (lf 1384593) (lf 786437) (lf 1384593) (lf 1384593)) (node (lf 11879653543) (lf 139652339056726) (lf 11879653543) (lf 11879653543)) (node (lf 15638012103) (lf 720658410059857942) (lf 15638012103) (lf 15638012103)) (lf 7449731119)) (node (node (lf 1204243) (lf 138546787385372) (lf 1204243) (lf 1204243)) (node (lf 105015240155307) (lf 1135026961187078234) (lf 105015240155307) (lf 105015240155307)) (node (lf 6107619411) (lf 8560036935707285307424) (lf 6107619411) (lf 6107619411)) (lf 16980476124)) (node (node (lf 120409073868939) (lf 138550008840236) (lf 120409073868939) (lf 120409073868939)) (node (lf 11437260579116744491030) (lf 7010555458514021908492) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 68725718491165) (lf 882802290296651824) (lf 68725718491165) (lf 68725718491165)) (lf 3195173)) (node (node (lf 855771900802154638) (lf 112162400469046) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 34638576148527) (lf 7010609502809062080526) (lf 34638576148527) (lf 34638576148527)) (lf 132506789404901) (lf 3490139)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 12483035194) (lf 55528894341157) (lf 55528894341157)) (node (lf 860289795624386718) (lf 693635712783958036) (lf 860289795624386718) (lf 860289795624386718)) (lf 909411)) (node (node (lf 42333143965709) (lf 119855827910746) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452171) (lf 138553901154406) (lf 11745452171) (lf 11745452171)) (node (lf 8043708269824413548682) (lf 990874387702579222) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 958563)) (node (node (lf 84022336846697872777953286) (lf 9150422816960100646942) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672337) (lf 639588119208902668) (lf 62125695672337) (lf 62125695672337)) (node (lf 12617996332616565440534) (lf 7231979448788838760480) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 1729451534465302640)) (node (node (lf 51129505521677) (lf 117659421818926) (lf 51129505521677) (lf 51129505521677)) (node (lf 136901614280857) (lf 972854491634925580) (lf 136901614280857) (lf 136901614280857)) (node (lf 69825364451359) (lf 990895278423507004) (lf 69825364451359) (lf 69825364451359)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855876) (lf 9372026955618059157562) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 7010591491709087449108) (lf 125907840311491) (lf 125907840311491)) (lf 7584194637)) (node (node (lf 81605370651179753903570950) (lf 12482723868) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318390292621) (lf 9372062994310682837068) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 6936804518712649908250) (lf 121509793800333) (lf 121509793800333)) (lf 2039991)) (node (node (lf 2214797333) (lf 8043744273325080887326) (lf 2214797333) (lf 2214797333)) (node (lf 1080961229026295952) (lf 8117243009348296425484) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384921) (lf 7969786163542802956324) (lf 14564384921) (lf 14564384921)) (lf 3260685)) (node (node (lf 52229017165847) (lf 100067638165556) (lf 52229017165847) (lf 52229017165847)) (node (lf 103916399583387) (lf 8117243010447808053262) (lf 103916399583387) (lf 103916399583387)) (lf 57731139018789) (lf 3522875))) (node (node (node (lf 335889) (lf 1135001672419213319) (lf 335889) (lf 335889)) (node (lf 1384489) (lf 13825212494) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093574) (lf 6789095455934860443670) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16980484269)) (node (node (lf 3288473613) (lf 1135019264605519900) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 9371927891819419615318) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16174932173) (lf 6789140497428692369440) (lf 16174932173) (lf 16174932173)) (lf 136904835801273)) (node (node (lf 7969822190145161576596) (lf 100067101294636) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442524836) (lf 7305631306099873546252) (lf 103366442524836) (lf 103366442524836)) (node (lf 120960977551514) (lf 972868785286086694) (lf 120960977551514) (lf 120960977551514)) (lf 3375389)) (node (node (lf 88521357615247) (lf 8043744285419708792884) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723570810909) (lf 720654012013346830) (lf 68723570810909) (lf 68723570810909)) (lf 15638257831) (lf 3408215))) (node (node (node (lf 1646761) (lf 15301910628) (lf 1646761) (lf 1646761)) (node (lf 12416524453) (lf 131956025983066) (lf 12416524453) (lf 12416524453)) (node (lf 1777865) (lf 7010555464011580047382) (lf 1777865) (lf 1777865)) (lf 16175194287)) (node (node (lf 10134659219) (lf 94568603549726) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 9372081016405773746266) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836757) (lf 7231916398394055458848) (lf 14832836757) (lf 14832836757)) (lf 2089087)) (node (node (lf 981886983952621706) (lf 963864884700430380) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 101717107859607) (lf 6936804511016068513804) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553297944780) (lf 846777891324133432) (lf 138553297944780) (lf 138553297944780)) (lf 3162407)) (node (node (lf 18144022470673) (lf 12214599734) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705583) (lf 855762000834707470) (lf 69823216705583) (lf 69823216705583)) (lf 132506789404841) (lf 3375461))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (node (lf 88521290481808) (lf 139650191573046) (lf 88521290481808) (lf 88521290481808)) (node (lf 69823216607263) (lf 6936651393026784149524) (lf 69823216607263) (lf 69823216607263)) (lf 136905372803241)) (node (node (lf 9597722763) (lf 16107233392) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 15435874400) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 828744801116946454) (lf 6107537483) (lf 6107537483)) (lf 16040714415)) (node (node (lf 29139004465171) (lf 8043564129339985739806) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015105872015) (lf 1135039055815114848) (lf 105015105872015) (lf 105015105872015)) (node (lf 14497120404) (lf 6936804522011184791584) (lf 14497120404) (lf 14497120404)) (lf 17114710206)) (node (node (lf 51129505521691) (lf 1080958476085887020) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819292311) (lf 7010609501709550452748) (lf 12819292311) (lf 12819292311)) (node (lf 53332690001999) (lf 972878680890736696) (lf 53332690001999) (lf 53332690001999)) (lf 3375405))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 139650460008506) (lf 99517145063587) (lf 99517145063587)) (node (lf 4765294659) (lf 7010483405318030360596) (lf 4765294659) (lf 4765294659)) (lf 614443)) (node (node (lf 81000834017453136398098436) (lf 10603446300) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 33538393350181) (lf 138555109113976) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827939107644646129676) (lf 6936696432321592819738) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 679987)) (node (node (lf 118209782145171) (lf 119857371365406) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318524526761) (lf 6936642381429482881036) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761685827734) (lf 8560145022098342395936) (lf 118761685827734) (lf 118761685827734)) (lf 3416479)) (node (node (lf 51131384569869) (lf 136351119769646) (lf 51131384569869) (lf 51131384569869)) (node (lf 1116994424628641944) (lf 6493920524759159963662) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332690051161) (lf 891817186132803646) (lf 53332690051161) (lf 53332690051161)) (lf 3473719))) (node (node (node (lf 1171591) (lf 3506559) (lf 1171591) (lf 1171591)) (node (lf 88859811120682653817520134) (lf 117661435084876) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 8117414150532183326740) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389501005)) (node (node (lf 113811198828687) (lf 14362001436) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318390243469) (lf 9371909873022863589454) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322920488879339945998) (lf 7969840201240773361690) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1892535)) (node (node (lf 5973155865) (lf 9371927861033094037534) (lf 5973155865) (lf 5973155865)) (node (lf 1482805) (lf 6936669403027247153164) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 8117423166527531106340) (lf 1794139) (lf 1794139)) (lf 3178773)) (node (node (lf 34636696870935) (lf 112162266251316) (lf 34636696870935) (lf 34636696870935)) (node (lf 103366643761306) (lf 6789095451536813932558) (lf 103366643761306) (lf 103366643761306)) (lf 129757943210180) (lf 3260743))) (node (node (node (lf 1187975) (lf 12483338298) (lf 1187975) (lf 1187975)) (node (lf 3288670245) (lf 119861129461846) (lf 3288670245) (lf 3288670245)) (node (lf 7047028807) (lf 693636812295585814) (lf 7047028807) (lf 7047028807)) (lf 7584211023)) (node (node (lf 1187983) (lf 981902372551442460) (lf 1187983) (lf 1187983)) (node (lf 61027123601455) (lf 1144031961552781398) (lf 61027123601455) (lf 61027123601455)) (node (lf 16174915729) (lf 8560027928508030550048) (lf 16174915729) (lf 16174915729)) (lf 1007675)) (node (node (lf 50031738740763) (lf 117659287601196) (lf 50031738740763) (lf 50031738740763)) (node (lf 1499191) (lf 7969732107153134878732) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 8117414165925346115632) (lf 53332555816989) (lf 53332555816989)) (lf 3490079)) (node (node (lf 105014032031895) (lf 8855419039062914973748) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100905971885) (lf 747675609777618958) (lf 139100905971885) (lf 139100905971885)) (lf 62129454243941) (lf 3277145)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1026920777310273590) (lf 1335331) (lf 1335331)) (node (lf 105015911243935) (lf 5903651739295679725588) (lf 105015911243935) (lf 105015911243935)) (lf 9150634525732254580904)) (node (node (lf 10403045515) (lf 16912449543) (lf 10403045515) (lf 10403045515)) (node (lf 3959775243) (lf 17046683744) (lf 3959775243) (lf 3959775243)) (node (lf 14698520779) (lf 846759199626461206) (lf 14698520779) (lf 14698520779)) (lf 13577312605488510992432)) (node (node (lf 10182836931263069331460) (lf 8855247890182446678046) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8781505959783715651750) (lf 5460875833932270125068) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232775720983) (lf 828750298675085344) (lf 52232775720983) (lf 52232775720983)) (lf 8523817073)) (node (node (lf 33537051025421) (lf 100067235512366) (lf 33537051025421) (lf 33537051025421)) (node (lf 66524279136309) (lf 7231979437793722482700) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332689936415) (lf 855787289602146364) (lf 53332689936415) (lf 53332689936415)) (lf 3408175))) (node (node (node (lf 172037) (lf 3219847) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 963872581281824826) (lf 99517413531813) (lf 99517413531813)) (node (lf 111063963566275) (lf 6494001592850987663380) (lf 111063963566275) (lf 111063963566275)) (lf 1941675)) (node (node (lf 918813498284261508) (lf 1144001175226662940) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 90671650296583557193433100) (lf 963882476886474828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121509793849541) (lf 720660609083113498) (lf 121509793849541) (lf 121509793849541)) (lf 8121131061)) (node (node (lf 7896026202252887867526) (lf 136350046027806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132503030849681) (lf 8117234002149041668108) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691792317210438467608) (lf 891800693458386976) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3227913)) (node (node (lf 1302559) (lf 963865984212058158) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 5682272792713718054926) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510338081) (lf 8560280146579838173246) (lf 6510338081) (lf 6510338081)) (lf 3309881))) (node (node (node (lf 57349) (lf 1089564) (lf 57349) (lf 57349)) (node (lf 127005338427555) (lf 126457528238156) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393167559) (lf 855765299369590804) (lf 118211393167559) (lf 118211393167559)) (lf 16980517101)) (node (node (lf 7600842271574581174406) (lf 15435874332) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 130304812884133) (lf 1080977167783559246) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040714439) (lf 855768597904474138) (lf 16040714439) (lf 16040714439)) (lf 8121032793)) (node (node (lf 14563877015) (lf 9372026940224896368670) (lf 14563877015) (lf 14563877015)) (node (lf 33538661720085) (lf 693631314737446924) (lf 33538661720085) (lf 33538661720085)) (node (lf 104576584825608357357895706) (lf 8117360117232259432486) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293461)) (node (node (lf 52231030431771) (lf 12080382004) (lf 52231030431771) (lf 52231030431771)) (node (lf 33539064504349) (lf 693632414249074702) (lf 33539064504349) (lf 33539064504349)) (lf 1892455) (lf 3457357))) (node (node (node (lf 1253509) (lf 14362386518) (lf 1253509) (lf 1253509)) (node (lf 7046832169) (lf 131955757547606) (lf 7046832169) (lf 7046832169)) (node (lf 13490512069) (lf 7010483406417541988374) (lf 13490512069) (lf 13490512069)) (lf 7449927727)) (node (node (lf 11879587985) (lf 119853210615836) (lf 11879587985) (lf 11879587985)) (node (lf 91277957943850287122169870) (lf 1026940568519573594) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131955221430416) (lf 7969741125347505913888) (lf 131955221430416) (lf 131955221430416)) (lf 8389369917)) (node (node (lf 120407194820747) (lf 126455380754476) (lf 120407194820747) (lf 120407194820747)) (node (lf 34638307581975) (lf 6936723446222775697420) (lf 34638307581975) (lf 34638307581975)) (node (lf 68725987057741) (lf 8117423173124600873008) (lf 68725987057741) (lf 68725987057741)) (lf 3277089)) (node (node (lf 720663361889681550) (lf 9372080995515052818484) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1135011022429913260) (lf 792711606051405838) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 66528037642341) (lf 3391835)))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1597573) (lf 1597573)) (node (lf 11476983971) (lf 113262180548666) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 7010456383720266088468) (lf 140200551833775) (lf 140200551833775)) (lf 893027)) (node (node (lf 13624369291) (lf 113258758144078) (lf 13624369291) (lf 13624369291)) (node (lf 11611234443) (lf 139653278580836) (lf 11611234443) (lf 11611234443)) (node (lf 13893197963) (lf 882787996645490710) (lf 13893197963) (lf 13893197963)) (lf 16175177905)) (node (node (lf 810731505810817156) (lf 102265185058846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8781505959233624260750) (lf 6493893502061884063756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232641372183) (lf 8117414157129253093408) (lf 52232641372183) (lf 52232641372183)) (lf 8389599329)) (node (node (lf 33537319477269) (lf 9150422825756193669166) (lf 33537319477269) (lf 33537319477269)) (node (lf 101717107974313) (lf 882782499087351820) (lf 101717107974313) (lf 101717107974313)) (node (lf 52232909938719) (lf 891816086621175868) (lf 52232909938719) (lf 52232909938719)) (lf 3260721))) (node (node (node (lf 1220741) (lf 3441021) (lf 1220741) (lf 1220741)) (node (lf 8412490009117514285188) (lf 1080966172667281466) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953832472922519257092) (lf 7010555462912068419604) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 130857723052202)) (node (node (lf 1171471) (lf 11677319196) (lf 1171471) (lf 1171471)) (node (lf 90673421238059478307602444) (lf 1080976068271931468) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15906611405) (lf 7969786158045244817434) (lf 15906611405) (lf 15906611405)) (lf 2089209)) (node (node (lf 2214797335) (lf 8043708244528061857822) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026328744) (lf 6124994649384040972300) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12691900407449987383320) (lf 8560280130087163756576) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178765)) (node (node (lf 52229017165851) (lf 1144009971320225838) (lf 52229017165851) (lf 52229017165851)) (node (lf 94905178124557991190806554) (lf 6936651389728249266190) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 827491) (lf 1044956066809102428) (lf 827491) (lf 827491)) (lf 3440955))) (node (node (node (lf 598023) (lf 11543814188) (lf 598023) (lf 598023)) (node (lf 8486322021408760414342) (lf 139651667968076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 7896134315035445444742) (lf 990873288190951444) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15906676941)) (node (node (lf 2214731791) (lf 17046683676) (lf 2214731791) (lf 2214731791)) (node (lf 8707655931444491223180) (lf 8855419057754612645974) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532684431) (lf 990876586725834778) (lf 131405532684431) (lf 131405532684431)) (lf 16712016089)) (node (node (lf 12416458905) (lf 95669054717996) (lf 12416458905) (lf 12416458905)) (node (lf 103916265447573) (lf 6936696424625011425292) (lf 103916265447573) (lf 103916265447573)) (node (lf 14765744330) (lf 7969849215037097885734) (lf 14765744330) (lf 14765744330)) (lf 3277079)) (node (node (lf 52231030431759) (lf 138550545711156) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570860061) (lf 7010483402019495477262) (lf 68723570860061) (lf 68723570860061)) (lf 13208364209366475784230) (lf 3440975))) (node (node (node (lf 1646737) (lf 1089632) (lf 1646737) (lf 1646737)) (node (lf 12416524455) (lf 14630518874) (lf 12416524455) (lf 12416524455)) (node (lf 1646789) (lf 8560009908611962896406) (lf 1646789) (lf 1646789)) (lf 16175194343)) (node (node (lf 1543675923) (lf 139646433230876) (lf 1543675923) (lf 1543675923)) (node (lf 97318524510351) (lf 1144034160576036954) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107586627) (lf 6789194540624220913696) (lf 6107586627) (lf 6107586627)) (lf 16980476092)) (node (node (lf 837756402512576650) (lf 139649520484396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015777091751) (lf 7969786150348663422988) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 972874282844225584) (lf 14832853197) (lf 14832853197)) (lf 3227941)) (node (node (lf 855771350710796430) (lf 113261912113206) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 34638576148511) (lf 846754801579950094) (lf 34638576148511) (lf 34638576148511)) (lf 136904835916005) (lf 3539291)))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1144019321196298414) (lf 6051252713483388846100) (lf 1144019321196298414) (lf 1144019321196298414)) (lf 909387)) (node (node (lf 42334217805837) (lf 126452897726560) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758563) (lf 139653412798566) (lf 12550758563) (lf 12550758563)) (node (lf 1679437) (lf 1044917583902130198) (lf 1679437) (lf 1679437)) (lf 958547)) (node (node (lf 84023517438318590189256710) (lf 9371783745845017919518) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 5682263784414951669772) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564384967) (lf 7305766425083811184672) (lf 14564384967) (lf 14564384967)) (lf 1729451534465302624)) (node (node (lf 51131384602653) (lf 119858445107246) (lf 51131384602653) (lf 51131384602653)) (node (lf 833265998702641304) (lf 990868890144440332) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 69825364418639) (lf 1044938474623057980) (lf 69825364418639) (lf 69825364418639)) (lf 3473717))) (node (node (node (lf 122887) (lf 3383707) (lf 122887) (lf 122887)) (node (lf 1368103) (lf 9298276008120105762874) (lf 1368103) (lf 1368103)) (node (lf 15369543875) (lf 7969822183543728963604) (lf 15369543875) (lf 15369543875)) (lf 7584194605)) (node (node (lf 81605370723237347941498886) (lf 102261024309276) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915460059301) (lf 8043744299713359953998) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 7969822186842263846938) (lf 130306960629901) (lf 130306960629901)) (lf 2089191)) (node (node (lf 3825410069) (lf 963857188119035934) (lf 3825410069) (lf 3825410069)) (node (lf 1080961228892078224) (lf 675616916227932172) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 136903762043033) (lf 792723700679311396) (lf 136903762043033) (lf 136903762043033)) (lf 3293453)) (node (node (lf 34636831121423) (lf 819754094670823476) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911211163) (lf 675618015739559950) (lf 105015911211163) (lf 105015911211163)) (lf 107598678076773038304280644) (lf 3350935))) (node (node (node (lf 598033) (lf 11678031918) (lf 598033) (lf 598033)) (node (lf 2751782949) (lf 131955220676686) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489704943750) (lf 6936669408524805292054) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906480301)) (node (node (lf 3288604689) (lf 963883575726948380) (lf 3288604689) (lf 3288604689)) (node (lf 1433647) (lf 1026938369496318038) (lf 1433647) (lf 1433647)) (node (lf 13893214353) (lf 6936714450018637217824) (lf 13893214353) (lf 13893214353)) (lf 136904768684216)) (node (node (lf 1269787) (lf 102266124582956) (lf 1269787) (lf 1269787)) (node (lf 103366442524820) (lf 7969714092754625363980) (lf 103366442524820) (lf 103366442524820)) (node (lf 14698496154) (lf 990883183795601446) (lf 14698496154) (lf 14698496154)) (lf 3473693)) (node (node (lf 105014166282395) (lf 963869282746941492) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 8560009904213916385294) (lf 68723570745373) (lf 68723570745373)) (lf 128108608413863) (lf 3424599))) (node (node (node (lf 7379454317793767374980) (lf 15301640199) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 15637749925) (lf 136354072559706) (lf 15637749925) (lf 15637749925)) (node (lf 1908937) (lf 792716004097916950) (lf 1908937) (lf 1908937)) (lf 16040911055)) (node (node (lf 10403094675) (lf 8043555122140730982430) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 1035953265466703968) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564237461) (lf 7969786161343779700768) (lf 14564237461) (lf 14564237461)) (lf 8523735135)) (node (node (lf 981886983751221386) (lf 8855401020266358947884) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12416639143) (lf 7010591487311040937996) (lf 12416639143) (lf 12416639143)) (node (lf 53332690034775) (lf 7969849224932702535736) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 53328528793629) (lf 126456051843126) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705567) (lf 972855591146553358) (lf 69823216705567) (lf 69823216705567)) (lf 136904835915945) (lf 3391845))))))
set_option maxRecDepth 524288 in
private def p27442 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c068412d809204b2097c049025d04ce02481328263012409840cf808e033a064c0470191032e02380ca816300d405840b5806a02d2095c049025508d601c8234847b00e411e4239807208e211dc0390475111e01d84469dbb011c76e4edb8dc23b6a759c64d1d653ade3298eb68e431c840074ee981920244773c0930c6d3b96013801f09393b7607384cd1db93b8e14880e701da0c446f582d69dc3132c76fc42d08b13b7604980ca8563191410e82b09db71b943718afc9db334a42de8ce29d2b008c24b8e949daf2e4462681951a453b560ac820c9da706040ca8b4c9da32a742258a729d9f3b3c0cc819d16613b3e62b8195173d3b365ac8c270346348a765ccad18e607145ed4ec98032006c0bc4ec792622a340ff88d48f6716e433782410ba91cae39587b29d8b0c6434d478990361e22761c67b0d35370e1468dc29d833a2c4464ebf8bf6364633b869a9b1713d42ca854c9897312c6c847d990361f62625c5bd1b152e3e01b80350076312c68e8195171d3af675d8b570312329a75dc181032a2d1a75cc6e7051a0fd41d7480186a2200440d879e9d6f00d401c832b05220b5a75ac7910f71201e1cc83608faf201c41587d69d6718042e34eb190362002757c40513e13ab633585d28e5f209c39780649d5724141fe89168e5b0194396821e9d53053403f4751905a1d42753c8090fe53a9621885610a05207e41a881f0d511d2641787488a6f11a429b4ea381ee047a750cea10afe16042c18ac69d433a84568859315cd3a862ca859915813a7e564859f15a53a7656e858715992afe2c4858d157d3a6e5478a770b2a29a274cc14f02553a5e3d587949d2b116c26c4e9395560ff44d447a590561e92748c6b5104320ac41086a88fcb209c3f24741905a1d02747ca2507f22812746c8090f7138a628c8e290ba51ce641787389d171c3443b4e8981e201fa56ac58315a91cb63ba872c9d0b3a1454b4e878f6a1e8a398c0650e621f9a3bbc8270eed3a163868a849d07039c03f47f582b601fa0bec59509ea15343fa87fb0f76211c1d986210e0905ee0be801f02f53a061958e7f8cfa0c4a73ec3b31cf2154a73dc267043d39e63de87c10fed1f7e41587de8fb71fec3ed4e7781e601fa6f2c6e702ca15ac6f24e758f821ef2739c7a71013206c4044e258c5238943dc4e719bb220c2737c4f50afe152a736c6e702ce16142a74e6b81e613cc734c07d067d1f4e41f87d29c5716e47154e6781ca032a732c11b06e9398e22585d29cc3193c37b4e358ae2192c71a4e5f830e066460b4e5d88f601fa72dc48f0aee157272bce57078d396639880649caf18d42ae47ab904e1eaa3f4c7e90f5f1fe43d7451b89ea146a72ac4110e0d1cae39587869027204c31448338ca6125472147278e4e20ca729c09f173d394614d86368fdb20fc3f64e4f854205d41e34e4d8cf21c1a725c67b19e9392608d8c94867704040994337867601d419b4e4788261c1a722c249062d390e33d86368927125c249802a8baf16e42eb4e41891638ca408c4a51c3e1f24351880f8e56203c314478f8c520bb440888350f1d38fe3788629106220fc40747298e521fd271ec8350fdd38ee04b8173093200aa71cc491091a00aa277c4ef0fdd38de2f385d49c5b38b442147cf90361f3a71ac485013e1292719c65f19e938c632a85c89c5f031c14d840f062538b641588069c57112c2eb4e299012206c3f04e178e0a385c1764e278c521fcc712c81b1025374e6e987049c470a341a283b69c4315e437a4e1f8a9638762528e1b8fda20fc3e44e198fda20fc418479190361e4270bc7911036211270ac0d1019e007c039812c9c27094c34082569c230e4c03287ad0e63205c3984e0f88521162706c03904e6084c11c46cb81de08322eec04b04ea0be412940ad806a0b2c0564385809609e403f8543070a17743654e0b806e054c03f4df58bbe11d46fa45e18bc218da704c213046d381e026842d0916115a233cd1f08ce349a702c6570ca2183267ac2950c6d3366130826719b1339e7028cf504be339a702c26504d633626fac04b1be9380e025827700fd380607f81169bff107434284209bfb09b41c84dfb81fe054c08b4df99bda02bc148865f1bef123c31b4df584ae00a422d4df3809a11d403f4df181fe0d6408b4def9bda02bc32f82d49bdb00d40564775905e1dd200ac04b002937ae139804b0426095a6f4c2f91bcd005612b801500fd379e025827504b11a7e37086190a9e0ec43f686a10e5620c437846198dc21ecc3dd872b0e5220c43fa854d0a9e1a7c30c86f09bc71b9c24381651bc61cac3d987ed1bcb0ed435385509bc71f242524de18caa1bda6efc6e3080a1c126eec47f00fd185e30b86f110621cac3d9881d075e189435446178c2e186c35483af104220ac3db4ddb8d0e13620b5c16b02de00aa6ecc83f0f6513be393884089d313a403b84ee9baf031c0fb4dd5818e0c4a6e2c64b1b89374e6e383b29ba307c417e81ee9b9f086c18c82b09b9b059c1db4dcb892a155a6e4c233088a17326e3c8410f6b20d43da4dc5813e0ad26e1c343075d370624a855e874718a4420883510210e861d18079074136fe1a283b4907b20fc41e420b813e06aa104c20900e6082a6dec42d08bd36ee2bc85569b73161c242844b0989182e0398079067d1826304807d0c15) (q (ReplayFast.packedGroup 6 0xdb46fa8cec9fa7020c030805f0a16148463781d3017a1d0c3aa882909fa309a7e8c4f100ea176c30886bb08b93f3e04380e101953f3604580ed015d236e2b4856d11b5397601d8e5c9f97107c06384209f9316546e945198a5615fc28c4aef8b12165457747f982a60d8a2f9c7250ff217ca7e3c379029a0e9a177c28d05dd385e2378e169f8b0f4c45c4ae995d20f341e788b295d3257c1ec88bc95ab2ba456a8ade9f870f7445942f986ee0be47a84fc18e1a2a8a796c3c707861af47964fbf852a0f127dec0e901693eee0a581308e931d243a94fb9811205e27dbc0e101693ed62038fb38ce61c127d8c1c517ad3ebe1f186f70c5e0f1a7d6ce35106a1f4c3e44fab8e7a1d3219ec07306793ea6204829b0791129e24384a69f4f1fb43ae4fa58cba3e8e1f286f69f4304040964f9f87320d7a7cec63307913e6e1f189d29f330ffc5104f978cba1bda6f8c6731be13e5604f84a68b83087435a85c09f270d044104f918c4e0eda7c7c5b710413e361e8882a907f0fec146883e9f17186c1da4f898c361bc27c3c29105b13e1614883129f070a4431b4f8182ce0ed27bfc27b06793df60ec85b50a353dee38b8aa09ef307fc4684f77892618da7bac3d702ca3d527a5cf4b0e0d188e311854a9ecb1acc3248f649ee717943d94f7182ca05f278bc6b31e2d1fbe1eb86190fdd3dbe21884a69edb191c77b4f6b829204aa7b4c2330b913d9e12087b31ce739cc1b84f6587b61bc27b1c5b910413d861fb8a3c9c3f19d470f4f5f85420f127aec2b906c93d6e31a82d89eb3046c28d4f57868a0ec27aac61907613d4e0a781309ea309dc12c4f4f80ea01e41034f4d8bca17227a5c63307813d261df86369e8f055c1d34f458876140a7a1c07309e53d060b083b09e7f34646928caf1e7b0eec0bd4f3b993606e45ff42cf859e18da79cc14b02553cde11986590b993cd61a183b49e670a2c1d94f318d0e18da797c3c71e5b0a6c2124f2b852a0f02794c08b1bd93c9e11482d49e4b15ac2a74f239b7618b47104f218ac6058c1054f1f8e52153278ec42908ad3c6e095801f01a110e63e184389e330f2c37b439f82a60e7a78bc3dd0de11efe04f8b6280cb10dc3df80649e2b195437a4f1385360c5a788c7290d513c3e04780c89c7f121471f4f0d820205340954f0b804e1162784c313062a0a6412b4f078a323c163ef87f09e070a6c1e04f019dee153a77fc3ff0f7a1fba77ec34307613bee04780d09df308cc1ae4ef79c321bc277ac65b0de93bce0478e669de3023c0654eef820205da776c5631dd7121c4114ee98aee155a771c6850e0d082e0ff820a9da70a341eb86f11ce20eca75dc0e7019d3ab63ec87f29d47196c37b4e958cb615ec37a4e7d89ea15a4243854a9c7f1b8414683d71c7d39ee244854a9cdf04040954e458c821bc2714c28d076d388e07280ce9c3f0a244094e178852116a70ac1431c2120463728810870b12041c24de38ad6378a6fcc6e71cf937c63718e169bdf1b9470f46178dc2185a6f2c0471dd137361948ee29b87006474a4dbf8b7238a26dcc4871bc905f6373817c9b1700d46fc484b806a37ba41fc6e71b9920d63368db8905f0664769482d832e3aea415c6e71b8520a60208ea2904f16e475648258dc6362a411c6e51cdd20760188e7a9037012470a48178532391240ac3f51c45202e0a98df087671b9c1d945bf8b6e16fa084c02f0211174e2dc85d2844300c411042238062088a10fc031043d10e60198438886f00cc21b40a5805a0292050c02d0141028e01680a2814f00b4053411f8082047a090c04102410476020811c821b00bc08640bb807e02ea05fc03f017d02f601f80bc818300fc060424580860912123c043048d090e0218242821f00bc087422580620892085c02f0215200e3738dbe889b011422645d58b7217523e5c8350f951ffe41a87fe8e6720fc39947fb907e200a3c1c8170f051de640b87788e7b205c39e4797902e1e5a3a2c8170e891f1e40b87c6801f209c00747c1904e202a3c0c8270f011d5641387548e97209c3a5478d8f821e323b1c7c10ec51f8e3fd87e28ecf1fec3b347618ff61d82409c81b10251f1641588288f3b20ac3ce47bf8f7e1f123f5c7bf0fd520363df884a8ff31fe440647998ff21e623c2c7f90f091dee3fc877a8e4720bc39147c3905e1f0a390c82d0e411df6416877c8d532094354473590461aa2399c81d0d5118a640a862880cb1cd403247258e660192007c725001d1c8e391800e9ba70ff433986e302ca0a346e947bd8f7a1f0442487049c6f198c2dc8e368fdf16741ff816707621a9c37183b30c4e18843828841106a1fbc2a943af8dce0eba1dbc6e7076d0ec637383b0876b1b9c1da46f18dc21bc2382c6e30e09153e372854e8aa71b942a9454b8dca152a2a6c6e50a99154637285508b8316dc2e04edf809a3b7a770c04d1dc13a660248e989ccf011c7334e8185223a0272ac6851ca9384e0258e12815b03ac0564e0f809a383a717c6871c5d0cee024833a9c1309cc7044dfb806e37ea6fac2791be9380601b8e0084a7012c12942558096095212bc04b04ad096e025825a88b7013422d445f809a117a22cc04d08b1115e026845688bb013422e4dbd809a36f212cc04b04b108de01c8236816700d405940af806a02ba08bc037022d033602380cc81a3) (ReplayFast.packedGroup 6 0x130c2688c6f0e8a2f5a053c247044a0aa42d3838106fa029c68f84631a3a3974024804718de2f5c07b80830bb10df6030805f0016003423640a7844a091c2d3804d05520e0472e8d1d08c201fc009801702423484030805f00c6029c3a6810b021e002407b80f9068e0d340508c6f1952342439d85210dba0e943bb812d08b60df411081e50b9e33b421a877f17ad029e02f80630e7a1de4053843504410e06030806304f20a146768d0904220d340878613043d091e11282a901360484690806100be018c2308d2708ce11ac68e842909fe13ec6138ecd048e1cec05080a70012002c24f810b088e1d342dd87790441091e04d81211a4211ac68e84fb09fe3b34613803b0b4e018403184610e961e04085810f01ea002400680f7069a17c46378d090bd61484701812f19da0d9c123422585520894693846708d634740738bd7010610a40908d2108c213fc2ec85f1184e03dc2dd8c6f088e148426f8f1c844b01d4154821b0242348423083811a3a118c68f80e717ae17ec6138773044a1cfc16f82e319da177c3c282550b9a00a434a8fab08b5089668e84631a3e01d410d81211a42018c2308221044a08441a68ced1a12177c36e87850c221a542e64773870234740738bd708c6347c15481211a4211842dd84350f0a173c2ef8ced04221dfa39fc4631a3e017c03184610ee61dd43a087931fa60c8426186891fa117ee1c08d1d01ce2f5c04180750552017c39f87770e7617ec050473f80ea0e0468e80e717ae1cfc00684631a3e0aa40908d2100c6118411085bb086a1e142e785df0efe33b23c2c0750c1a183c271853b08b91cfe04184631a3e0aa40908d2100be018c230878501421cec39f87370eee1e643a089030442083c1088ced0bbe095416f8fd30642130c344845d1f5714ec308490388c6347c02f805900ae018c23085bb08661c84107821119da177c12a860d05be1a241904785810617ee2318d1f024234842d3805f00c6118427e8d23094206440528ca90e7638043bb8347044a16ec36b85db0c1d0e061c080830bf3039c5eb438180ea0aa404d81211a42169c030805f09fe13ec2ec8c271d9a03dc0508c6f0e761d2c0878347069a342436e8381074917c604d81211a42017c03184ff09f61764766800d014208843bd873e8bb3026c0908d2100c2017c27f84fb184e3b34236c0a11f56042a090c06100be018c230846d08ca11a46938d1f1a3a10a42f88c6f0242039c07680f317ae2d6467d80830bb2111c7ed85bb0b86130c6708d250552143c0e980bd0e861d543bb811f001a08822ecc12108d234742328d1f0852118426f845788ae1b1422c41218be231bc2348d1d08ca347c214804d08da349c2d3806100c6118472e827904fe0a141418ced19c2342467d821106da17e424f84b5095212cc5ac82a90bf62f5c268845708b2142c2e785d9048e18dc3c280910eb2032c0d781208bf7017c03182e3010617ec12145f984f233b463782851a120db41418cfb0852111c7f285f909a2133c70b8d2517ae07d418a81d305c61b244814fdb88da349c2348d1d08ca347c2148461088e170c67085bb00c611647f285cf0bbe03b40798ced16b233ec10882e31fb517c62328d1f08d234742f885251c2d3f6e15482451fb608823bfc05f00c60b8c04182450bf7029439c877e8be3119468f846d0bb6349a2d3c46100e617c4690846d08ca11a46938d1f1a3a10a47f78feb0962169c0a485048b4f11842f88d2108d234742328d1f085201cc2368d271fde3fac2588d2300d201e42d384f10bf616c47f68e0b0a09169e63784d108aa34945eb81f50b4e074c287893e9fe30d341114fef8be234842348d1d08c2119468f8e0f08da349c03c8fef09ba11143064fef8be234842328d1f08d234742308e0f09a22f5c69284c31c2e142c214846d1a4e01cc034807909e6111c30085ab1fda05347058c6f184e1d142824fed9a121b4c5454feb89e617d42234fe99d9a12d47f3c089015d3f9622c85f509d9088e03080630446184c0874fdb8efa1dca309c77b0e9d17c67ed84c30a7a053c6378155184e03dc0ad8d0900e6017c23086131a4e119c23584d1099e132c68e8d2517ae13ec2148e1703a6173c7ef84f3088e1a242dd85f10e8602f4040808316b202c43e0c6590c6e0b042e445f181ee0184031874b0eaa1f04086811d071e17c27efcc2700c2017c24f84b516b23b34041810b1f56028a309c5431fb605540a7807300f211847ef84f30c26111429f85089fbf19ec26e86951fbe347c2318d1d09f6348c37a8fe51fc61c1c5478a570ade2aaa7f2ca8b14a615bc5534fe38e123f863888a8c9fbf31bc2688d250e0e2f5c0fa81d3125e24cc7eec71112513f6e29e84611fb6347423584631a4e347c2ed845c9fb711847ec81550a7a12c425a8ecd16b2127c2308f1d08ce053c6378c2701ee01cc03c806100be018c22285430216184c3a686890d321e5c39e8cfb01460204041832317ae0b7c0664fd980e613aa7ebc71715553f565308a5d0e2229927e9c083017d1d16030805f03a620a43ab8745017a02040418b591beb12e4057453f8986349423084b909622d6468e84631a3e13445eb80831fa601e40a7815b02aa31bc6848c271bea115429f86109fa72f5c69284611fa61b5c2a24df580c2017c0e980f7017a1d0c3aa811d06ce))) (q (q (ReplayFast.packedGroup 6 0x157a3a3c48f0aad1d1613e823c8e83193c39fc3e30ded1cee73e85691ed91cde2dc8e6280bf017c03b8ed48e6b11c422e4725823631d2390c14d02611a063fd88308cff196416c461381120f12308c27b066917fe06e831f01421ce43c945fb86821cca2fcc7d9098917c610d85cc8bd70a2c1d745db888a3aca2ecc21304a5169e32f8dc88a93123c24c844683b31d9c0ec453f82e2396a26fc6591ed1133e0968419025d12ee27484f301ce1362103c0f1040d128604380e11bda02bc7e780c908db122c3438062821b0a641278681061d03de07b810c88cf0a7c1e3443582120e443d7874e886719642e443a58bb6147c22d438188fe13cc19ec6950d2218da123c04500823262122c7250f320c82111c0790a89048607984f2821f01cc2a2410b80f20cf207ac11d001a090a05ec1570419028e23a845c8107123c77440818d0a106c38340638cbe3e0a02fc1590a89016603e807509e10076316863505a9005e32e86fa802b12b425d8636801f003c67d80f3001e33ec0908d210b4e118400a8d1d08d6118c6938d1f05061a646f98035002e13c426784d1099614fc260862f1c0a197c2ef83170671005e00a8d1d08d6349c0078cfb0d32118427940158076003c67d81211a42169c2308015002e0a0c34c807f0092011c6378bd709fe309c07b8fdf09e5005e233801d093e003c67d84610076169c026807f04f6338413a8ced04220a04684801716b2349c00a81211a42018402f806309fe309c02c834d0446043c2f587470e9a1df439e824501460b7c040808317ae029e26880cc803b003c67d84610076169c026807f04f6338413a8ced04220a046848429002a0484690844709fe16ec61380591fe1005609084fb1a41003e0908d21014e347c2318d1d09f6348c00a80a71a3e003c5ac84631a3a12d40768017024234842d3846109fe309c00e84470b76170c6708059017a397413c828519da34241088ff0817b3494024804718de07d45eb851703a6215202ccc271a463fa40c68ca8803b029c68f84631a3a003c5ac84b501da008c0574015814e347c0078b5908c6347407680170b4e00540248e5d014e347c0078b5908c6347425a80ed002e0484690846109fe309c27986910c06007422340159a4a029c68f800f16b2118c68e84b501da005c01a81211a42169c23084ff184e13cc36486c50d2216a400e84470c0601fc00a8047017900760538d1f001e2d642318d1d096a03b400b85a7003a008c2158e5d0162016413f82a50702338205fc8090e6902f66768c6f1a4a0c645eb831503ea0b8c0e98908814f003c5ac8017006a0c642d380ed1be609e467680a70972348c05e84cf09a234945eb831505c616a44d040bd8242348428f800f16b2005c2d3803501da37cc0908d2108c211742ff8544814f003c5ac80ed08c213ac0078b59002e169c01a80ed1be609e467683190242348426184cf0996134418a8bd705c6029c61384fd1a46155c7f38bd71a4a32a40f981cd0a92241a053c017050a342413f8ce101da018402f834d00b20e0408782a50e8e02c43a08081017d01660768fcd015e02d431b808905a232a40c58d10802f1184693846708d6347407684b50852111c27584cf09961f0405a400f802e003c67080390b4e118402c801b014e09fc03f85f908c203d401381211a4202f468f84631a3a13ec2e18fdf088d02f60908d2108c2147c01385db08b5029e02c80f5003e00940138017184e003c670809b02423484030805f08c2349c233846b1a3a13ec766810b0e8e1d042198bd70106029c7ef85d91c2e3c7422382a5055619fc26184cb0b8a344405f80bd1a4a18dc16f81cd05460ef46544059802e003c670809b0242348423080591a4e119c2358d1d09f63b341238273074a2f5c219c4d10a3e3c721d2cced1a4e11ac68e8467002e309c2d3806100be118404180a705c6385c78e84c3017e1b1c3a1812f0e9631bc1bec0f70215091e2338d2708d634740268c270072048469085a708c201fc0738bd7014e385c112c6b90a89029e0908d2100c2142c2908d2518de03dc0e9810b0e9220a202cc00f19c209fc0908d210b4e118402c8d1f08c634742e186d70c1e1b142a24059801e338413f8039024234842d384611be61b5c2ed851f0c22138c22e4017801e338400b81211a4213fc27e8d1d1a4611ac23184a11a4e347c2d3803904fe37cc0908d2108c2176c28f88c309be117200bc1211a4201641ad84fd1a22069c691400f8242348402f84610552091c0078c27014e34742318d1f002e13f469184a1014a020c5eb84d10bb6147c22e4059824234842d38e0109fa32a40c88d22802f029c68e8247055208940078c27002e09e4676821100c61cec39b8777103a08841a3843300b1041e268845c80b3169c02c8057022e380407a8721010a32a2053c00f184e048427f8d20802f00dc0908d210b4e37cc68f846309fe3472007c09b0242348408280a71d9a003c27d8d1c801f029c0c48ca90342344404d81051d9a091c112846108c6347c0078bd709a213ac7e884b709561a4404780cd0c6e0ef4148857b07d9003e1128247014e026c0828ecd002e33b410882a900be016402b806301060b8c39f881d0442041c2198435001e1cec0524017824234842d38461009609e403f8017171e118c68f8d250bbe116c22c850b0a42) (ReplayFast.packedGroup 6 0x432e0c08cc0a19305944a34c778dce1fc43fb88211cea18941db4bdf9a722f7c0e98c76a0fb0a4c83e50c78046009c0bb4df78ca237da862c1c11a110ace04f864b0565430e03c8073066932d661b8cb503122dd2860cc471716065468b50bf9a06328c0e48c68a17b31c40e98bd8a1772f5463681d31a3104ae080812aa17306840d18d16a16f2f6c63981d31a6942d68588c8f216707045db50b1837a06e45fb5071a0e2343c63581d317a541c68388c8703822ed2857cca51a1e072463550ada15a06846028c2d03a62e8a856cb631622074c59a50ab852a0f841e350a987c23caa853c4890aa542960e08bb2a14701d403983a6a143330468681831705427e2438550a13b404c057509b832e066c5924ffd9ffa022416d509781d602d2824c281074d3b5e82483c6987330e484b81991dad10262048f029e5f3cbc1e15099881e3c0a76bd097031a328a766ced71d9a06640ce8b28a12f30440c38c209873340461c8181197141067138550a03303b48204e6980ee39a2733c049008e07d23f1c30f1cce0c5a354c0e5067d0dbe2dc844b20321aa41b787e30a391f062e687c10469425640485d6a127102c1e45091865638ba847c29b081e0f22314c4870c52204c73a87f31b714236394854ea117022405950898f221e9a793c2931e4d421e0b88772a10b03f409650838532093410c5081891e156a83fc4990aad1fe63fc835ca0fb08a410c507b852a0b5283cd01b08cd3fbe146866f0dce3fba83bc6430b6e087414483d9101e1e1c6e24e73848239cc2f487b2a0e70a4432986369c97194c24a8e4aa037008401281789e03121c2b48f008c271b8c339828d07fa204c3dc87f3076e1a9c2a845eb8166022c30943cd86860f342f550198b72406a408c487102137be2319018886b04fc21a420b8ae2082a64cc4871bdd28b664c8a2c9eeb15b47ba4eff8b3a3bfa818c34520e53a1e0248e8680bb04ec02e4ee98ca63ba27e2c151040d3f063898fc09f870f347e248db8aca236a1edc3db1f8514b60a7852ca02309fc818437d89220df27e7c1130a0d1cde0708fce88f711ec808408583060212240c66d0e6d0e9624083a4905304d441448158dce2052405c03710154036043900c8bb309cc2ec4fff81ca3ffa7f8c0e11fe13c762378f1c9dc311c47704e0f88de383a704c0391c1141d634380c7062d41ce14583f9075d41c60dc81bd17e541be20683c09877065461d4f8786563e1a836c1650a9d41ae1f386f6929716642a747f59cf20ed2298c4ef0e090dfe14087f485f30dfc13b894b05f114b6291812e80c314b40308530a0d303b405a503188f640c2833c1e51de141962e38236a0c701f403b83350cfa0cfa773c0e5019a3ffc773429d853a0c24773506181d6410282fc0e51e1d4176319863509b1416e078820c85bb03b416e5059860a18da82bc62b0c660b52141c69905061e5e079833e8edf1e5c3b7505581e23b52829c0e7019937761418ddca0a3025c04a8636a09f00a411b504d8cf6122c32886369d13191c243856909453a1e0a58e8886eb0d141ba8e87075d0c560a88204821f01dc087430d862a18cc186504b8caa1bea824c62f0df5411e0718ef0a08b0f3c1d8504381d241060448dec86fb02a414b809886f304d41be412b829a0de4095503f9cb21f9c29a503d80f201d4106503b8422090a81cc015015d40de239807e9beb03b46fa5035835e128216ec4b91fcd0b4e169862f05b940ce01282530d8e0952818c5c30c1d40be0ad83a6a05b03a4057494b8d720e9a4a4c94d12961c244a4502b850a01fa3d7c7af0eb140a634d90278c5a1362812c6012047193434d5021810e03840574fcf9f9e103c7f8501f8d061c1a80ec47d0a89004e009801b00fd0046008801900fd10ae2158446a037207c40285d6a03301142138064a02f0a14307501586ae37ea809c08b011a18da3f4c7e9072940462e18446920709cc48145dd87061772807c1e91e1d3e860a78fa0915722a44558599115d40360708dec806b00d4074807ea017133426986369c070f9c00b45378d06380c383430189aa135c31b42b785ee0c0431b405d8a22047a02dc05b00ba1b4c1c987e90a6d0abe157861b056d402623a85df1dbd3a660808e98a00f117422f8077200b008c06650038a76141a800c65109813ffe04882f7019937760798ddc905b20b458f8185164d3ff616a82db01d602ba7fdca1d1ff30fe44fe4ff787fe24327fac5ed1521021606d808501411fe61d087f9074d1cb6108872c9fe7006403380ae9fe3021c0664fef90261ee41da43a980ea01cc1d44fed80f601f41d441a9876206a47f5c7610f753fa62f38a9a9fcb035472c4fdf829203f408b4fdb88fe183a7e9c01f015d3f4609b811e9ef33de44964fcd82ca3eae2bf8f6d89ea15327b4c477088d3ba619882850d353a7e32e86f49cc7167c49c4e5d8b4a2b02702c6fd1d423a7a701c1e909b137ce195869a9b931fdc73a83b09ad312242a74d1f88fe1a6407984f0993316542c18a2e945b28b42c48a308e631cc42974b8f8c5618bc18949098cb2171a483c27704ad240e109823490ab03ac6f6451989ea146240ec29f07811fee0a881168f83173413f85c68f0b0554700477f971a35141548d688efb1a5c34986368ef3012402381f68ee71d2c1e3476782e21d3e1e4874b8c6a)) (q (ReplayFast.packedGroup 6 0x41a45c245fb8dca235c3b18aab0daa289c2db86ad231245cc4ec83411f4a25dc1ec821d10020d442f4879b153e17ec27a86c514e946363728eed09ea3c428b4c6ad0b7645a4400918b9f4a25da400c3d9100146263b18aab0daa289c1f186f70c9e20845475155813e25da798c93309860d9c4d5842501a202e42008bf08f8b0a6c79847b789ea164c73d479d80f608323b1c717151d1b5610886d5151d1d76541808314ad1b561088fd70422235c1a286e9151e208474a917b0c9e295c7108a8302ca1d7404d809f12ee44148b989d90d5e1b543f887f70f3a39d41a88eb91006086c4d5828706560b5a36ac2111d2a295c46b8a8f0dd245ec410864f1c422a0c3ae809f12ee44144ec9173090e05942b883451dda44ec2a78e6d14ea29942d589330cf61b543db8eb910060ec44d5828707e60cac6ea46d58d5e1f147a686d5152e17a43628a9e8ebb121c0b285710eba1f243e887ed0ec6153c2d781aa8ebb121c0b285710eba153c3fb8e751006186c8c1475d82ca15c42d781ab23061d7430d8dd9100544ee0b28d698ace16046b444a78ad6129a33bc67d05220cac33b4dcf8cfa0a44195915505b119de89d83108beb193433b85f51b9d461e2438812a27f0cc489f50b9832a42e22e0c6450b81461603a84f2a307121c2b184a4900319142e0821d10014606328869aa2ff43fc07281f49e9b1e743e283511e9a1b52767cecf1a6a30b40d18b62a2fb0a2c4ab45d59d723a342ea513d868a44f475c517b879e0f4c4ec8aab220a25da712c28d1c4a3ae28bcc71b14f945de78a88cca2eb274454e910512dd45ce1c789d8a1d711f427548218e362a92312c7f10fee208473a862507693fae32a90ea841705848b78feb041545c63958dc49bb7031c6ed516f868a0fdc7a0516d9cea0ed28b5c9d3131a0c6c4ad4eb9868a3ae28b4ca970bde2a928b3c32b083d459652d858314b9458e31a8372a2c310a42234f918f6a38f47c8515f8bca37ce329867d1be53dde33e869a90eb19ec7bb44418a0614142208874a08b05948224f919f22154a8aec4470a1145060af8dc0a0d718c42605031a062069c0cf8b58a063348c0cd8b909fc321043da91409f2b15e437c42118e1208447f04879883e07ca23cc4790a1113be8ae859909dd21d608a807e84231c3c3888a89042239821b9c68706e521263438f848f4b0a4433e832b061d08461088fe28ef739d442487bb0e5213d42ca87050c3e154a391ca8102ca235237fc67d062113e6707850689ef17b42404373818e0c421a9c5790ab10a3e3e78f9484230f2c388870f04221a7435686af044215842bc8a77139e3a541f38a4b119625ac8188e7922bd088678a86f50c9e2a4a108c70f0e220f2c1fc83450dce3c8c53b8a8910ea21e474a864f14961bd42438561119605941d8817d0f6e1eec3ce87a50e5215442a786a309f213dc37f859d22be25ac83589cf071e0d4c1a8837306e204d408f821104be1d643a9877b0e46088414786430c51457e0b2828b0dce121c32586290dfe153a63bcc770aa1427e0b2856b213d362e8098d8aa2bb19c42cc8704a2b719c42cf8704997b2df46838183197945661488310a2af18b4318869aa2ab4084188515385720b2431b40bf8b7202fc3d9467f852a19fa8a8c149025d453e14a8334a29b3f8c547514b851a39c28a4c6871f05451e0b28942a28b0d141db51198ca61a6a738c3af1ce21bc233bc6772231450e31786f6a2830f4c818513f84fa415c774513d84821edc3d28370a12b00940bb483780ea030c7844623906e20c441087ed0c450dbe336836e8fc342543f0513ba0420b5a89cc7bd076d3e263da87271f120eba89bc5ed226b205474687b2a2670c3413c8f08a233193488c513188fe13aa897c11b0b2e058c28d8f050a9944b613c82588bab09042ea512b81022682894c3e3078218bc39f5127a0a205fa892c6bf0c1140b6044902ca2471c3c5475121a0a205da88fc8210fe2152a88ec0b7062d446e0e08bf4a23317d434d511787ae232a88ac0c703e9444e31982d8a22319342e3510f8ca60b5a886c65305b1203e2dc880ea21719ac2eb493f8b2a24fa12ac409103a095270cce191ec9442614683b4a20f18ec4094fef8b723fba19cc2750671441632e906a8abb2e0c059908b011a1572842c64f0de900e601c803706c531f60a4908497d333ec63e81b917d11e3e2dc866f04821e3a881c0c7061944062d18ad29cc705c48474e5d8482175a564cac90b46398a564ce5d127d13be2778e7a927324e488085a50b3a2b22880caf70b362b4287fc1f503e2023c0664939929a250c2cc89389ca319f472850738cfa41ca87ecff103dd43ee13a83349bf305946fc50e3a1c60f2287cc4130ecd43de1de8636956b191c55a4f4d84363d3287ac3e321d143ce0d08b40a1e3428c05e50ef87ca3caa7c1c65d1f0543b632a85cca1d700ec01c85cca1d3104478150e784260b5a6e7cdcf0b910d9633e8424858f0b1c1b250e5a02602ca871c29507e11f8e0b3816111e509360109083049a085431884950fc5437e86f8d22a1c306245b050df8776345a71fc6470cea38fa86ec63505ad436e12187830ead436603e8254a1af121c25250d5842609522eac6630bda17527e9c0731fa5434e04f8b8a901f19b440750d18c4e0eca867c687092a18da866c08902fd) (ReplayFast.packedGroup 6 0x2204447886d23561a0471b40a1808631ec14e8deb18f200fc5df82fb18fe2164154900d167d00160218c7b053a37ac63c803f177e0bec63f82df007a18b4002800100a2015434490730ca2193c7db8b3f05520c8442e87950f261ddc39c821f01420d1c1ee83f1191d0a760218c7b007e2efc17d8c7f007a18b412385df193e0a7483986510c9a38247db8c79167e0aa442d85bd192e0c0e2379160853b091c0218c7b0bbe327c01f8bbf05f631fc3468884807b00fc5df80e7007e2efc0218c7b048e00f426880cd0046008404880930bc2436422c403d807e2efc0218c7b048e0c0c17d830706120a741808c7f192a18dc0659009193e1a3434d8247085a120c01e884d1132484c2288dbd0d8e093c35f8865005622941fc8869114705a48474451807e010c02284510d82228c452866d2215484e2f18edea42311c4276c4d109d94016073847109a2401422c4fe5805a00fc7f2520f935648361ff8992a38b0d148e250dba1b60472807c0e5201d1cc62328730a4170b8c45b52098a2214ba903c06904190a161428e0aa3ab130c2c689389c0b0f543784abf8ace481255ccabf1c0923760aa901c91b7159c46a47ad91b623743d648f582a2416a46ec5670ad62ae23d6c8db11ea158c46e47839f824752121c13906da090c1c987830f5923c625c906891b323c42b788d8956715c42b98ab2a40b2b4c473857315b5480e4be809f155d48060a880e9041947fe0ef8208a3fb0aa410f500f85fa403a084c0ed017903e607c8108a3f70b348064109827a0422121c26306da090a8fcca79043a25a2864ca950e222a1218ac0e3062922be1dd83ea8fc71f8c86488ae9eab059c2c285651ea947de1a2828b1ce147d613c825691f323e41ee83cf148523e647c83d111810e9e03d807d074d47868f08aa4a3cb2a948f28a8e8f2f0a043cb51f386a22aa28cfca27233e2aaa8f8c0ef017947be51383f5140d47b60ff8932a3d711dc28351e9926607fc54751e789ba15f202dc6d300b546e624491b89c2309b406f832488d3052c102405b828e11a402d8e10a3cb1c6455551e380ee01d430651e193560c6c4bb51df8afe2a0a57cc57f15f1434638d90d0a3bb09ec11b4f77865e3dda8a6c62f0c661a6a7ebcfd7229a2a2a7ebcfd7154e1c345544fd79fc63f5a8edc48709122912741c47d1d0547663868a80a3af267c18d8968a3ab2a243858a8ca1c7438c1e145d18ba233ca240c8350fae12028e9c6050c0e01fa813c62b204d471e24a91c6a37f1a0c24584d89a7346fc6ed45d19a72174469751d1a0fe05ac2ac4ad795ae16242ca8af295af2b8c2c18ad6a39f2a943868a88959f407c567511d815e02d432990129ed703f47b55037809a40da868c71315514226732908905e141161a190449e670f4c799423f847e447234fd0d10d3d3c962438f2485db19bc1764f8b9f163c5a8e6c64907be1bc28e5c195170d47260d98bfca38f1a0c26c51c58b2a13d43bd8f91076e21048e1c6210e09429e27a90a6a383193c71051bf88e2116a8dec5a30e0946ee1e68dc722b5125e24b80c509b13cd61e781651e6946e62cd854ea20f16dc88351b787aa192414587bb107215b40b286f10d420ed28dac5690de13ad61f9901e85db0fd475c82411d6a0bb28d9c27f046d46c614f83c8a35f12348c84c8997ea34440dc8c88987b0d8c1af827d1e8d2dfe5bf8c3d032a34228d6c7ed107a153c30f87049c5719b4715494b8912252a8d5c5750c8e3c5a01cc3e1007138a635383fd0f7a38a2885d10b0fae13227a4c1f1011e07d274ecea11d390d461a88a06807300e47a451a987c637828d3c6bf153946962c38a5a8bd317bc2f48a988e5f099c18f87950eee1cbc002821e8e5b010c39651a38d82299a7c0c1671f021a9c2a651a18aea3b4a3a5c3bf0e953d267a490aa9c3f16dc70f4f878ca63e1a8cfc3d711ad3d267a490a8a33b1a6c07984eaa1f7039417d90faa08f07748234acd8b1e2b328cdc3fd080627c270fc6451c3d466604f8b3e9897161465747e1989635023afc7cf0ebd14763f0851c9c7f15d471f51978b2e39f28cac7191515464e33e8df69e930efc7a48ffd045238ea8c8c6511ca114c62ca85311049463e0478eeea31311cc22d5173811e05da19fc0ef067d45a60b18caea05711fc815504b8ad6192c04f8c989f7b12546dd4f4d8ada1eda798c47709752006010802502fd0bce13a821705e6094a3aac7d909911cb612f872c81eb1d543c080f48f9b0b1448147a18596418200bc3e5002d1bee0a88e008bf702cc05a908b212e3ef400f8073022e30e22aecb550346308a1a8c8d70ec62aac36a8a270d9a0d9c1a88a830af217ec1d0917313b20d0437d83e512ee1e843278a8f0aba295c72d848f077a05c40ba8e51209a3cc4532455d893e027c2b8855c8f43235c2bc91691e2a2a5a37dc6fb2096193c8b48a968bf715e41f186f886a31d8c55586d5144e17ec54b865506a21cfc4ec479f8166422c15083c686a31d8c5558e9506a22a3a3cdc01f0d5b01cc08b43518ec62aac36a8a272316295c357838f0682235c36a8a2707b2027c356821b06a21e7c3d087cf0f121d8471a8dc5055e3c845328289063224cc71789aa8d5b295c32588d7013e0f6415283670d9a0d1c1d086af071e0d043b18aab0bf62a5c32a85cd0862129c3e68f4d0b56)))) (q (q (ReplayFast.packedGroup 6 0x27c3828673134a373c51083c5235a1f248c143c582be058c1e2840f1259373e0b28f328c2b211c3dd8dce8beb160c42387111bba2a6c2fa87110d8a29c22face050b06211c38887131542193c2b08ddd0f161eec27a87050c42185430f88230fe22a6c37b88d3079617d47148a228beb193c37b83cb0dc61d043638fa513aa280c4b983410bea0c248644e2982ca373a702ce051c4f1bf47eb4e058d721c346fec583108e377454e4df99f3628826f7ca1f02ca233a6eec66b0e09373e8e183b29b9309cc86a4dbf88fe13ca3faceed02ca1fd26c8c6e5230d1236246842e89bf180426f4549845a152264bc08902ed30fe2098e4c986f19ac225859f1b7d22162018884985f1a9c1da4bfb8d06391a5f6c789055d2bd63d6887715e9001e0038e8297cb001c8e94ba7800e40da589c00723a11106003844090eb001c43a416b800e05aa562c0071d0d0dfe003837e9567001c6ee4493800e124a48ac0071c7522960038e38870b001c1c2402b800e00aa03fc00700fd14c63398530913315a44644893958e1c34562488584822212447c2ab054e2c4a446d1b30dbd0d9633c8364893b025c24e48898d623912442ce2b1c5a456a396c00708fa39da08ec139023901be324806e879b0a2c1e645e186861782121c263048500c6018872c91070f5c8bd46778ca619da440c6531b9d21fe203920c90fb192470248778ace2aca439c6fd23a921be3398e2890db165c7ac486b87ea44f2410c7111041032e07380ca81f3060407c486984be40ea000c0410001219e0a981550dbd219627a912e8c471b94311420b87a6082a42fc6af1f2521760198dee8f9b0d6c3e6485b90b624cc2c78a6490b716442c6892287b70f6c1ef83dd12b521661eb916e88130f8c204485783662ef2427c53b0a0921360df81bb177d212e7768ead10691f5e35c8dea8f530d841f844c58ce2163424484c48bfb17f46c847938986475449c8581128d1dde003902a87b70f6c45c40cb89a2032a333c44b0a3117b6333844b0bda174e2e987718fae131239cc0c70d0e103c789402f805e00b4590472f811e370a395c2e505c63562392cbed17ca0b845fd45158a2a175a34ac023004e05fa340c3e106b9029e07380a68caf253448a83f9123104ae0f3812a8b93193430085c88c8b001c0248ea885b718ac31982da8c871ecc7468eb88c532e9c61782eb186d17fe14483d305661cac75c45e18d660f448a545df8e323dea21cc1bf03a231a218fc19503022d0a176c6f50cba0fa2038c28d05d9001e18f86b7000e224a01dc6e50c5100de32786790d35001e745888d000e3a5443540079fd610e443e85df10ae1914003885f051216dc441864f0ce61b8c01b803b10ee1c4444486f50ac201c4801887310de121c71388228bbf3fac21c887d1d2a21ac32185b71106001c42f86730dc639847d283cb10ce213c146862900e221ca2e2c3fd051a37e21e6c3d3043a45c41e6434f869e0d345be45bb8aaa05fa276c4ab233912fe358833888a30ff47c6443586820c22037c3f907aa47da003c06f00760c7c01b900308a201c40038e9510ee1c4c21a44519d8201ba21cc71310ed10d64418eb710ae21bc4358873109e10b627a904a8673165439d431f911201bc388887680e300dc01d8070861316dc7484251855634fa037c06f112501c62bc850880df1adc0378037007601c4128429d98522d7c0c48caa84ab07fc0b18c4a84a31b042a28506849739b43138f80848f191c780421f839a071463a40a597ba07245d840a199ba0d3c683405799523ec463740558b161c92029cdc90a99014661590e11959013e32f82d680873b6469b403f964e30940c18c14807b050c61f400790de16544394005818e1a1c20a8313061a18d41288d388007012c02386350c620c5a000c043007e091c63d8bbf007a000410f8b3f000a001c32886571c12000c63c8c9f009e31fc154885b0b7a12cc64b404f81ca0ce2003c04318f6001401e80070c9a382463c821f167e091c23886970d2a458463f8c9f192e0aa42de885a800f00fc5df824701ce4842002c24708e200f4329865f007e2efc12380e709d9000e13c84750bbe1832000c03f177e000459f80e100a1000600082a5009e00141b3803f177e010c63d82fb18fe00f4003800300a6015c02a82a918f2240c704834706aa0d6c2dd85c5190e303464b8dfd086a1ea404f843880a30004152803f177e021c6f64001809e00f401f8bbf00022cfc070808705a202840584001807e2efc0218c7b05f631fc16f800100a2015418f87930e7202941238471093e00fc5df820181ce1344275404f808631ec002824b04a200fc5df830705f631fc16f800100aa323c12a8201009e31d410f8b3f0bfe06840c78c0d18ce03fc04781dd02ed087e01f8bbf2042028601e862f0c560052027c04318f600fc5df82fb18fe080402780a0840300f401f8bbf008631ec15282a7055631e459f8e090cae3eda050c03f177e010c63d82fb18fe0b7c000805100a6015418f87990ee217fc1009035167d013e01e803f177e066c0cf8b3f193a12fc8104005807e2efc0218c7b05f600f4317829d1bd6028400282d301c2021c4254005814200f41688b3f0cba196432f82a5000a010c63d829d1bd631e401f8bbf05f631fc16f804f00020144029805700aa221439785ff10fe) (q (ReplayFast.packedGroup 6 0x3fd454a4d1d99f6340c0ea8c68920b241418d88fc80af3e6c02b4bbf8bde3fa25d7c1c1175d015e02b8bbf1786074462c4c5b98b606dc63f4c87836206ec0de8cce98bb321c0db8c5c99bb099c1368cdc8697023c06542759a3a3382025c04b04ea01fa050c0a106960d3466f403d9e8600f2072c04701c93e6e5df8f9b037e06ec5d74dff9bfe416420e5041a0822f4406a8b52a23f089c1b0510b837206f45f751018e2a1adc82750e1846e0d8286dc04701c201fa86cc91707f224ca86ac27b05020d82864cbd118d2074c681504181b6035c58b4715a0821c548ca508d949615a453b50898176258a836c9730636269a827c6890f071e0c8f25041951a1c6c5534141827a0502237c04d08de01fa097c01f025d40ee6f58362a06b012c81a5039855225b281bc0d901ba2c4264fc1c10372327a81ac02b04260d8a606c1c103723032815c1b9167d05060a0813518e1302609b8145181140264b5831b13413c1e0738f069fd704040974ba585c20b945d24fc1860e10726aac1e70675354e07a89aa928716242bf88f2927f250c49f437990521d241bc452188e614846a6c14f0a8901960198064959b161456642718b021634541426f870e14b2132cb5f031e32aa130c27104ca09bc1308d5484cb09c46a682651ac109c6131827104da354a7d9c2fb04ea094a3d7c7af07213d7e7af802a90db14ac436482d807e066c4164fb197aa329c0e28c6c9d7b062c0c78b20807f3af401f4f9b98c232a40dc8bca977f2efc0e581b5038e2ec25dfc057036606c45dc400985c6002210fc0a5043e06c40db8bbe9f2722f44538167119102967c9821f01493e4e5e18c5903a632ba7c6c90d139e07fc45c4f81918e3bb446448e78b06239a7bdc8c30ac623227acc43b005502e612085a1089602e2783c47709e5399627a8f070f6d1e9e4528e328eef055c07887768eab0a4432cc6590c6d02e605c86751cca42243d386270ea914d609d85110a69001e02380069e97085411a4f43828205140a38c229e67023c04a83128b87170c827847a98fb31f43648f6a9e3f0bec773421f8366087a5e2cbc5194606e462d4f13804a007c15149e58d0e2792780c165076a39e44124b49982e32a40ca8b489db3348c626818119993b5e6fd86db0a092b7e507811b15bd3b0608c8ecb036206e45e64eb782ca014a48fc7e3123d3ab60c3818118ad25f637e898512f93aa62a186de92fb25f44c148e991d216544774e91935e16544d84985930a160c2c4897a930b26142bf8980822f009408b4af78312060c6134a3187f20c22072c0e500fd22fe7a4817e915b22fc4569147123122fe57b88bf02c628c257bc16102ce23ba3bfc93d0efe2534573859715ed39b614587f493db1f3c25249e9809609e403f49e5818e3c22184c165079e423418449e3851645124eec1a1033630b24bec59512f9250e4a185830b1227724a1c9e50b2a277a49fc9ed13d215fc4f1477f8efe44044a1477f8b3a24fa128c77f04a20a9c1568b7a84a309445b54e39863617fa624c8ab0b3a16944704be197c22d6468881a1184d2f8673681971c712e3e20188b692832e3462481951a31195e32b83ff1281183635c860c92c30ab447dc5bd12d922c647d896102c622c258cc2a91711223e4478be105522c6256ec0c7171d251e1e98e9092833aa4508493d927a16442c5858515b924f649e89470afe250249ec5890b0624f2754c3f7147126564ca8a3914220fd44db49959d52265420189f29d530ff41fc89909d43379c10c4d278b5e16ac6904ac78b1e162c5634ac9926a24ec4a68587128124d656485910b1a162449a4ab99d422ae268ecd270b7a347249bc165001521ce43985830b2224da008c011002605fa74ecc6703722f3a55ccab91d3a2bda748c28b0c9600ea745c8431bb917ce2de846b0be53a1e1828edd0c6d30be3da8e3d02ca18742a68627185d207e27a881e9d070f8c76b4e778aaa05e2736d1cb1889397614683fd076517e62fc87f29cb305a41e14e458cde397271dc0ff02f1219629588649c73309c0cd8b289c6f06845aa4e298dca4102713c07b1e852b6e2c4858315b511e623c85049c0b14ec5454dfd850209f41694df981de0b143084def81da0b04548d01320711f6e01680dd1cb11e2e09d8465241118762b3906c8c2b1c6c4d045f78c3e187488f40f5a336263c1fc89928177294418d8998801708842c18f1e8013098407a87430176002400590da8beb104c7a5454b87fa3eca262c4870ad6152a1e2c27b06b90ad611087db08961312110c70d078a3f0442385830e0a1884389870d078a0ad43c587bb0dea1be432e865b044225c452885f51b9e23422fac3cb1bf208746e288d0840311c410043c5878a1ae42fa43c5878a37f22fac3c51c4d0ede1a28165076d0f1615a90848613059430a42b58bea1ae415a8e05078a0f2c2fa8583108e37743c586e30af6293c46785f71f4a1d044b789d10d761af43828a6d13fe188433084f51dda0d0415987f106120c648128a908bef211c6ee8a1f1bde185215ace050e261eec46882b512e23e948828a21208a274a15ace050b06211c38988d10af629446ee8a99078a0f2c2fa878b0f76192c04f8dcf0e0a37e431082b50436087454985f71c610f167028583108e398438985610f761bdc31786390cba196c528897111a2) (ReplayFast.packedGroup 6 0x30ce1a084031ecd2c568998c2d16c606246574af995f20b841728b1495f32be458d4ba5974a30cc1718baaa26744cc60e8183166144ce0ca8181169d420e08191b122f60f22410c021210603322b7c8211541158e2b185650ade2922864d0c9126144be60f82d7052e2efa885c67d22661a6a0ddd12f221606ec0d88ccca21731940da8c92a1fb19ec26c4b7b81be036c5bd50dda1ba340406e8b60a1bb037c06d8b78a1931c5c49750bb93ee0e3c4e450b7871e21aa85ac5df15454256318919c9ff721ec78b4ff78e1a24ca7dccc010366335a02bc05710a50cbe196832f00fd3e161f68f1786620ccc03f4eaf87f22802581cb0319f53ab63868a629d3b07d41dd81ee9aa719f40618f8498130e6c03f45f18caa17c25f4cdc70a952ef60109094975f186c78b49118e36234a01dc28d0075242e7fd8a8e85ff24447fb890a85eb0bd417f8636927742dc5de8c9d0372300249cc1cd17ad23de38d892e91c703d48f78d52843f039c41640a5843e029474e81bd175d22a645488e50b22238a477c1011f7121ce43988f70b3a23ba439c5850b2223ca3c9c793127221cc49d4bd1a16a42ea590cf51164100f609e803c843f057c10f4ac78b222b1a29ac4650a6916ee04b85ba81ef04d407b4bb3827a30222e1c27f0b85174e33685d284971614125443997d210e45d981bb17a12ef60de81c117792f360db81c1179938167578a06959b24e44398acc90ff483c43f83fb144d30ae3608c2a99ef07d473381010055337674a902099934034161900a988f2a3c52e859914ed30ae29d90d12246381260dc0e304192dce34491e10e2640225b8c0f109e12db629181f496a32cd40d18c0496072d641548ce084e309c45a848e196062db4472858311c12db62c0858d11e52d468b28a64960723dc471859911dd2be61718b7095df2dd41758b6c95ab23242b288d495772b6c57e49898c6a0864249497d92fa26144c441a59a3234d40d28c2c955f337466d826919ed20be86e882e92872b545778af9160523a655d8ab10b2a2aba3b7c76f0405239e2508328846308c4219432996a20ca40c3819d169d0ca6657819116c509be0f9826f03dd0c9e194832700fd067e0cf88f7128623b20cfc8e91286239a0c9cb73032632bc0cf8cd6832706140c98d3496e7346466581871b392c7e6238b1f16e630ac0c28c1a96e72dcc0c98c0e963f311c58f819722a1311e6648c2516e6311a664cb1f1a2e06046644c85828604dc6424c5398a63ab4657818d18593ab675681991839314e66b8c57030234d25a8cb9f19ae060c69a4b2b854e0aac5a84b218bb20d72417cb2b033a314a028c051105e2c845a081a3181d2c860c8818d164142fe46b8713119518ee31d863f12d9300e85f8c03036e06f463250bf995a31cc0e48d34a1672d0459a81c916c542c60738f0ea15b03fc0bf50a58d8643ca835c08121f91306260863504322292820c3d500e133f65a98cdb19fa33e44b08d048ad3267c2b489a89f6f157c2be40b19f6e370c0584f9d87da0fac1668360993f3f9c0f74bdf8d6e327c7ce4bc197822f7a81bce871bc93e7635b8689021e20b2176c2ed07d5359e7ce870698ff31fc8644c0d9ace4102587cb0f215a42ea587d0370336065c6068b0ea06f42c4859894098ff442c8528c7e9d9745840c1818116492cbe59790be9d830f4c1eb89748e8b0d643a245e192ae25d44af85e112b5158e2b18a548173100405c4e239096285258fc1a516e60634653482f905e01440c3819d163d359e06f90369977197c16c4c9f9d2a1c52634c62b20d5002606c8008986b0bf47114c21968e451468b47ad90ee1eb25e2c06d00d2151257ac2cb212d20b623e84f2838b2f140e281b303622eca0e2cbd1038a31a2028c82d00a1215e65d8ec110ae3b2a395c68909d11c96395872515ea35ba60ac3c907d9300e66b81b119392dce0cc819f030e30520d3cb73034e067c8b841a796a6069c6804b739ace33e40ce8b729647300c8ca8b23033630d2601ccf916a606846104bc1993e300c5e04ebd82723af28cac195032e2dca8a3c1e71f4102662488098968f451c5a38b8b030633228c3c193034e2d028a3c185033e451a608cdeb06c10c7e608831f03062c8a097c14f025d460e8588c5e9eb322947ac8bbe9ebf207472c8f5ea2f70a84015517183362de246cc3bb07d91eb63d688d911dd353e459831b116d2bd61758d4e90ef21dc57a85750ada2ac28b7c293162545460c58caca1e703f48a84ebd86da0022601c1bd180532ee7608c6498b7053c7f54b2f98b606f40d88cba905b20bc60d8183165d00fe416803f1d7a43cc6074c11863e30428b0cb45032a304a8aec91703fe2872111c07d04452d1e0ce8187168d452e46988b9071e22ea8a3c19b169945165b0818f1959302e59e8195181544f613d80e4a25f31cc69181c719591cae39587249fdb056c7f68544a2270f3c1ee8a24a1bb06540cc8b98a1830d6c16b50b9a0fe020c8ae50598d86428a7adc62d1eb53fd631591129fd341647f48ff51642069c6155059a0b2066c0cb819f165d41668608199033a2c9a7fac1a521722d827f4cb57217230927cdc41303e90b3e15f82ce9d5f0ffc75745638ac62a0260fc62d21b9175618d895d12de17544af4bbf885e00aa1a4ced114c502860508c1f18460d246124a95977e))) (q (q (ReplayFast.packedGroup 6 0x29dc5468a4b150a273c35a8338843f455c8a6894f1c86087a64cc4df0a8641542be8ba709ba0b7464c902390f62f9264cc6530a82150c8a68df305ae32641f0822f002132661f588af02d21af429690fe89bf194c2a090550106137c27e8dcb0aae277636b909489bf05c41f586bd18b6137c041854121721554839841f03ea1b5c8a68833238523a63d6908b1b3a23a45c5421f95723b3a002d0550f063c8c74a80050df23e5c37b856109fa422c31c8e9b128227745348a77149613d464c40058f063a5482a800520461af462d821f1d39408e74a8f230a82150c81184fd01fe1bd40bf82250c561cbc2745023a11621541e585610d7a408a002c3cb0f063c8c7d2865d0dea1584002902394d22a3c53b8a1d12163dc2002c7831e463a541e58fa50d2a197437a856109d200147bacc671ec329a45478a771ee22872782c6b904ad215674d8ece825f403442a812f03dd1dbe6bc8d890ede34d25d3c4e70af9218e03f8ba721fa218a163c2c7007d2cc64ee8b63032e2cc275ec0eb0119358e55c83288a373c1428d408d81063f9c057808d0abd25f61a28f7491d323a404f897c85d72ff46c18d71192a356c06cc0d91d790b9617282eb1aa1319e50e8a8f07fa268261bcf230f052e1e55c8d9c914313d461b47e18fc2358a44fccc5188a06245c3489797be2a22431c89f1136218c4508897110a21820e4cca7039231b20e3c1c718ce349262cccef1952075462c4f4b97aa07346534d418e2a42d25b2cbb3028230a22f4ca95152617a4550446f94aa2a047768a7284630c0c118846e846b09f411a4b2780f601cc278434f964e0d3c5b247e18fc2350481c8b869d2308548ee4c838b6a320a6dfcfd721a246520e3cc67038d359678e8e072001350e26e867b20463da22b7d0d10add31e617a8422979f2f3c0da91c8979f333c0df8bce98cf31e46438c670386318269ec0f30d3236fa677c1c9039e31ba641c5ab195d31e60da81b119292ede0d981b1176d24f649e8a750b0e2992638c77d09d131ae1b5811c98af3d140154b1d96c640ac58e41b997fa32540dc8d2497d73a444db4be3811242b2568cd9d1a3206745c6494d926a2b9c4a685a115a12ad63208ab493e705948e2491996ae064465346578cae28e448c840513e52c6609d8b1897b303b45f190689633051c63540d781ae33fc5ec8d0b18e23af46774137828604dc64140df81be350c58c8d6497c73ca400a41c7995e071c63a4b7789c2138c7054a2997c631e40dc8ce49237240c7a59074834b06940cb8c56854f0a9c48d49ef879e28a247cc8f9138a0f5c4f74b6784720b4a4a7c0ed1fcd246e5008f61129d0a9e50083f9080a246a06fc0df16ee0ab469e40df85560a9c5b340d7a0fe037c06b8beaa0ff33fc06c8bd89fb304e463846ed8c5e0c4200ec6ed00393f0e6c6819d1a213cc61818f30801713d40054f8f8b12477a7bdc71314dd3c9e7bd85710ace292276dcae91f86256a760c71313a53a3e1e789c89caf286c7768a149a93273477689c68be7478c6df45b38552337a0baca6f0e2629d20a9c6f90f0616cc2d885f302a605cc72b81711a9105ce54688cb07be25aa0a9c5b30be6395c0b9817502e216c4329907f0056054c17c8d4994d22a3c54688cb1252168c6a48d9c85f32a3446583dd139d054e40e8f27045241f41ae836302a60be2115c22b0b9139f624a916f1c85366614c91928be716c42d98a69151e36642f98d9d0b3e36ce6e58a5c9b3316c454685b3119635262ba8c098106292a2f9ca8d222e28722d8c5b10be52c361ce8c0887b70f6c46a897507b2275a56dcadb1d82257c1ef8a2495b722f445983d511a92aee1ce839b127d2616303839b0dbd24fe27384e500fd210e03d8fd88be7210c2d585af1a6109ae13585f2927b16342c48a5890270a4c01546ed9bde3d6a2d8c5a90b6116ce2d987828bef43cc0f745b38b661bb42fb8fd71d3629a453b8a8f151a292c73e8729108e1af435c89fd150e37741f984031e0626822d9c5b31b321bb42d985f71026210e6d985b51a69204e55d8ab9127a067c1ee83df127e261485582950ca605a47fe822910e91bb62d985f71db6137455c8db31a6a2c346ce85b514ba29a453b8a8f151a1edc244867109ea1bb43f984ef10260fcc14383c08b67472c74786ef157616c62d885b31a6517de42185f71449236e39482208bef17dc42188db1a92366255dcadb15762bb26a4ca8114e6467c7eb87230d7a352246dc5f71086236a55dc57f15753a3e2d885b31a29236e46d8a809a933a3c8e28a04908717dc421870d144d210e4218d491b3336642da8d169a930f5c38688d690871594375c70d150517de7eb85f714d229dc50e8a8f23961af44858f71119517de7eb86bd2396413c6a48edb14d229dc50e8a8f151a3a6c54489fd121613d437583d5068a17dc4b5870509be210c7c78e84a39744cc4654d49951a28741e889ce869b313c6c1834d1a9107465ee81d118e9470e07390ea9c87194c72151b3999e313c0c48b92a3371a6c27189e8a32b42142b746d593fa1b5450e517b81ce12ac8b8d191019945963558ed2a2c3040c7ac4c0b981631ca8a8cb1509fa0ca28a2ca2102ca29f2899ca770ada2a327b3caa114020e3c4e940a981523d62708d1f3143627ec1088a7e8edf384406f876e989b313466681891721) (ReplayFast.packedGroup 6 0x20c43f687b7159d20be0028681082602bc14a83c88d0300145ef8001151220ac05790550d0220bc8f388dd00a120be23e8545029e07bc26e90208d030014417841907e620ac53488550d0111e636181f1029e43cc2a284dd0afa11e2417c001015e41540f8814f203920ae0578001021e370472d90ea815f001405786238826393444b40af800a000482a8623015e106420d91470d7e29a45ef8a890d2a043c8c4882b09ba3f9c2be87ad11ba3b3c6058517105e34b2415ca691056215653b859314b920ae3408a1d13420fd44fe40af80022a2c0028bdf02be188c72680ae8c4700140008a8b0b4e106c5468a1d0d560fcc041815f1496268432391a08b4f00145ef8a891c9a0012290ca0b135e01c4570426f936228340388af0815f2b8c5838a3715e61aac1eb856d09ea09bc4f580af048e153455b8729107222248db8b010b4e261a137c4f50ada0f5c1a180af0c32188c7c540af8b262b3a002c8cb1056148447480051056000482a80af1142193c1f2826f10aa11f42a2814f03e20ee480581ee84df193c0878bc504dd02be1e588e9000a20ac0009055015e11f42a2814f02aa01442b081f107e63d82057cfd70c9e043c5e280af04df02d46f68f290af6008400f88dd10ea218a057cfd7021e0b0c057857b209a237443140af815e408400f826e91d3001400083531fad001641580050a43398445044978536453a002c8a1000a00041de882b0c9e415437a864f021e15ec23e8545029e43ac33d8637099a3a72002c82b1142193c37a800507e623a41e585611ec10016450882b0c9e001437a43a581fe3b32002c8e90d2a20044508001000a20ac32790550af60e1433d83a5018e33dc88a8521092d0e96087822315160cd41f391271fda04044a04385821e43aa002c82b1142193c37a8001021e20ac450897d150a1a540f4864f0796057c2bd90eb0cf61a6c1c283a520ba0dcc5478e9b00092a167de808321d5277633e8ff092fb20ac450864f0dea23a441588a10c9e00040878223151641542bd847d0a8a053c0ad90eb0cf6449c88a8941a0660e2c36a48e9905647044504005800a2872450c0011fad218e55c8c5290ab2ae48a8482b80021dbe545912315111a0646584df94ee2a3450e897d13f912fe53b8a69151a292c25f8a84843f29dc10f8a68879b2a344448a84825f0ff45f4882a824340245444005800a2682072c3310021012e54683d7143900764b5908b149615d48694005803a152a000c6b71196000426f800520aa048473090851d2a2bd427e812f0002048484284fd1d2a15042a184df000a4154340867b1cc2215432780f300961dbc00880e507991dbe035827b21aa0fa40b483bd131218da340ce610c9e1af436b8c5b233a19f48bf826b8776107a097ce9b162904862a08001000a03ae74a8120800300043c184df000a41542a1854101d6479c0978e9b065104be0978f1709ba425a097c4dd1fe503ae2a0854300021e0c26f800520aa2ae47fd91510d7a04ba000c7830d12137c00286cd20aa1dbc07591e709ba1eb474d8ecf1a6a2e7c27f8785005a066c06d8db10d7a1a0462d901506b6000464286d71a9609ac6db485586620ccc42a8f1681d703ac26e8fe68edf15042a1878309be001482a8ab91ff605cc830868111b21af47338c5b065e45fa340cad109fa04622fbcb4915ee2d640c08b288b3f107c87f451b87d60fb4114836089bf30dc791851b09be232a28dc0830a8237042af862d13b9137e0b880051d7a15042a18c3720aa146c6e584de8a3705c40af8005010615042a18c370ac213ec759887b151a2874542832f156a1ac44d08c671da5137e43d8a8d09be28747c283d715a106266118b550312329226fca69151e167c52e41199662250200ecdc71cb90016465801d000a415426f811918a60ca466e85f68233007474a800506a6415429484fd162a40840f7811914d229dc52584f50a36131226fc005003a0d4c74d401d91961e0c82a8005003a137c34084dd0ca23afc3b7869b0cfa218c62983291fe207bc07e826e90c713f425c8b148edf14a42f2876e8d0315f46298329204217de35e85f689bf1e0c0028e9b003b1a042af4005919615042a190550a52001400e8e611e463a543278ebf09be1794303876f09c62f9442ac0110776399a3b7ca69151e29dc54388a114b9137e3278e610d3619ec33e91c3079a1af462d841f03e90f3635e8c5b1d3900760029055003a05cc26f83cd0ede23a426e8ab9226636723b7c17309fa479c55c82dd12810f3626f801d000a0f342ab86818dae455a1e6c4fb1d6613f404181710db60d7c5478a4b12d6287454286bd139e3fe41e644df803a001482a83ed02e205b436b91570d7a316c74e80e7067213748b8433994d229dc74d821f949610b44b5401d800a1a2482a81af054a194c10f801d06721a0436e914d09be0b62340d1cb1d361dbc69a81431b11137e04486531d7e15042a19157229a37cc4a784e7096a137482982d50a121e1411786bd10c50ce63298543174e408c8a682dd05b1007610f80050ca60ce42ab863100390ce610f800505ba3fd436b9118843f00143298ebf09be087c27f878501fe0d6c1f088010d2a05fc8c48019011244ba10fc0051932137c82a821f09ba2ae476782cd896a142210fc21f0dba180442a83cb059a3e743408a69151e)) (q (ReplayFast.packedGroup 6 0x2a5a11fc66d08961f6440484c9047e38aa3fec64712c51e9650f8a231442286c4f8895f142a264c2ea86e5090e0a243c742b385160acc3c387ed1bb236e23bdc63f08a215ac243809f1c391dc6243894707a6137a18dc31b1339185630a89a68e670a2c14689588e030fe44fb4643851645b210fc3cf043d19060b284f50c46114226fc69d09bd189634a81ee8217042c55945ed879e21aa298caab1d261c8c53989a90a622a022dfc1f51fd607ca2bad0f30a0d154e6f591588aa3267c4fd8a7b017f090405f8eb88a2725dc54b86011be513de1fc89fa89bf1a8c35285210aa112fe0258dd3139911e652d8fc9133510f6502888515390dbe22582410ee238aa137c44b0cda164c24485f904dd0ce66cb8d950a1e322a137c5930a25087e27a81650b26188c289404b879e04ba00ec3dd07ae270a002c8cb0003000402584131c9a00040258413203e087c5458001000a012c87c86bf1d2a29dc5448a5d14d22a1c00e91db0bd9012e00280010096193c36186b70d7e020454586f707963c8c50e847914ee3a54882826e85f30cac74087a520e640846f58c1e8097287402582f9000200147de86b715161b0c53b8a8913fa2a1c0b291372255012e5348a1d00020be419c8a770d6e2a2c544816509ea2a1c52e801d0912012a19ccf230009012e2a98ea709ed00165468001000a0f2c02584131e5605ca002c0010672104c72680048673000435b8a8b0d561b0c17c800506720dbc80f83f313fa28748e58a7714d20d142df436f8002001417c86c30d6e2a2c35583390dc227f450e8a77150e29a452e801d068a13d41b784de879b186c77b43398cf21c1c04089fd143a0fcc19c89a11b96020c1a2828d0ac2292c3238e70867328745438a5d1342020c2dc8e3f14950be635f80008457044c081421f8d6e000200ec85514d1001600086b70e2a2a22000c8cb151e000474a80050c860ce2002c575000a00043278fa28003190c2ba80051fae3a6c11580010d7a1ae4847864109ba087a000c22b0c863f5c2ba800102be0be400e817314d229dc8e588250e52176c41c83cc803b2a342be8173097e00742e4835b0a090be60af822b0c862a345348a77239625ac4e78e19104908ae3218e9b1fae15d40028295045642ac84986b9151a1b8c5348a77139e27f4543908f09ea1acc1a089a11ec6100c745422b9d363f5c11590a90d7a1ae420782f909ba190217cc0010f5a15f4312422b82da05a40af82f90e0229a443d8a77239620943948839079a08ac759843d00551c0617c8a8d14ee273c52586818d66091a321c00502e20d4c00281711b82398c7eb86bd0d7219064d08a6914ba27f44428a868c4b42a485583e107e6103c0af81df02a6226c44e853110c115d63c180051f4a15d474d8e95043d15d63c180050a9705c41a9400389361264001802a8423112c2e94005943a001454740bf9d1a38aa002c0050aea193c78c80051d2a15d4002864f0dea189400280bf0ac244145348a7712d6292c7b0816509ea0a2c243864b0e023c043528e28817f02fc54582110c4a152c32083cf139d19060028e95000a15d4327864107d21bda320c625000a15d432786f50ac23dd420ac41506563a046a980c7226237ca312c005238215d2311c3430d5e14822bac0bf0edd152e5068a0b121626fc0b2877b2089148637386248a270594853445189ea427a221c7d7183d02fe54780050d7a242c79180be83db0bb437c40bf94d227f44f98a76800b012c50e80051fad02be24485d2800b0014546406f90123dca002c783000202fc54786bd08a2242c43d8a6913fa188c0028e850c9a18047598f770dbe110c58640058d6219041a286b9150e16e4373806f0bca02bc002880510821ccc41385131bb901be43d8df303da25ac525857500dd114654786b9150e29a44fe89a1110a21ac0388a5d071a0c6433d86df204a17944ca84510c8202bc40288410a422c144db87b31421148632185210a9637745f585950f6628322a5c9b515e216542a545218a420012321ca0b135e1ecc57040058ffa20c400244519366283c3218afe800b19043588004817f114405f8a8e8b7f13d430b40bf87d61e0c35c8a69017e1af448585bf0c473a6c26f45bf93fa273c2df896b00de46ec2b08db28b7f19f43298f871b9a362a228ca8f1342273c228812f1cea3a6c41d80832356292a2d3c0c715ba442a290c83d1bb2456c2908dc102be39747ab89908a4326b475c8a0883db15dc72d8d991e8a05aa05fc6b3139d02be35887ff0e4e00162df8ea50de1000646580050c4600040578005151602fc1a981ed0c9e42142bd86c30dee0f2c2d3841b0d7e287423c910514ee09be5258165090e09ba0c4cecb031111e650e89cf13fa2a1c85b89a0817f00040578005021e2a2c0af81ed0cf2193c84286f70ac215e42bd86c30796200434a85a707e6106c0f486bf20a202fc151863709062874137c9fd12d6292c54389a1068a192c7f740bf8d7e46241e5867902be441487584d9090602fc18c8a1d0a4209bc27a85510fee39d482289ce817f441401b85e5143a29a43738a77139e27f454389a109ea1abc1a180be83db225c00240af800a00040879055015e20ac3408413105e11e41e4829b0542033423e8d4d03d920be41780050d02104c4158bdf00022a2c5718b0715e6261c355856d239a) (ReplayFast.packedGroup 6 0x1b0c002901f0d7e1adc04083f308260dd41a089cb137a3ef44c689c1139a0a3474a83b71cf235221a0c053203e104c36180050d7e1adc04083f306ea07b42b0851500a61b0c00286bf0d6e020480f83f308260dd438d85310c9e1bdc1e5834113f229b44ce90b714310d0602986c3000a1afc35b8081203e0fcc20983750e3614c432786f707961abc7de859506820e3c2f383711326086c4cf43718b720904435837114361e8c372881e8bcf287c10d8a7a8a632a645108f67134a17b450045158a6229c21bac37513ae1c5c4ea4375a226179c5538a711406269c54d8a230d660d043378241051a0dd42b98f890c2e201428a45e78e2e281454e89a9216e28922cac9fb13e20f3c10d4531800a1b0c50183410b2a25cc1ec8bfb14460a2c29883b502be05946e08a7e8b2b1b0c501852114460f3c2988eb90102269a298c7bb0e523ef47e68a7e8a43104c877449387a60a2c04f864b1bc5086e2b384f506860594290405380a6001410d8a750e2229c210dc00500a63f5c10d84930e2216244b98fbd14fe10b4253ce9514a5124e00280531fae086c4bb84930bce2a0a249c0531f7a3f5a237cae91db62702221d1d714f9086e10d867b00a600147eb84430e2227545388589092629fc251848b08da38cc23744a38b121c447eb8a531dda1ca41108fa51446012c1fc89a7082a280a249c4951c964524237ca230096269a221c053000a2aa44ec8a7523e611bc51383cf0926295c0418a830ace110a249c9d900a647cc2378a27079e29d45548fbd0c822a0a237c40b21dd110e27a81650c463eaa10dc0530ade001201dc6690075014e02984dd0435100e2b985671501086e0298e950f05014e02980050946129c10d84030c42193c7308f2714ce272c523896710e21ae41e583e90b06121c04f8a6d0cd6110c4ce840f114638bc39c87c509260c6448191b10b92057c535854f043a2fb43f94443813e192c14488108807129c3108e611f4a110c5338a47079628644ce8583090e059443785c48437001402984a3094e19ec371858908de193c7308f270a620fa410d84f5080617c439c87c51206120c2e488230d7a1fc42ca8643149a27d421a89c68c8713d42c4904a8be313d44ab904b1331100e35c864f0b12100c4b18a4f051217c435e88748be319cc38288450d7a20244fa87b3048217947628df0880713d42c48eed0e520884201904b0bd71af44ae421b9cc2129c29883e920d20f2c35c8589139a29244b48a7b013e086c2f5899f0e72240c5b545eb851237143c3883d1bba100c35e89fa8437086c2e491f88a6339841e58f270b123e9422184bf0bd614c47b845eb942a3bb439482210a631af407a44bf943612fc4cf44438cf6138c88e80c722920cac20a844322b111be00280530946129c29885f10bd60f6c386846f144a25d43fb87230686190a2f5c3db07e21c343d6857d150229542378975013e1ca45c5822107e617aa298c00500a6128c253868f0a611ad688989c107ae275a298c3eb000a1eb433d870d09c6289488e8f870a611a3e84884a70d7a1c34540846f0fb2236a253cfbd094e18863868a72894f3ef42718dc102e23f9c2c483eb094e2b6c5c686210e1a2952310c09f0e1a25d2253c49520e6129c2f8c70d13ad129e2c4870d144a012c4d444a380a600147bd84a300a6001476084a71e4e1c4c5108a7d079e3dc41fc86bd1401129e02980050f06128c7608fa50c4229f44b88a5107b23bb4325809f090e1fcc3e78789094e10c42f889a51c5e1ce418c8903055e08748768a928be30f643718673051241dc6e285f115251886389800489473ef43c140538946014c0028a7512ee2a0c310868f09ba295a347c57f0859188600284a31506014c8f2897714ea179e27a857f1135144e74a8a568a1b143428b8c8c894700140298fbd12ee27641ec83f11556421c2b98a271eca0d0c14588311bb245041da4053800a0a944748941144e276453a83cf0686014c35c8a9f0b723ef474a8a8314ae1fd48c6828d0d6a144c4d5405391d2289c4ec8343079e1b9c53a8005154a251c541856709ea15fc0b28053185e3eac1f988190fe61fc43fb87cf1cea0ed4884861b0c42189c4d580c708da212452b831909461a3c21885e512122a5c3ff85e712b31b1c54f49479f7a250647489408a4314847d54941800a467c5558a2713b229d42b9834312822a0c0b2857f1f56186439483b510722eba4a0ca2713b20d0c44a8aab233e12548f28e7d20e626ac6e0815f221239d441d91ab0aee295a474cfa511d220ae4158aaa91d3001447482951556276453a8a830d6615fc39d8a57209a4792474c1711b8122862b9856715f922763878a528b2b16544ae489b9d2a412c52b419181661e6c05a41878322226c0ce81871685226e65c818316f106466518d0103222d4a44bd0a1112e06740c38b44912f225c6524199913622740cc8187182522768658c4091373294686818d184515762ae8c411a1a06545c1455d8aba06640ce8b24912f06445aa40bb817625e2442cb7d1876341a2dbc05107763b322cac6e512b6259c4b1896d0682165427a85b70d6a3c44262487594ae100c4fa486389ba41a2430c70b13492156014845a905f27344fd838f14fd1ffe3ff8a0690570f744ec47ff93b210d454b47d99352100c50247278faa1c9c8d544c98bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cc04647cba1d647ac27547b79a8e35bc1548b908bfb17f412947a3a262455a3cec5af0b560a722fec5fd04b51e360c18b9a8f0f3a540c84747842e439a356c3a1065217b444b466796ea067467d462181da2a422f6c82f23e6160c2a5ca8b0a96273a24ed02d2042022432786950cce188424e867d0e7111d6442909b0bd9009e7ef84fd03de07c429384750d8a3b7c22c86370046009c18286ad01991c9e3a3872716a91d767ef84fd0ff63c2c2934747830a066c5a247399f0633d420f44c7898e310a2f6c5ed1a0d1c9e0c78ca48e47238c44f47059b3e35146c9825111f5190e5b78c31032a33aa23ccb97032a31420a0cbb30281097e66c8ce904be336a00ec01d13de11e22f8c5f1139d0b4616182d10c6d16668368aa0818b114c06283010526190a0ccc1990b3220ba380cc21168e461c48c46af99520634613468f8cba196c8454599895e16648f9467397b633c46398d0d01b23402216c0e7085919b663a8d031a1e33cc06c8bdc828305045b2813b1809199e0fa81f3024a4332311c623165a060c60c4623832a06045a5403d807a3d0c3114643820600aa0a2c1451631177e68a85df198d179e2f38c6c885b134421646238c46342a320cea105ad188e09f81431851188634a8801083e33da138c271188d185e20f81f68c0b34446628181188917164e7890b151e297453b8a1d188e17122fccff110f117c61e78a1c8bdb38dc61145e7980e065459c45df83062e222d9cb570b6633e22e2c4890611154613b8e128a970e3c4fe41a5834a3672263cd0f032a2e1225fca53071e27d2257d0bb14c1128e5d481811791120640e880088f300744ed442d88e213c220ac0770f3902fe1a280be86eb0a5432e8ff51eb618da174cd9b0a22323a143c505095e141a137c4b10a0d086e421905a82eb019c903412fa1861b2a05fc4f51d6d014e713905a8097000402980bf14b2012c097817521f2104c7d28a670d7e259c2c0856714da19b474a8a470c96027c71a88110f920a1c3f685ed079105d602980bf14b2272c0ba804b025e1b0c3278e211d2a1bdc53383e904de267435f8478825f05d405f804b00a6296449e8a75043629c473086b9079629b40978fa506ea259c37186711396121471a864b013e1f243e8883d0fa6203c3c68705098e0a1c17483f3016e267473f867d06320c5c1578903043a1724535412f8d7239841e590851396193c50c83e9025e267433e8f831be6181425584eb082a373210dc0bf0e2229d20bac001017e086c53886b702e90dd674a8a4684df3e947cb8a1907960d0c1ba4175817e05d210dc21b0001087e4bd809f1559086e05f871b14dd02fe002821b04de087c05f89cd06921fc43ef86b713aa199c35f89d0843f09bc35b80bf04de001410d804b043e10b42c386bf1f4a177c27a83490fe21f7c24086671096294a240ca4f209625ba216ce950095087e05f826f000a086c0258e95043e10b438d8a5314fe212c240442d885a29f210fc64f0dee1b0c1e583e9043e120435786bf0bcd120635f8a9a843f173c2fc84790aa2212c10f8a5288f3106c17c442d9442087c550426f84de001421689d90e222752216c0050096152c23c821b085a2a0c554821f144d10b6002821b0096014c74a842d09d2128c3888a7e84df11e4025805304de0fa47308ea309d109be0258e950436014c025800508f217c413786710b0e3c9c2748e6107961ae42e2844b0b2a292425f915f090117e67118a1a8b8b293c53d8a1f090a13d427785c507e6268c20a82f884df289c54186b904de2a7a2f8c479009615ce2bc81ec88f3012c10d800508f2152c2b98fa51d2a10b62c3871114a625cc2168a7e8ae7161c55491f3150614ac2b38e65089625622a5c5791b7d11e610d80050096152c2b98e950ce2161c7938fa50d72177c1a4859508f21fca2efca4912d23eb453d45738a962a0c28983490fe61f3c71a918a88f3112c3e7896f1c6a293a10dc00500a6272423c8a610d5e02fc52d8573142e3a3c10d45738096001402980bf14b615fc27a8fa51d2a25948258a4488f31adc02980bf14b62994002893d00963a545228eed0e5208843898a5f1cc20f2c216896507ca285c380841508f102fe025857906a605c40f6404b817e275c00280bf00961c5c298c6b713a90dd60b2913b1cf2442205fc0bf000a29cc1ba85158e2e29c21bac6b7009502fe00285f100960dd428a9113144a1b0c04086bf140a26a405f8a9c8a2b161c87c86bf08062a04768851515390dd62f8804b000a15cc38b85310d6e177c33c86c301021c1c35f83f306e914c62c390f90d7e1adc53f8531153517c60298a6300a6001402587170d6e2982025c04b13ae0014025870d13b117b60af8d688a7f159c61745318896145633685948693159c3db404b9fae014c002893d0f0614c435c85150e1a298c5398a25153a0d24338804b135214fc52a85ed0ac21d1c20145ed94e616540418a808a7f20d424087d50bca1f2c6f98e3512e914568898a6514ea2aac5138a9f0d66145410d875c8a63014c002893d0d7214c43868a6314e60d24338853f1502100c2cac4890bf21eda29fc1710d7a10f484789a88a631ae402980050f0629944158a7515562a7c2b9851514ae176c54b888910621fb47a6853f15051456393883486e329942258a9e86831f64555405380a6) (q (ReplayFast.packedGroup 6 0x2f822e1c5c306c11476353851c84e300fc81082708853177c2148916803f422c00f412d91aa1c2446b40c5903a031201cc65300720d9485440b58b3a058c79f401fa04202cc05a80a5003e01cc09643df91fa0f7c49848e9880e269a46fc3ff080e265a46dc65305220cac8608f86913f058c541489b822a0572442c36702360cec63a487982c6247a43ad03520f921c643890bd038206f45dd48719e7634ca424c84902310fee4dd83fb148121be1c1915908450c6e18d8966839307240db81bd18bd1e8e0e387a318b2321c63048498386075c0d0c1a117a920f60e18c58839720f40e581cf0386075c5e141cb907a2f3c65781cb17b920f641e8849127232a2424c1b703822f2a41ecbcf1a4904ce8108133014920ae45383ff1179207e453840511751ffe2d285a311bd1fee1858422804f009c5c947f5880a263a099c1311fa604ca179c4dd1ac9085e179821682171a6408547a3836e33ba15cc2b91d21016e1698cfc806700cc02d44ed8c5a13b23cdccf703e5164e2c98e648f1b159c49b475d80fa46121bfc0f308fa0dfa3a4c8d30e2e232a39cc3d714451c2638488d28e6f42fc468472784fe0d7221ec43d14e51bee009820485670f4c15946ad80da019c27946778202325a0d0cba303422c42333c2ab12e5188e37c8fd68c0719f478445fd8bb20d822f6c48f0f45177e0b181611435171649789290a56249207bc74901ed13e632884ab0c6d135e32686511ed113563338d6e842f18bc10b85fc864709b41918e970721132e38b8a408807100c8e544c78cf20052257c929094723dc496449d920a24b208bc117197d120e3938cbc88b32434497838f1225115649784538e2224ca227c71b20d905164a481450e221c5c4aa442982ca249a1a6d0c912510be6329867901da4272147c165123909c62518bd484cb03443cd80ce84631e34698414592a21c344a94137828a04dc7ec8d0a81cb039448e419998562f7a091c5df04ca066c0c28b4a822f342c0c18b8081cb05944a240c59ebe05b4015404ba042327a009c04b0d76012c00986c90741009e62781951a49008e4d489ab0e1a2682009c04b0d92012c35d80130096008c360856f02461fec0258199004e004c0ed80230a4e11540ee86c10ade137433d86f70df6077c0d78f23018a132c87b40c58ade0fa440082f904b6031436a8a8a818b238c06282c50fb1004e02586bb08a6004c011804b0d8215bc33d87fb0332009c07283bb21ee13345b640e58ff6012c0cc80130a7a14e47918e9508a6009c3c280230d8215bc26a867b07d21b1427180e500221a6c8cd827f0bca307c33b873904e203168f98e1111c61c442c1834d13a9004e22987fb0096066401186c10dea15842b784d50cf6009c0af8e951e46004c1f283bb022e141c87b8431090647cc3fa854b105e17b4388854f12e6294c3f9864b051d004e7918e950cf60fa42719127024a03fc293815d0a0e188c22780130c0608c2011c02320aa0312138c54b23e6273c4d089fd18662a1a062c04b0046009c0ed86fb09ae149a011c04b0d76012c360804b0ff6066437a84530ff6158401380230f0a057c74a8f23018a0f948458458818b09c42e2402380961fec013819908a615bc37a8023018a15840af8e951e4610a41f2845988b23f5440f91f288b3152c13884c688531fec2298f2307d209c441540239fbe38042938f2300f601cc36284591dbe008c34a8e51019a3a72062c56f1d2a3c8c8458fa50939009e3fd804b004e13e436086bb033215bc25780c50247138c76a40c5885223d40ba80c502460fa2214c415207a2b12091c123025e103c6eb41238a4e19ec26e84e30d36132c1c083b90851031633d88f50d82138c10681230a4e0314265873889f3012c35d802720aa009c20a903d158a012c01384150a4e1fec0cc86f50eba135e36284f888a71fec229804a804f1fec02580270d82370435d81990ade135435684d70e6e06242f68b148e6f3f7c27e81f103de149c7e583b90601135e37b87fa89ab19ec27184dd213912be02587fb0d76114e37b81998c9e1b042b74027804e3f7c3fd804b0d821aec257856f033223c43278fa50bf219f48098df4804f012c3fd84530d821aec362856f0c9e1bd425784fd004e149a257c6bb0d8206242578b14804f193c37a86f703de07c401383e9081e4012013c64f03de07c47d2841f0616009c6f9445383de07c439b906b0bf2403414887ff0d7615ba08bcf231fbe1e1470080ff0d8a149c03c806908a620f47a481f5222a05fc01584d709aa045c14f86370432195411e483d80e601ec74a87790dee20d632784f28ef30eec1f440c58ef207dc06285268ebb1b143ae482b9f4a171240fc71114fe25cc529894b1c3638d22e2c81f0b8912fe25f89c6903f15840f64819881e1dbe14d8e7e8adf15bc3b745c59faa38448f985c509121c444ea8a231462280a072c33301c9204655389d7071e28120ccc5590332314a186c30d11c51fee02586bb0ff512be2a591f30b0616344178dc1095d203e38a8d4115111ffe81084dd13ba00523fdc04b0d823f5a3fac4c70e062dfa3cec79d1629111622285068c47149c18185068853149c283842921050a76311829c8f2b23c42d8411784b2096c03c81168f031e043ca47d985d616ac3eacc9117f235fc6ab80d91ad91f4e0ca8b9c8fa3) (ReplayFast.packedGroup 6 0x288a05dd01f09762fec56d80ba85e31c5c50e40bb88360fcc25d8bfb0d6e0f9c05d89a9134e264c4cc89570c921aac1a2828b1ce215846e585688177106c1f98bfb0d6e02ec29b864905e212546e0855702be232c2b08a8b22ca287229bc4bb17f60f9c361897514aa1afc1f6906911aa2a74009809f04822c845b742f1817612ec17883e71d721ee440486b70d7e37040f491c70a6e112472242f197f61adc2eb40bb89762fec35b83e701760bc42b186150c7620c43f68dd90ba918ee32486f10e2e1a7435f8a53144629fc54d84870cde263230aca2514aa2a0475c8e791dd90bc605d850b000902ee25d8bfb07ce02ec30a863b05e220c46ec8eb90d82286231dc6b70c4b1b0453846158d8229ca178c6490d56423437840bb87e612ec5fd80bb0d6e0f9c34186bf05e228942ebc71714450bc618c8eb9051a1ee43c888090a6e19bc3d982410bca175c1788449016e40a229bca9d0e2e2a6a25dc0bb06320f9c36186830dd2398401b86bf0e0e1b0404084e307961794209800507d20d1c25d85370c2a26745368a671432059489a46158c2a264c4cc8957133e0d1473646158c2a20144aa87b309ea15fc527904b22e9185671e87b50bab3ae472b4537916e233c45988bd1192230c2dc866f0c96121c4c644bb8d061c1c209847f01021b0435f84951b8205bc1c0853710aa0a8a05dc2ef0d06252c38386c101020fcc2098a6f01763ef422180051dda1fdc73a88d112e2373c510444f917e07c2177c6c10d7e020434482ef000a1a0c4a586b707ce113c1e5871b13b62a6a227c62d0ded0bbe4ee868912961adc341800509760bbc32a86090bd21a2419b8053089e35ec2d78d048977385c4c742ef8d12252c7de8bdf0a0e1b0c87989dd0d12252c35b83e70d06014c25d847108fe13642e380b70c7614dc0f883f308263c6430a87a50cd23ae43dc879105de175483644bb89e612ec073845b1f3618924eec6891d2a252a4edc6890e0e020420989a70b3201c451143e787ce1adc3618a030e36275a1f3c6c314021374361868313b6398438384131f7a27c445d89f513f6004c24983e712b9276e4ed86c31409276e35b86c313ae1ab638b8a02809b011c02691bf0d59275e360800493a32fec51249b18afe26c24e4c9cb13f20e3c53849c7844640ba44cc899118526fe26c8047177d26de0e08ba89307212422f494b8d6e203a48bc6b507a3235435a891707a222f248bc6b5117122b6465887991ae12ce38888d28873023c5e84301991e06c468c4133814a31f42594121995e332c0cb819b183a2d3c63e8132822f045c88281208267128405241219e460484456817b041204cc74a86c1195e24a400f8b412406165c558809f130504ce0908f231d2a24a453b896b22ba22b40bd8a4b013e1dc4159866106022d3c099864f21c90c062cb86c114d109964a58ca7199631f44df4133a2ba25ac5258a77136e2a22090c209022e0f8c87a8ea31cc23e9419b81210f3e2c8c63e820912520cdc0908b2f216231fa08bc917041224a474a8fa50d8639542a583a1138e045c726901f0d82359c19b812106763bec21c4117841224a41dd83b90d8204cc44b81890de631f427e80a5215e045c1328c5d060221e453449c78d7e39846f08337024218242f48d6093871b047dd49bb8a463d4a48bcf23115a05ec4948a8b041207b44dd84fd18fa071c1bd8917138642bc3698caa938706f462e86d318c526fe0e0827093773c8c0bd88ad03da15ec10489290d861b042a583a102663b2c65249b98a762f7a4dbc68b0ee315ac3b849b58d761dfa479c1011e7122ae62488ab11e6166c47249b386b2240a256c087095a10b483980a68f7b0d1c009479383e207bc7f88305061600523c6c5450b611a9e56687928c4f4764541461f802622e230ec1650f1a088435387290c3a189c30f9138876f0fe411087290c3a189c30f87bd076d26c60b285671ed926be2128365062126b6706915893472c5479e8118933723541e888b890a702944294997a1b210141fb8a26905333cc2da8d5c81ef03dc414499196c62d3c0da8b92931f3c1c26c498d8dce38924c3cde11f2e25b248dc91b120609ec881424b8aca092a4bec1df21550e2e0a8835e861b0e2c186497b9e322b6a4bcca3f0e22290a430ce9520d10dee1bd83a0902726a443089b90e1626aa14bc297102512ce2598c2d1746073460744b389662eb40d98c1c896707040db8ba0895312cc2548636918307bc0f8841b019921e6288850f1b0920f60e38f1b03951ff604783108fc71f8c46088791469192632487fc8f47435419a43df87be229a0e3c1c7107a1e8a4b2c44b0b25258e7b5872106bd25663298cf489ef13dc50d495593f6267c3d98a7a92a741cc76e8e8092a347741ae44ef89ea13ba31ec63d0c9625c217cc2f920d10e8e7da8289074520fe2ce9168851f058c147450d851a20fc3528d908673023c82942e986721434174494b8392332a4a4c3eb11b60fb24a3c11b1409251608d91989283431c4244939892e1df249bc8710da641c248fcebb06163a1a384cbe10e12046248ed15514ad24660738ef088f311e4695491799aa1b4c661490d82c646e2484c401140d241622588ce91f72e3c45d46a9a1aa1aa23b8c1650ee110fe21f823691ef24cc496870b1261212624c855e8e1307542f345df9092))) (q (q (ReplayFast.packedGroup 6 0xb407f86cd125234940078d0904ea074c09c86131a422f5c287808f207e05e40698dcb1de1184e134861319c109d63c284ff0a761b5c1ad82750b962b7a351c09b20623f0a34ec929192a1adc35d85a394d2168c547463d9b06074c5f843fd841224a4465863d18fa0ff42fb463d838e24a2309c26d04c633ec3e68cec89bf046c81f43fd8942072a0cbc6f1030a065c60b43ab951e101c1ff8405134228747d489fc864f0e1c20e42e7981229da146c0930abd00ee16a81650ad618f4243803b07a6255c14691e10c260ff4351869d0d4a31da146c2d500760f4c4b8895707562b6c1e5828d130d00ee16a803b0ee20b9c33486650ef626ac360831a85cf0b5401d87710516027c243863d0ad605944d282e7076627b43dc403b8ad6121c0b284df0c7a25c401d8956851b0a34334848702ca1b9c88387b9102a1b0c4ae42d59a9e2342055c3270522197c65d82d50156169611780668b4316942d088ec8a3b3a2470d9196817302e408d85a108961472402c49f0e551f4e29186bd20391a0e3418e40818b396406247b5920a23122fdc32b0522443a0e2c2090389127644e8a5685633a5452841c58d86421400b8fa9066e1b24741849d0bf6071445b83cb11a222cc45c88c711ae19942038289237a21143c482b122ed071661c81871fbe40340e245fb8d863ea400b844323c216742fd872d11a117ee7d4801708861b0c8f0859d0e5a353a24ece95114e421400b8fa9066e3a0c24e85fb030d0646194819118a51ece2c1859d1251175e2eb877e8f4f058c2b088251e4a291a3d2c1631e491e4627184408f1f138c0b547778c9e17fa02ac13100a91ce636189c6879f0f3c77e418b83163462399d1e9195d1cb64738c53020a04ca357ced91cbe1aba378cca90316309a368d1050025192643f8eab126518ee2da8870872f0e5c117835c8c2b2b5c57d857f15d517fe07390368baf004c0cf45638ac645322eacb7b1a0603745b145698c6618bc0738de4875f1c344944297868a0eba031c06b00c5004600882968073004401c40c5802203121bfc01106fd158e008877682170044085453780222dda260c011157512ee0088c56888b00448b040a9802202a2220c0111619054e008815287af004449f432f80220cba1e8c011225d0ee60088f16864f0044193438f80222622143c01109810a160088bbe84f700447ac422d80221cb20bac011050905ae0088be48223004458940a38022110204cc01102d500d6008803480ff0044559406d80222452035c011114901a60088e0a805700440154067802201fa02bc40315a90066328867900321adc72686c1077218dc25484ab0a06013646e8508803300643608e4d002219e426e86510d3611fc27386b721d21b0c2098ebb0d7e028c0268057050a111480b4057802211fc328835f06ba09fc808893f0c1e3cdc2468111045a00ac5ec905105420262026c9c711ba0d7a00cc6b7002243a4361804d21560062026ce4d0d7e004433c8651077e18dc87486c31642013483e87a7066203fc1af902f050d01360088019a18641241ae827b127d0046008806700da13c402683d1110e004600886e907ae0062024cd330fa6315200cc0191129011e0de8bd68037000449440198d6e0e3c008c8910036015c00c801102ee12ea008d1c100ce01a4035805700da0044023804902ea07ba290c6790c6d015e42880570e82004a02bc05723823b2202bc52100d2019c10280470092015a290c64f09760eec37b44bb80ce01a410280470092214a1fac3e5078d0f9e2aa877c87af2244386887a87a32254389887a871f222c38b887a85e3160473d4071a15e31740de81b1198501be040845117f61adc05d83e70d060bc41c78a23134e2a6c0388eb906321ee4037911885e31b0c1f386b708a22fec04082f1068e1a0c36084dd01760a941fa800507a20f5c38b86d1144a45d453989a9226a450430a43d787a20bc41a382a50e2e28948ba886b13510f4617883cb07a20d741af83d70e2e28921ebc22f09c60f5c448852087eb1b0c1f386b708a22fec04082f10d061c1c1f980bb09c61b0426e88b707ea0e34461885111aa22f432386ab068a0a3425d8e7107960d741af822f0a430454270807e897715846e5889887eb22dc1f983f5116e0bc41e588bd068a0f4477c88cd1ce6233a1e8c6531dd20e9c3fc8f47205e08cc80b80050d3616c48a984950af90bc600988b705e20f441fa445187ce02ec35b8e610a42441435f80810796004c45b82f107eb22f443588ce871f234c39c8aa685e3234c1c788b881770bc426e80ba85e3252c74a80bb85e20fd44e883f501761a0c2288e47142911460408fbd07ce1a0c5fd895f1436264c32586e5090e0a2435f8707143e0fcc3c743f581020fd417880bb1f7a29541f38975135217fc46a43f58d82020425d80bb05de0f9c22883f512d2267c2ff88c888a329444cc8e610d7e0f2c0388a4e87eb1b9c17783e7090e11444d2863d0e660fd43c786bf1531114624383e70d06398432786bf0e0e0f2c37a83f30ac214dc3dd87290ac6114441188ca8ac729b4038899c8a6f0d1475c917d075d12ee17880bb14aa2a0475a84bb010226a225dc6e712ea0a2c325848707ce1e3c8d342f181760bc41f386b70d7e020425d8717134225ac8208a86897725cc54d9041134d0bc635b8bfb05e2) (ReplayFast.packedGroup 6 0xf8c37a865d0c5e18ac77a9085032e1c4c52b8a2712ee281c71c820b135624cc6ea84e8832f1bd432e8ef5211642fc37c83e30c5e18ac842819706263ccc0dd819302ee195c1d241bb83ba08220cbd08b217e26545b9805309a9064e35d8004830f1c4c52b8a2712ee281c2b88e39001a0c4c4d5414d819e19ec6f241479ab635c41718bfc828716446ef413990ce010a094c31b14dd047e0cb8604823b16dc7f4410789ba45ea07ec4291f2503962c1861c81c3160c1db40db83ca463a055c2d30e0902a616987e081470a4c320409d8b021652046c2d106bd021e31884ec80ff15042a1806680d30274766406592f21c34265404d8d7643ca021c07f045a1b7a016c8df07f5006e072828f02c228ca006c01b0942003200dc04d001a010c806802d0026006c85491fb00ca01a4002808d010e1b0c4038dbe811b40347018f9c810f0a0c0a68087074e1e32043c6db0b6101a6006802d0086006c02680650a461412032d00d002642a404380e1204203f403281290a461b0405184bb11c6092483e406581fa43cc8fd900d2042197c0708cc9095a2084054404d801a4084021900d005a0a0c00d865f1b5a1abc02690f3000a1b0c664893c809b148c25a85028087006c0f8800d201a00b400990a91c06038410680bd02a23e72016c00d0942010c00680e10059011605e835e808701140098043001a403400d8fbf1a46013458f40458026010c006900d00363efc0fc8b1f008a01360f8900d01c240848798149009a02ac36088e2809b01f429c80a2808b33340c28d8c808700348069021008a07e458f84a100260e5c02181490252436c0c986c3000a136c49e4045801a03840228cad005a1282022c00d201a006c7df80e100860a0c6918b1f1a2e12847ef83ad0252380c04681930d8628b48cf4043801a1284006801b01c207c4016c013041a02f41c5401b801a4034810865f010e0384250801303c607ac70190ab003600b47f8841f00860e5c58f84db09a637bc034835c80874084806865f199100b600690210942078c0f580c70f25006e46084dd129500360168043008a001400d834b03b631942328cad00261c041ab8cc102860d6c6588269169a036c1a381af04061da43b5876d0ea21dd43d5839106ce0db4659850b0d8a3f446f4800d23fa061a022c01b19ae11942d78cac805b006c2328cad0696010c009870106ae33040a1835b196209a45a680db068e06bc0168ccd008a0e443d5876d0406335c65685ad03e2334c07e81490fa614b2022c36702860dac1b48c65196643cc292811d19ae142c6688cd3008a16b4398404386960c541a5801b195a31f466b8c030b5e24a200dc34b020e06ec38081db00360d5c009837b0db616c460189288037010c083834b03b6013400d85270d8a10b42688e0f1dc2400200dc1bb0696041c0ed8043180616c400d404d83760d2c08381db09be03ec44b80430462051c1948c030a1e047c3ad82010fd608142d8878a808706ec44b8107069613fc0ed84df01f604e421b82f3040a109c23180430a16300c08f87530eae1f0c3e382fb089a127c26191c2808706ec1a5870109fe10dc179820508c6109c0aa800704ba039c08381db09be010402686b70dae019441691110652300c2ac85d71286006c1ad85af0085019624f8c691d2a019486e82fd0f0613743288ee685e711f428f842d05e60802102cd2d03062e620fdc4d31d0e15a480541bb820e0d2c071815103c6081208ec523071243ca083c34b03762e440c18d2301c6054437d81bb06962e440c18d2303f6324c07d815101c6063c6c6835b06ae360408e836d1ab2041c1024325916205940b088fe820f0d2c0fd8c93027201040a880e3035e36b4083811f0d96351c1348b911ade1edc19241078a16143c28b8da91b4a11cc2f18106864b03743ac87570f321f6c19284610d1a27a46d7411d83760d2c5c881831a4607ec649818f1b1a0d5c6c0813906b6351c134834701f611a40d787af023911a61a58b9103060c5469144379a52060c5ca41bb88ca1c040dd82ed079218bc37a90e283771194380834b068e0d6c1ab889708d206ec3098269086e31f426f461399c6060c5b444df967a060c63941bb98fa06ea234c34b08ca0ca40f8870308d2052487980050fa616c2234c1290d821aec8f944658696038c21fc151041910de07d836b02721ebc635434b80a20d2c0ac85048697306c028428381c60784234410b82160a0c69e846d1a3d0bee2138463086d09d60ad84410a8907f62a18441223e019a06cc66d0b6a35745ff8c9b1aee03646c340618a1601820fdc1e118f9076e0f583871ed50676014843e833703b4033413b83b623ca04ec9291ed6082404e80d381a604ec0de81c1167612845dc413b837212845c940d39a4a31bc5ac81d309422f5a04ec2091ed60ff407f86cd1252232c016869d0082067427e819b1a4a003c69081d30276143c5eb852f011e1f9c0bc817703f640fc3ed80d3013a34747878ef105ee433c26884b70a4e291a0fdc25d03f6342480a880b0db220747828ce683f7184c1368263103a34747d98cec833700b40fe81fb033606f46c781b91b5640546c1834b04ea09b41318d711ab60bec82f434b88ca0d2c6d342758082137c70a419d9ed61a7449488cb04ea06740de8dac84eb0ff446582090d4640547b5869d0082)) (q (ReplayFast.packedGroup 6 0x1b6c004837506b909d620986bb0c45029e2059055213242ac1e384670c6618d41508275022613fc2968285014e07ba13ac47d06be0d8c02b837f04fa08dc81290a2844b0a041e2405786be0d8c13e8441205d00261e381e902e241542058413213211f43a0800906be0d8c4e3827509820a9c271857d0f5a2ae40d24009800a0f1c0f381e902e241542059099035e11f43a0815509fa237411286db1642015c33985af190a357c64e8d7918020a4c004437581e618421b6c0e92139081646b820511750dae47d88d68243058c09043699cc215ba0e2c0130412378437b8e610d1e26d40e2811883d7004c0f58a2702f6220c653435393b22a0c54781f90b0a058c0ff820907960d4c1b48a570d022aac1f2817b195d0da654781f907960d4c0b185671d2a0fac14a836910621fb46b48a65209a1e0a1b4caab11123f5c264878286a70f2c4bb83f10a260d2e2c287a51f4e3c820f5c9d91bc241e454b8f9712ee08ec1ec81ea864b1bf47f18e611196001400983e30d921b520fcc18303f23f7449741f983f21aec49241f983061ae4495866b0696249c0fc83251246112c04e8928864b0d2c49384f506da24b435c892b03061ecc45386fd09ba24842628729108e3774192893120961af447e89131f4a265a192c3af030507e6453834b124e159c494418392660d4c499836d125a07e41a58e611d2a229c10482f91c9a3cf41b486c1124a17141928cd51a66060c5ce41f986d611f40fc436b86d60db4496864f0dea13f410488a712523a541a589270a8614f449789250e2215fc49982f9134639320fcc36d125a0dd4491867b03f10dd6494837906ea24921bcc36b1d2a2484494834b124e142c42585450d7224aa0fcc379124a0db449684e303f10de649483758a761b0422a41f986d63a54490836d125a229c494834b124e142c27a857f0a8a412c0b581f911f90dae498892906d60d321b6c36d12521c4c1b4436d8d1212ba1a5c34b0d6e12bc1a591c106a50d2e1b688f70af20d2c74a892086db47044988ff712510dae38683698d6e24ca1a9c9290d6e43221a5c033114d0c9649485870afe248c4938fbd069903de07b87bd06f10c6e35e86b918210c4e2d58928860723a455442fd93ce243c2cb86c113c10bce0198a5085db0f6c14186b485c7004c10342d18c561bb20d2c1a51af2357c9058c00852732746af836d1b1109fe13f82930dbe0a5433f82d31bfa0a4c8868cbb1eb63fd479886bd051e141a13fc293052a443433f82d304fe11fc30642a7a132102c2ec4293852a44341ba880e851f0d641cf4283852a44341ba894b052a44341ba878284d30554700848112a1062e7899120826706bc09081330302062a12ec083129d092631e8c808463265c489420587f222f20fcc3b9223107160e28e0083d7087466f41918af623540c88748835b0a2c1ea858502ce186412583b50e521a8441c887c8323064435b88d6832315ec08e88d480df1afc037411d8e1a232a019ce9f093e41a401981f90df204740348013032224a42d78ece832300cc0d686f9023a01a40c841c580f201ec0f5419183f2127c00989290b5e06420d6c49f00d2380403d8073106a1bd208ec49f20d2071401981f9035a04740e18ece83d7183443341ad820a0f2c01981ff1e4625ac53b864b013e15ac2438163035a1d7c25241c580d20fa2019c2050ae2127c2b58231013e07ac01981c520d201420e2c6f50c9e1be403482ed0026422c2828203109e07147d08b34838b047435e8ed713fa0dac2ae40338dea193c37c80691e2a3f7c3c38b35008207146fd87791c021e145aa813716b201e43058b5f06d61b4c11e8aaf00660e4c5ad87b106061fac29a8b5c838b01a43c38fdf166a1bd4327862d0df20bb4009855b038a080c4948a0d0d76046c5694231840a15c44b5420583d6081404f80690462092437c83cb21be09747ef8dfb0f0a31cc6868d3106d61b4c4ae86bd12e5097637a864f040a027c78a896d12e209744b985ef0e1e34dc892897684bb14144dc896b0e2625da124c0690026081404f809b001a01447ef885711f908c6118806900263c8c0bd4231840a027c0348013195a0d4c1924205893e07ac8348b6083d701a40098208830f199477f40698dea193c03488cb030e1bd432780690d6e1cda034c0690dea193c37c83e303d6080c102819304171af421042058dea193c0f586b7040715bc08bc9d7022d07ae37a864f0c5a3bd478a81eb0ade1afc36086090bd2155c7938db70b5616bc6da805f1a6d07ae35b80690dea193c31686f907c63bd4701820307e6155c0f542038e26295c4bb8a270926155c54141eb94fa28840728aa480d31bd432780690d7a065e361856e80d31bd4315870700d1061e48888d080d31bd432787370dea193c2b781eb0a7601a477a8197030e29445378aa50ae216246d641978dea193c37c83e3030e28847578aa4830f1bd4327856f1dea380c0c340698df20f8c77a8e031196000410481970cae422c03441eb83d61bd4327856f1dea380c54481879cd6061a0f5c5b10dea193c77a805283c706ec00641978dea18ac38386f50c9e065c37a864f1dea380c73541978ade1af410486f50c9e1be41f181db030e0a9c7bc8d230b5234920c3c6f907c61bd432e862f0c563bd485f8197030e1aec00081db8cae0ff20cbd0bf0df2) (ReplayFast.packedGroup 6 0x3e944b883d906960ac21bfc6b7032d0da61ec834a84ab15ec27441ed834a0d1c00986b711a506961a381a50026232c12a8347034a07b400988c70a560dfc46891c1210a11444648561118a164c35f87b484ab1b040f6c347034a004c36688ac802f197400b83e5052a15ec7fe41a59e46069446581a51d2a0da412a89290712058c0f683e514962a3c4b5856b090e1ecc04f864b1c3a153a0f6c1a507120d1c74a825503da05ec2b083099252292c5478a1d0756121c3d983088713069453b436984aa1b341b442e58412232c49490e505ca1ecc54742e5824204648288e3a84ab1b3417281a58d9a065c0d283970d9a0d1c1c491c111921b0c8a58347072e0e241048e610cf2470412a86cd0b0a1b0c1d08e4d0eee3cf41478cc2871306944684255872e1bf40c141a5872e1bf40c181a50b16163c2c2839704aa15e48d14255a10a0e247de86c114b106961cc81ff04120d1c1cb8d35034a15e41c941a583fe082436685790af60e6c1cf83e50d860e4412a86c302be0eec84586c11c9a2d8c04f81a4873f07fc10486c31cc20e8468781971ecd0e6e2bd86c3074212fc687439983fe08243668347072e159c2d48f230d860e421cbc6cd072e15846df439787361c441cc91ed04120e5c541439b88a61c441cc91ed04120d1c2a3816303d50e66366887883d70d4c0f543978af236ec69a849510b50e4e0bd80fd195d0e461d0882f1a1d0e2e2c88cae871345e453b4211891208421bfc6cd032d0dee0cb8aa086f32014461437794061b1c54d437583f207fc53b42ef944e1c2c51241978d121c540cb871b05dd0d9674a8a4a868b3a5446142ef8ade0b9608b88ca832f1c540cb84a70d12127c26184e8832f1a242b7819705ca275c0fc42e5832e1c5434484a314c20bbc36888d2832f065c53f8f230e29065e0cb859d0b2e18945544197832e1a245308a2302ce15bc54586c1203e29c436183f309ea280c1a2811b1f221d943ee8f7c832f065c3448a9b0d7e15ba0cbc689032e198c38a82e51caa3a548f9849d1406377c4208e3d0f4a234a172c9a71406173c38a82410d123e942cc83371aa244b46f58d7b1c622a5216dc6851efe0b6a170c1ef1ba23b9a0a3c06903d904b60968146854f004c8a542a186aa3d4410c429383823292147c28f17a606dc5f9428f836607346874281814a07bc453427f86ee3f0213bc1910af909d6203890884e71fd44d54269a0a239dc31b412982be104c20583f30026426484382370e7e441437c87410d1e158419b856f0d7600040058129164616ac2d784fd19fd04a639f868f1d461d046f086f9046e046427e85010d7217cc36f839b051e09444c38d7b1aea16f469f400b888647840058128846f08240098faf03be44a2116c7950f39089e0de8b32842b16bc65541a5834a1c6c48041a58ad6121c2c2854f0fe21f7c38d8a0110da25fa0cec1ff189505d61e9853e8007000c2af41739bc23e5c11b415b9092157c24d802a829b17b42af40ed835e082441f40c58ada2432059c06702ea1c9a053c741000e029a036c94714e500e676e80e71ca20532004c0ed0055001e87480191cc2031400480070d7e1b0c59081a51c9e43e401c80b312c6056c726819d0e9642c4036834d17a221c45e0821502e61b3c58e86670b620f9c63f421597a221c42d5817280db0cf403685550932086423d8502834b17d40ad86c321d2006473080c5000e258c0ce90b10afa16c449487ad1275067606286c312c6056c87480191cc2001c1e386350ad202944948fb70b61056e36180090bea3f1461e4153846e1fe2062c6c10189051657c8aef162d04b61728be705c22fba076c19d20c903163a080a79fae0026004839d022a0d7a004c007130a002202bcf8f14ce160c53a40098d760f5c73080070d6e0024079849712720f041e391ff02a615542be40098d6e0f5c00380090732015c1038f2f02a60b7413f80a706b20e6400386d90a0e45340ce84770782350c26b83652339029e00386b702a60e6479782dd04fe1c8473083630b9214dc48c85010db2029c4a680c50b56037a062c93512ed029e055817307be2c745148bc10c76258469540578d6e0f5c7308007210e015c1b1857d11ea054a02bd08700121adc1eb8e61000e0d6402b91eb00cd015e078857d02a5002635b83d71cc2001c1af835d001203c407680e702a609fc02b90870af9015e02b85011d65015e35e8e09046e08544d7881c8013001c0b586de800f002402b835f06c6056c1bf827d000e029c7cf86dd229a1f5c1e0836506221adc21240a788fa015c1af815b06c609f403380ed01e2001c00485450a461b04730812d161e051202bc155014e015c46e86c10189032e13b827306b9031627e8622814f089411640578d7a1b6c1ae87d70dae1adc02b8155001245348ab83c701fe0d942128311011e24640658007044e13fc4df4057a1520f0478186db0dae0d741ba914c8013002485483c10786031431a817100ae055427f842f0a3e407436b8eb3229a1b6c134405780120f04319881d215211f41af836302b60dfc13e8067000e08dc078902516da1512004d09908fa104c2059055014e05c40f4800906be0d8c02b837f054e03b427184e71cc215f43d68fe911c20692004c0a7077e11f40aa80090ca60ee483d82d9045e066a004c0a709fa0efc84c827511ba)))) (q (q (q (ReplayFast.packedGroup 6 0x8c41048f23006608144ea8e61079602d435e81c484eb09d400b803312b509d63a0801712d6005c7918969002e09d44b980170d6e25da13ac143002e09d44af80e10bd509d600b8972828709d40a188c70d82235a13ac8cb0286231c35d84b2840b3c8c01989cc83f71c4c54141439e46232401988b902860fcc465801700d244a42b088bd03f61afc46786b711a614ac4b288c501761b0c13a88a683f700cc45c814307e644a446588d7040a1af42594191802e39a20a1cf231192050c0c8828903f6232a144c289006622e446587f70e5239d411088d71cc20f2c1f186c3117a0a5c45d4289802e22cc01988b905160a2445e88b707c63c0a0c8c8d106fe42fa0a1c8cb02860644110872903f73bb41a241ed83f6247a0c8cf231191050e79188c90286235c0af803311723ebc00b88b309ea232c3728f23117a03f405d841b0832231445b88bb091206442b082f10fe61fdc70f8e75119a3ae432a897a832300cc03488b88287232c79181ed0286235c27a88cb0afe15343fb8e750fe6005c45e88b30516278c1d988bb0796106420b8e61114e22dc46886690c7e143475188c28287064445b8143006622e43a088d08323104446b41438d1213d4465857f0a9a1fcc00b82df05aa0cdc0a190bf002e1a2416f833705aa19a428580bb081a229c01988b9117622cc1f18963023618fc1448ea31616364446141439af206441bc4017828644140098fa50462082400b8f23006627341a589cb0afe0e4a139cf2302f609ca1b4c5870b022b62139c0fd1955005e36080168287441413940178d7622b488280130462082479186bb0d921b142b78143105e152c22c91f30ace167441f81c51a6a05ec692857b07ca0dc400b4143874208c41048f231a1e1a9c33d814307ca3cac1b480171c820dc62128deb1101050e1d08421028634221b4c29507e90d4e791817b0d4e03f4667434b8066273a184c58713010c0e389910512e10bfe3da88c685e7163c45442af958e253213ac3f71175050e019814284e700cc45c423f84ea09ca0a1c14305fd08f62f888ca846300cc7c6421d86e229d20a1c14303b107ae4cb8e050461076601989d8838b101401989bc8357378444640d991c6107c0d440d781b216bc2d580d6830706a447180c7030627920d4cd271a4a16d46d5418380f216fa0a1c3ff1381048627b8a82820b1eec08d858b02c207fc0ec409d8d7a3f5a02ac34307fe0ec2019c1a5068e060c0198a8b1552234c00981f9041207fc2c881971542015453086711e4629fc1c98163091235a43f98729108e08846ef83f30606280c1bb867d053608fc3648a7080ab0694019818315162aa44698347002607e41048197154216440ff84dd14a63c8c53f83931f4a0da44b9403380663c542bc805500663c542b08de1068e0274009820903f2060c1a9817b01fa04140ff838a820b0d1c0098a771d2a0c2202ac09d068e0414090803300aa004c0fc8a7702c616747d2896b1e2a158432a82091d2a1aec525801f0f4e121c04f864b169e1fcc80d87cf1ede1f02090c105013a00cc7d280551bc20f2c1a3801303f21c4c74a812114a229f41a589708243004c35d81f90b2207fc7d282090d7218042e48eb3024229ec4818e170ba1041601985791e29015678a8de1068e004c0c1810480670d1c04e8013030600cc8428e6100aa04162bc835280ab0d1c04e801303f204142c880551f4a00cc73083cb0d72193c8e08e95024229e44b491f914f62924335809f0d7a27ec6ef88451d621f3c3c485c11c6a0abc2f28a5b06323b0a090c1f90b2207fc7d28e6107961ae4090834b0f4a25bc394866b108e050c2f5412183f23a548e08e610796082435e89f5080a02d2082c0330d7242141a3809d002607e40c18a8f150e19ac2bc8e95136a29dc1c88a4a80ab00cc73083cb0d7242141a3809d002607e40c18055151e2a1c50e866b1dfe15e453b405583060d1c04e8013006639841f483cb210a07e40ff8055144e164410491c1072501561a3801303f207fc0c180550ac20d0c0b08f4103521eec08287610356026c09084230cfa17ec19587771359048610485f70af205ea02ac3f312a61922019c347013a004c0fc818300662a94544812100aa3e947cc8a2101ca15e453e4055813a0d1c009820900662a247bc8a9303f2060c552859112e20874672823d0d7a1aec03c8a0100aa29ba090cef505e500ce1a3809d002608240fc818300661be40f58579136a07140908a7683d700cc1a3809d002608240fc818303fe3e54389801303f2227c0f5436b8b46162c2c88a7480670d1c04e801303f2060c74a836b151e292c33280330af229dc2ce83918f4a1ca44238ddf07131af44fe436b9d2a0dac3898a5686d7004c01985790e260d4a04ec183013a470439b409d8d763a5446188cb03da0274462818311ae23243718347118e3e0427a87f10e52088438983f311a20e241b580c71d02246c35e85c9117610d4466436b8d7a0daa1c4c6bd103d07b62b08ef51e4d0276464818311ae027435d88c6813b19c426188cb013a1ae43da41838d6e0e240f686fd034a0d1c5458a7f11a6004c2148183041205ec0ce438983da0d1c2b941ed8d6e07b40d291c106f507b60f682090dfa060c0d283890d6e29fc46981631cc2393479e819d15150e2637e81ed03060dfc4688a8914fa) (ReplayFast.packedGroup 6 0xee00d80171e46110c01d908880c3065c019801b002e1adc030896b060625da030c1970d6e0b7c36681af0036050c00b83d3063a13a426180c706e6382444780c10e861f9403085b50e2624745ab40618286018400040818036288450e81970e261adc513405f828605941458a7513621fdc73a88030d7a281a021c0170286010c0fc81ff12d6006c544915d1e460dd4345877106c9010e00d81431e4603f40198b410086017c1548ca106b60d540288c0f0312158409f826d03f202041018197033a29f2040c1f9079600cc1a3801b1e461ba436686bb072a1ec4406808114fa288438e8a6f07fe05f2040c6bb0d9a07e41e580810e261adc04840819e461ba450e871f030e29da02fc0171e4603f44b58143002e3c8c0fc819d12d1010e00b81431e4603f46538b41055600fc38084fd04e6320c4b540338286005c791801304620824040803308de0fa402f40338066006c2b781430066006c021811680671adc01940818066050c00986b7022e3c8c0bd801b0087010c1bd405f81fa329a019c01b006607644e987130695010e0d2814300260824118801b002e3c8c72a833722d6340c38d82fc8037010c0a1801b0d9a017c3a090850ac2004c36186c1022e06944e589bd040a21940fc405f80be020474a821a8103010c842808109720be2040c04300361b340a1908500be1b0408b864f016a02bc0ff81f90102038458a90a509fa07bc0739053010e024c29040e18086006c3668143022e02bc0ff81f90102017c84286790c9e005c7918801224e4144151852109563b92057c05f016a010c00d8143210a005c73083e90cf2193c79180af0102038458a8801224e414415185211d2a3b92070c35709fa343c3698d32816b006c366814300861b0408b80b50b0215fc52c40b580361b340a180430d82045c79191a514cd02be00d86cd0286010c36081171e4607e41c9858b0b0a299a02fc01b0d9a050c0218117002e3c8c05d820902f6137443181f9085207fc5a08caf00361b340a180430d82045c00b8f230b16161410f404380be010c057405f815e1b8c3278143002e3c8c05a8375046207e43d981ff12d6017c0bd83e31d461e7c52582e5013e192c24386610cfa2c241d189a080bf005c0a180b503f207fc4b580af1e460dd40b187b300be1cb41d585610af646b452587c9013e192c86b40b5815e006c38881f9015e017c0a180171e460d2c53b896b0f6603b41c983e31d46422c3df8a4a815f02bc00d86c906a102be057874103b102be547801b0286005c791897706a22a0c513805714ea05d43ee851909261b1c52b84dd043902460a18f230efe47b40bd87e3195d017e048805f0286005c79189771506124c289409180be00dc513405f8412010e00d8711064900de11b81428037010c0708aa90086193c05a874100d2005c33c8e4d00be00dc00d80bb0836042c079833500fa15ec8ce403780be010c05a86bf0d821d0400b80370bca006c05d8f231516024453f8a9b14e20844530409186d22b2c2bf8ac2810f005c05d8143045a42940f780911181006e54581431e4608240bd801b1906085466a405f808602d472686c10cf21d0403480171e46017c087857b08fa43ac6a680bb02f61ddc05281f880871adc05a820b0d7642142b086b901c23c8c14480430a522a0c54f8a6512ca29d2021c0b51cc2082c35d804307c60f2c35c80e10c9e1af4043816b0d361b7c33e838d153e289c503886b1355021e05a839d0dbe17941058f230d760a2455c86b901c22a0c54f8a65043a02ba021c0b504160714842864f002e010c043839d218603d408584ab0dbe0adc76a814f03e9021e07286bd1cc20f8c842816b041a16fc7ff8f230efa021c255847708fa3b942ba844e808702d410580e50d7a39841f190850c9e107c17a832d024212ac02183570f95048605a820b01ca39841f186bd083e193c17a908500f6042c04340f5802e03d2072c01702420394861420b8d7202d473083e304161adc84286bd04ea193c35d857b01c23c8c2718ab9052e107c7bb85e514ca2a0c54f821d23b6174a14bc07708ba3c8c55c821d1b4d09d6039807707e6238c33e832f106d082e35b81c59e46050c05a8e6107c605ec10480e10fc609d4353873281c302d437e81c51cc20f8c070820b04eb138c00b82751cc20f8c105c20b1cc20f8c35e81eb06a50a2600b82758242137407a41218c9e138433d90850882019c0b586df0d3613f486a40e58c9e005c07284e1065e1e3c76140f5873a03d2072c39d01ca03d62a181150dbe170c28340e58af64212070c1c50d723c8c0708a7b14ee02d473083e314361bf413a81430d761af402b812113f63f846ee40e1816a071473083e3210a15840a180e101ea137435d800501ca088450a8a190e523baa07ace6107c61ae435d8143000a039450f8a17056a2862070c0b5038a39841f186b9210a1bf413a8143002e0fcc35e80f51216160c0708a1f052e285c144857b142a41a404f884b143216d429d8b9c852f1af435c84e10b4e0cbc1ce854302161b7a144c275038a02d40a186bd1cc20f8c37e890b01c2160c84280170af62854834809f04362d8a070c6b9210a050c07089ff0cd61dc42bd89f4838b1bf405a827502863c8c5458a7f1b7e1d0451184930af6294a05ac143002607e405a80330a62076205ac1430026)) (q (ReplayFast.packedGroup 6 0x2c1a6405f87c2029a02cc6511ca2124433e829b1bee46bc02984dd002a016420784110bfe1a9c005840f0536082402f9079078e029c7c3802b020207e41ed8bd080bf082479e83290502232c4dd85b080b3002c14d867d09ce194472884911bee13741e48f0300b2228c0358ee300be02f482388f51d020c5c10987a880bf002c3288e5100a619f414d8df70922139400a83c91e060164451806b09ce017c34d830f021a27a413c874704260fc42e6860f08820454608405f80161374273867d0ca20a6c1e4805309ca3c0c6fb8e510922005402c88a300d6017c833832b065e3c7c1f8828706b60d540ae800b03fa3f5a02fc00b053619f474081f510320c5c40b83f10c8a0cbc1278149182101660bc80ff0a11014e00586c3013901260058abf240a159447540438016224a01dc75516cd00ce005806f1295007e0058fd6803742ac00d80331cc6082435e8e5b0d7607e400f803b00163b1c0fc836b0412396c02181ff162a292c53489fd12d631f44a24043823a235a01dd0ab0d76006c72d86b90066398c1048f2d03f2007c1b5829b07921b346e089831a5e00ec63e8b1505fd00ee16f80a5045631d4183815b19e6083c10c824306aa01c2019c6b90d7a1aec01984250e9d00ce0058e5b000a370401180330e1a10f45314033927a29d452b803314c900de2c683088067281c54f84850cea0dba00dc00b0d7642ac2b082770afa006c84780050d7a00cc005878309ba3ab45324033802e176c00580330c4e002c1a48729107200dc5558a9712ee1ac48e6403780161c341a082208067002c539870d14e9006e005857d04ee1aec10480170ac213740fc801b02c6067452e8a69151e0eac277401b80162a043758a76802f1e0c005c03300163ebc02480430066002c0a183e30252005c21286bd00a5005e005803307c6050c02480170252010c74a879f006e3c8c01d877f134638ec02986b90066002c74a801b0e7e13a4315808f0e5e11c481340538086017a01dc00b006610241f181431e46012400b812920f20efc35d91a90dee00ec0a9862b1c76089406587fc809300cc894800a808700cc00583e32286002c01983e31e460f04209907920de3a5400d80171bc21adc3ae8152807700cc00583e306be0d8c13e8172806f00dc005c01b0076005c20a820916e202ec2b7803b028600cc35e8209002e006c20a8b71017603c435d80bd0d72001447a8c110092002c1f980690ac2014c32d8f191e46010c3898057010e0202021c03b0036014c20a8b710916082482a80330d7a005c05d80f10d7602f435c800511ea1b7c60880490016107c6ed844907e6179479186151532010c4138e2d1bb9002e0a1803b0412001400b803300d223c42b0801b082a2dc405d88f5207a0cfc79189e511c632d45b991450015012600b803b01e202f4104801b082a2dc405d903d158a41540d7833f03be06ec18687d88077005c791803b02f601240a380bb00b10126019806900ce00ec02484fd00c23c8c4008033002e02440d5835c81230184024803b01fe3c8c03386bb0d72140437b86bd1bc23a8c0bf808f17c61584057880102be006c00b86d90e8a241c73582d111c6107c0058d6b1a7602a45ba89611ae5019e01d804909fa0184019801b0de640541ad86df0d7215ec28085cd0be5012601d8017009215ec8454049816a0124057814301220462024c0611e4600ec40080330036005c379804908fa1b6c36b83611d2a13ec279807520c9016600d82548093018401986bd016a02bc791803b0d2a20040bd801b002e01240f481e704d6050403380590dbe0d544838797181a02fc8b18d38817f006c0a18f23157213a422f80c080cf1ae40304059821600ec0248f2302f6079c0f480610d7a3c8c01d880123ea02bc0bd81af0db2035a024c03b1e46050c3798067224e04040a0905100c202d435c80330d7a02bc34a880102f6006c00b81a90f36238c35480c7085a039c55c84e900b213c42ea8049093e12c412b847f0b6a11e483280be80cf018435e80b5015e3c8c01d817b003606a447180e10d0e1b7c593805908fe16fc073806681c302d403086b900661af405781431e4600ec400817b0036005c1ce86d90aa20d543cb8feb028216fc0c1842d157213a42ea80c18092127c25885b508f202fe673885d1a5d02d635d8060815f01840a18f23007602bc0bd4061803601842b740919e46015a030c01700363c8c01d817b01763a54274405f803615ba01dc01b00760644075403b80c2065c35b806101221c4c01980690076050c00b8f231506289c0b2805e812300cc034803b0286005c791896b143a29dc159857b1495010e01980690ac2010c00d81431e461af435b8a1314fa28f430a80bf15d5018601980690076006c0a180171e464514544805f994616d465b88f109fa0c7a021c01b0286005c51083d312e100ee01d801710c100ee021808100763c8c030819700be024453b86b703f502460a18197012202be35d80008123050c0b28c8280bf065c1e5803300d215840a18f2300be0a7435e804d0d6e1aec002805703e21c4c1f98087950629d405f8a0680bf065c1e580171e46066461580050e2625dc02f8a8280c3006c0a180171e4625c453e8493056100ee01980690036050c00b8f23007e378437b8ea30c5e13f4091803b00c225c453e849314a1) (ReplayFast.packedGroup 6 0x2d2053c0a7016905360a680b4807300e405a42d58c0602d2168d10f01690b2e2fd80b4856f256405a4019803202d20c8c19101690ad617c80b48567254c05a42b191b602d2157c4d701690ab619e80b4842f085c05a42ab89f202d2154c4c701690a8e8b380b4853b1dbc05a4297903202d2146d10d01690a2e26080b482a7054c05a4289906602d2143ce430169041e08380b48507446405a4281877202d213ed157016909e68c880b484ef453405a4273a23a02d20b5c16b016909b68ce80b484af460405a4255a0e602d2128d04d0169093e81280b4849b176c05a42438efa02d2120ceb3016908fe74080b4846f393405a42318d3202d2116c6970169089e34980b4844b1a4405a42238cfa02d2110c67b0169087e33c80b4843b194c05a42198ca202d210ac64d0169084630380b4841f1a24279420b866602d2102c32b0169080e27380b4839b138c05a41bf89c202d20d9c4dd016906ae19880b4830f0cb405a417989ca02d2011c1790d6e008a0bcc0e1000e061a05ac1ab0169059e0b3817883630f2c0d841a7974a18a2023c1d5008d02063d08080831f187c7c640f7835e03da0c2c4dd035505e630c83b30c361a7a0bbc86f084105d61f9830c823b00cc835410582c615b42ce87ee81bf041442c40b5a39e02d2060c0df01822fdc0df8d8e81bf34445ea81d71a31016e1ae80df04a216b402d8b2b0b6503060e1911a817f02841a78195136d01be03780c10e2602fa037c70b0e322b9a005c00b0d6e07e435e823e801701bc35b86bd03d60a6c1e48a8f03f2082446b8a070d76002c53a40ed80d64642037c1f9080a01bc1c486fd003d01be386871100de07e438684050d7a03b208dc0111975005e25081b5002e00fa054c01718fa0c540da81f8802f0c541e584a1002e1c0404780ff02f23b742ab4017879602a40478e3b0aaa03fc0bb80e72162246472a829b0f8a12dc1c08f03003e005c433802081530c541e58c7d094213f4091811b031e0614054831316c5046e76e83150796128427e8123034a320c25b892903da000a085d00f050503ae3618f5281cb11ac0858d1a81c330fc00f406580ca28e2067c2af1591016e067835905a633e40a7850100b6001c36c801e819f33e41ac82d316a6336c15681a71a021bbc070405b8b96016a065c2c506c103267d88bb7230502ee2c58e48817302e46568bdb039a34d205ccbcd1f7102c605888d7023a033a058c6b711a6232c38b80ce80c334440d78bf5191206cc7378cc4804b0b6c7fa40218776029c700400b8b1607fc44240078d6e05d472686b700162a2c003817501761b0c35f86c10822104c4948021125226844fe8a87048202e452e84e309ba292c49489fd023625ac33c84e100c202c4012406181ca24a48528d551ea6141c6e084310a3a29da012cb37013e232a010c6c30d7e1adc3608f5104b60964010802500ea01e41118f4f099e032449b400b8d6e05d433c80bb0d861afc36080910822104c030800b04b644b412c8de7040600a4010918100fa01d422d80c909b213aa003c091000e1adc0ba867912b202ec36186bf0d821044209820300c2002e2c5800b14062a6c4d3811b048231ec4e18f531051002e2c587170a5603b406580eb0016090463d8f531ab9001e35b817501761b0c35f86c11516001449480910822268407289fd150e02e437086ab0b7229743418e4b149629dc8cb84f50b2e1fc442f873b139e0f2c00340bb8d8202ec5344203a25a379c8ab40bb8d6e1b0428a86c1017507f633e8653052218842fd40b9848219bc05c41d392fa42a207aca4b01ea1c3452b41ad8aca06b20cdd05705a644fc88c847f0335011e0e9804683f706bc0138c7d0371076e35d81d98d82007a0e7c421232210920e2c4e10f2106d60e48301199501b6010802510e9002e005806c8363002c1764065801601920d5c00b129506960058fb6833b002c48b4199801620420c8c00b1291061e0058812803b002c00e418380160f6a0bec00b0d69008e005802282eb002c4074173801623e20b2c00b1141057e005851a82bb002c20141538016479a0a7c00b15b5052600585e0828f002c7ce414380161eb20a0c00b11b104a60058876824f002c88041218016413a08bc00b115d04360058ec681fb002c1f640f9801625d207ac00b14a903b60058a0481d7002c4d440e580162a32070c00b1169033e00588d48197002c54e40c180162b9205fc00b15d902ee0058a72816b002c55140af80160fc2056c00b07dd02a685980a9036e089a054cb3f03622d3a04ec00b07d5021621c8176800702740e381af015a000c36186c112c5000e00581cb035e12840018991013a02b41e18347038e31f401f80a91a4a333c62780f90e9a1cf404282a515b5000e0e581af0942071c63e803f015e000c6e08872815306bc41588d6813b027405481c3039e329a054cd11036e3312001c0af039606bc25081c718fa00fc4558773016a02ec00180a903b502ee3ff85a111c9000e093855f049a000a05ac28d01a102be36181cb035e407c3838685019e01cc41e40ad839606bc25081c718fa00fc005899b07b63efc45e40a9835e0bca04ecd8f199606d468c409180161adc726880e8117002c2be408780160bbc5104081801602b4165808b182901be0058aa680d3206c77d81c680cf072c64b85de80c3))) (q (q (ReplayFast.packedGroup 6 0x36ac07d80491b4e0174288875301ee1f0c62782fb0a023682024c0e31e3a08340a88506806301246678dad007600c40fc81f701c602c40c6843f189d012602486c1003e1aec024c091006207e403e85590092001203ec03b006207e40fb81e3016101260cf80490b120592018c1af002f00c400b8c7d0136141428384b1011500c6104801718fa026c0fc89bb00fa02c407583870efe00c40e54017815a08240fc809b0152029401d80b1002e03f432f81ec815b001c090809b03f2082405480a5007608640f640a98116050c601409b8abe125476e809a81430d842a485068137123c42181f9040e02940588c7d091e210c103862d0c6a18c43108b1503b604c436180ce808f04f409a8c6e805b00b40238bb9038231ba042c085037101c604d80bf052a027405b809b01be0e8403880b903f2028405480ad218a2fc2056c1d703862f4a054c13b0791028612481d703aa2ed2038c09b013a0e8406f80ad1fbe03040fc80a9062a028403840a9818207e404d80ad1fbe02741d080df20e2054417180a88183026c05fc0130151024e04984cd20a502b6054809b013a0e8406f80b7002607e410480bf022e028423a80ad20e102fe0fc818909420a3c1498bc6816f026c0548013041202da05cc197007102de04d80a9013a0e8406f801303f2343c086818f03fe0f746be80b71b06045c0388cc31fbe060462140b793fa100420289a11caa47ca056ce6f0fa223ba054c007115902861dd84a102150276361801e81370f840cb80a68073087401c40878e1a03e2042c84d03a101f636489ba80cf0efc1c0403b838e07c40fc403189422c52001c1990412000a00ec1f900ce177c080809b01a5000e00e809d0332000c058817d03f203048b980db094203fc384401d813a066400180b103f205f400e867709422f4200ec127003900960fc8095060a3bbc5e8401d803a027405881990006021408c817d177a07e401285e717a206f401d80310c5e18cc182818a8077403c0be8cf916ae037411a827f0b66337c321825f00761adc1d483a1082e3c3a01dc42308420b7c1b383210f0221a2018c003016205f404e819902f602140fc802517a2403c08c85e7037a33e45ab80dd184a04d400e8fe90aaa15845de84750062108c21087fb05be0d9c31b821504760284191403187e60b6c35b8639042a037c11d84170b660522012c003033202c404e808501b63bbc095809508ea009401886b7070e037a018c42308420e0c05a4025816202740018095033205ec7f4855504850076001819902f602c404e80851fd21554863803b0202004403e801d043a0b6c63c401d81620214001803b020201f404e8fe9004a34f400e40258332000c8638101002205ec2aa865f18f209a40798024803b0074058809d010a05f40cc8003177a00ec080807d0bba190c09580db02f63fa42aa8119218e07e401882c905ea0c9a018c1a116ae035423a8c25027e0a9405f8cdf086600c423080e5088e344a03ec1990006431c008817b016202747f48555177a046c14680a900fa01d4107403b833202c404e817d03f22f44043809d000602c40be819902f602140fc8bd1201e3fd47f48555177a02b401d90b0815b01f403a8ef11e1e11b41074085816205f404e8199000607e47ef80ff010902a67fa82d30cb208e2043c21d03d901960e08bab032a2c6a02acb51181500b602381c303ae2ec2001c02d0006021c0ce819903f202a404e805500ca06d40458fdf032e12f480186b70efd02a60168003010e02c40cc81f90152015405682c3016e050c81080b8816f02a40fc82a903661a9c39640a98972022a043c02d0162021c04e803e810f06640168fdf033a07e4043809d0391021e04e8065805a067400e8d1880ab00b40ce80b1033207e43808b1f1fbe1284064402d8332082200ec0b1033207e40ff802d0219000e058819903f2396c6e0809d0006007405b84a1186a02a40d88270803b02c40cc81f90266015411e858f003901560fc81331e9606dc132402d943a01940168a77143a0664058823d139e2a3c0fc816100aa39d441d91ab010603d2032c19903f200b405889cf01220fcc0b083cf1cea20ec8d582e6805b02c40cc81f9005a0194360823d010e166c2cb8ac113be28bc35986b7203e065c1f981b3208a291c73a883b05dd021e032823d0332151c0bd80b103f2058c04e8cca80cb02c40cc81f903fe05f40cc854702f607e40588163013a0824653402d805a1c34058819903f200b40828a1c805b00b438c806522462a2a032c19903f200b42a3817b010e1c640b3402d805a019401689c5016205cc0cc81f902c628e42c28681142a15b41268a3b111220c43f680c5036628aa016c9d9016205cc2b6819903f2058c359802d0b0a186479a83cd049500b601681990a8e05ec0fc8167875606640fc80b102e615b42a381670d76175a016c199016205cc3b186b30686151c0bd856d03f2058c54585851eaa06b41238cd7005a262c55e84ab04a9066600980b081bf007c1538459000e06642a586ad0d82272438b8a2307ee037c8a542ef8c8e46d205ac6ff0169021e344808681c3038405a40ed81da02d2012c689004907160e280b48337066c05a41fd83fa02d20e7c1cf0169008601080b480bf017c05a405980b202d2176cec3016909d613a80b485cb158c05a42db8a42) (ReplayFast.packedGroup 6 0xd601a801b002a082400981d3007e04a4008801b002a082400981d3002e0034029841f11c6313201fc01b002a0064093803b8512086a01ac01b002a082400981d3207a105400b8127043a014c01a836d2042052c10f8616802f006c00a800d0412105481e801303a6005c01a809302ae0d7a00bc0150412004c00d81270076088c00c8205043a0b5c00b8229041a018c0a5822a8077005410480130032049c111801b040a105412a821d001a0db416b82330856005c012ced50a0d005e07880158076009400b8013024e006c10e8019001a005401f82d700a22c54114808b02b60a240818125009324f4000403f80360054093821d0032188401d801b002e004c85581270c62088c0d2803e802b00ec00d8017002642ac00c812700a6094400a82230bf2013200ac019001a012400a80508093049c00c82aa8077006c00b801321560042012c01b002e004c855800d024e082c102803b004a087c024808b04e60142024c1270036087400b80132156081401d86b7043e06ac00681851dce0b840f98fc701960b1a01fc00d00a6238c20f86ae8077006c006812700a60a8c02688e30102047a00dc00d007e00ec0248017002603f435b804b00360142025d0550076005c009803f01fa1adc006801b0a09012600b8049001a0b348344049807e00ec0368012807700ec01fc00d007e0124006804500961adc00c83c7013a049c111804b00920064006805306be47c405e86b901c640ec188404b809200340298c3c807f2c7c478803e8093004c00b4019801a18cc024804b00322f6401f4019809602bc025863317b2012400c800d00a2012c036c06d01f9012e02480190c6a18cc0068127056e095402582c3057601440268025011609dc10184b10a0e084403f404d801a014c20f88e30bed012e09386350c660adc00180490032003401f82bd058202341ce819a8093003400b80130092012c042804c80970124006804a8093006400b8013001a012400680170026026c026409d801a014c20f814f0e45026e8f8835e810b47c47ae404d824e0b941af404b824e18d431982b700060b3c15d82e506c1012607e8633024e0a7c14d903d025e093c17290e0807703f409380e1002d006600f80070065003600b88f5001a004c00c8357024e014c02586b70d76006c879804d00760a2c20f808b1ba20122025c127013900660938019004a007c00c855f093618c43168083002604546e08127004a23d400684fd068e014c36686bb0d72006c8798dbd009a07bc01d813700960b840b580cd060e0ac404284eb04c2053c1748123090611843f48532809b07bc01d80c3083d0066009800d0226022c47a812700a6006402686bb003643cc22781ef083e0c2c18282aa809b007c00cc013001a022c0938018801b0034900804c801b014c0ed90f3001a07bc00b400d809a40840068e5b02b90136093804d002e004c04d80198032004635b8010813723d4093804d0366076c8408d62809b005c47a809b0142014c02681ee8143014c0f781d921e502160938084813b029c019409b801a15640a14093a07a105401a8151012101b6003801a808b03a40224029805201b2048c109028d0026109800880bb054c55c40499b820532019c01f0023065c012809d00061b0402e800500660244008804901360d7a024c033032e1b0410f80250006429446e85b10a02022c7e78115043205e42558203224e18dc05982e104ed00460488197004a0174019823708361b0435f800301fa087404980a1214a01240518735032e0874360802511ba16c4280808b1f9e12341e884ab0022090a050c36101371ce482c83a70b6209bc2754093832e087c1178233059e0b147ed827c8123065c012805d046e106c35f821f000643c420a903d11ea0d8461e80fd1bf208cc307828280fb01f40a74085a11e0642034c1f9005a048413c81b300d1007605881eb084200742508be080fb095420f40559d9e070c0ea805480f707e45e880758d760cea038c223040a05dc11f406f843a0a440fe8205056607b405a84210fae01c202ec17b002d01265f1811c806305ac36f402d805a0212012c6b70d82020c0128033070a0094019808310861b0401280b1046e00cc20d80830062157c15a821b000a024c0f790a50f3900c611b80250d8200140188007000600cc20d81af01061afc35b86c31aaa15540f481df05ba0124037805d1b922c8410b82d1028101be68f904918e208b42e382b906ba0aec0a0405d80ba0e9c06b405d89d6416406b404988ee13ac03a80f320b2096406b40318ab2077c2d84025846e1b0400386c3043e00c40128131009215642ab85050c5a03fc8904049883a07e40018941002e08242aa82550282053c5e891731bfe0abc7e740258062001c3618237083a020c03d80490006250400b8209022a15542838255088e05040a78215004a0b6a024c07300f6020c6e584ea806308dc04186c1000e1adc10f810f0e7240740aa80311b9643aa018c003002e0d7c1b08555059e0502015c0310076012400b81a501161d9c24d8499000608ac015805d00f6055c0a880a080bb00c4024808b002e07dc01d80e31b821b2c395814c8093005c04181f703b6001402484d103b606cc02e85ab1922368c28b806e80bb076c64a8dab1b4e1444037404983ee06bc24f81db006200ec55c8c95199e)) (q (ReplayFast.packedGroup 6 0x3400180a707760ef40b4805321863fac2df917f21f606fc89e838f048500160048001024e001c002800d014e0ef40b89019002a1ae4007849f0ae2022c02b8e53002100560018001024e00340b882971c5e030c00a808b21d616c200ac1270446000415584a900b1003e00480030002049c053800d07760ef40b8816d00a60054045800f05560a8408382251d5216fa00ac001024e001c0028003001a014c2d88c5b1d3a0ce40d980f48023021c4bb400f800200340b88127000e0ef41288ab9043205a40b6805301da01ac13d802304b6401c87b845d20c604b2004c0030016001c0004003801a47fc07880bd001a049c0048231044e08b482880030411002647a8001001a049c02981bb041208dc14e801303a605c42fe8023208604b40d381450346007c39286bb00b9000e07788f50002003400981d302d207741af87a306c243541de8009062d0006000800d000609745f140038002003c47a8002801f00540008083002e00cc09384fd0a82155c31686310dae09b2001c011003a00cc0c9800d000203fc00185bb0b61000e09380330002003407f800f002a155c28082410106005c008801d02de000c02986bb01b23fac1588191029e006c0b584eb0dbe11c4405828505d20a6402182430031006e00181270002014c00880d90562053c0c88223001a003c00a80ff00661aec7f586b90aae14041208017003a05bc03b80e701e6117414282e90532010c15683110dbe26cc00cc0ab00b600da00bc003002a00040078dcb09fa00cc09381cd02d6071436f4015801a000407f8033024e05fc04786bb002a08840df86b91b85005600b8129001a000407f817f012e049c04a82ad002a003c02980330d763fac47a8011003a113c20f807d03222e1a00bc00d001e014c019800101fe05fc04b8127012a0ab435d8feb048623d40088203002e095a00ac0010066000c09384fd01160a2c36f4001802a0044000801d0066000c0068127038a0a2c4a7821b0032046435d80488033000c09380fd06aa0b2a00ac011000200740078033000600340938053083e0714145833904361aec2df40018002000c00c80fd06bd000601981270036003c00080e70061000600e801b004200540008025001a003c0298feb03e90096012800d001e014c00a8feb035e07a406b402580660c6c0014021801e416a00dd0550036051c00e8033003614ec006800f00a6057c07e81270042009404c855504aa107c27d85770b7e080421740258066007400d853b00420034007805301fa049c02e85410d720a04012826b03d2088c2a982ca804b003c001812700a6009c13a85a506c1008600e8033003614ec000815f1d9e044402b401d8412002a00dc35f0005003e0198003073a003c07e835f022a000a007c033001e000c1ce81150033032c1af400f802200cc35c80330a86003c005812700f200340298015000200640f281e705aa036200cc03300060e7444d40178016049c02982230442167a00ac6bb0065003e0198003073a0034029813b23fe05640a881bb0412304435d803300060e740d786b702ea1f5417585ab0001002e029800b0842002c006800f01fe45cc0298f6b005a07e2007c00b00a6108400a800b001a05ec0fc812700a600b4250801b0aaa005c00780330cae1aec36c802717c2033c07e801d043a0bb2007c017001a002c0bd81f9002a00b4250801b0aaa000c0ff802f0032034c5f08c2718de0d540208ce1003a011c68e80dd04ce003a00ec00d024e3bcc82f82f7050e03f2007c00f001a128409383191606091416f90b08033002c02981ea802f0034005817b03f2005401684a100361554001808f024e0d7c1b080fd04aa0afc14480d0802b00340058bbd03f2049c0298e9901b639bc786833b0cee00f403c850b002a005c07e81eb00e207ec129806519da3484684800f16b22f5c1318fe50fce06a4297401780a6002c2104015801a002c029801c8017049c029800b002a007c093800d00160eec053818300a601ec093800d00160eec76e8053039e12840fc801702321aec1b54017824e003476e802100e6019c433400b83f2049c029801f00323dac35d802d0072002c00b401983f2006400f800d024e014c01280af007201d401640258032007c795800d03f2014c0c1800b17c202242508ded00e6018200dc0551d990066854801f00161aec00bc1f9001a014c19d802d01a6005c76e8068802f0034029833b03f203d404f895d12d602ec4b3401580de1092006c00d002a00d400b843b01e2009200bc03b006a006c00a82090026074c00b8127043a00640298029083e12ac16d4029806a006c00a82090026074c20a8017024e087400c800d00a600a447186b705b61b0487884911c0e17f483e803e80530064093803504a2005420a8457006a006c00a82090026074c00c800d005600fc01482290126057c8f8804e805700d400a8209024e006c10e801909220df416d80f103c23b54015403f806a005481e8415001a2b14222403b806a420401f803b00360054104801303a60034048403f8032049c01a8251002a0824009801b03a6005c006805300661adc35d841f11c62ae48d9403b8076006c00a82090026049c10e8019001a011416c403b802a0824009800d23e20d7c00a91f100360824009800d019500d600d8015024e00d404580190075) (ReplayFast.packedGroup 2 0x58800100060014009800700150016000812700be0004093800901c21aec0068001024e000c05383bb077a00240038053000a41840078223030e08c400880150b7e0c5c1ce831a802b049c0c38001001a05c40b680c71572000c000800d024e08c40088ecf020e022a008d0150271003e0048001024e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27442 : (runProg 6 (evenMask 217) (s27442,get4 s27442 0) p27442).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3959 := (m.poolC true [55] [1, 2] 1 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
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
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h96 h104 h106 h111 h112 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27442 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3780,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z779 u32 32),(R (R Z5439 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1570,(R Z7031 u111 111),Z1570,Z1570⟩,Z2703⟩,⟨⟨Z175,(R (R Z4451 u32 32) u96 96),Z175,Z175⟩,⟨(R u68 Z1013 68),(R (R Z5630 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z7239,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z424 65),Z4917,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1165,(R Z5839 u112 112),Z1165,Z1165⟩,⟨(R u106 Z2180 106),Z7430,(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u64 Z3220 64)⟩,⟨⟨Z653,Z5164,Z653,Z653⟩,⟨(R u123 Z1377 123),Z6834,(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2403,Z7701,Z2403,Z2403⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R (R Z5517 u32 32) u96 96),Z887,Z887⟩,⟨(R Z1602 u96 96),Z7070,(R Z1602 u96 96),(R Z1602 u96 96)⟩,(R u53 Z2729 53)⟩,⟨⟨Z249,(R Z4672 u112 112),Z249,Z249⟩,⟨(R u117 Z1069 117),(R (R Z5647 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1942,Z7293,Z1942,Z1942⟩,(R u57 Z2918 57)⟩,⟨⟨Z518,(R (R Z4979 u32 32) u96 96),Z518,Z518⟩,⟨Z1205,Z6733,Z1205,Z1205⟩,⟨Z2224,Z7456,Z2224,Z2224⟩,Z3317⟩,⟨⟨Z669,(R (R (R Z5240 u32 32) u96 96) u112 112),Z669,Z669⟩,⟨(R Z1442 u96 96),Z6885,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2419,(R Z7773 u111 111),Z2419,Z2419⟩,Z3569⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z935,Z5585,Z935,Z935⟩,⟨(R u106 Z1749 106),Z7124,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2758 53)⟩,⟨⟨Z306,(R Z4825 u78 78),Z306,Z306⟩,⟨Z1108,(R Z5718 u112 112),Z1108,Z1108⟩,⟨Z1975,Z7349,Z1975,Z1975⟩,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R u4 Z561 4),Z5028,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u57 Z1239 57),Z6764,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2282 106),Z7522,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3382⟩,⟨⟨Z714,(R (R Z5327 u32 32) u96 96),Z714,Z714⟩,⟨(R (R Z1495 u89 89) u125 125),Z6915,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2582,Z3620⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4228 u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z976 4),(R (R Z5605 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1818,Z7179,Z1818,Z1818⟩,Z2806⟩,⟨⟨(R u68 Z361 68),(R Z4851 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1134,(R Z5797 u112 112),Z1134,Z1134⟩,⟨(R u104 Z2062 104),Z7402,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z602,Z5107,Z602,Z602⟩,⟨(R (R Z1338 u89 89) u122 122),Z6789,(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨Z2348,Z7641,Z2348,Z2348⟩,Z3456⟩,⟨⟨Z736,Z5386,Z736,Z736⟩,⟨Z1531,Z6949,Z1531,Z1531⟩,Z2658,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3789,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5457 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1590,Z7048,Z1590,Z1590⟩,Z2713⟩,⟨⟨(R u65 Z206 65),(R (R Z4458 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1027 53),(R (R (R Z5634 u32 32) u96 96) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),Z7248,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2859⟩,⟨⟨Z461,(R Z4930 u112 112),Z461,Z461⟩,⟨Z1174,(R Z6017 u111 111),Z1174,Z1174⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u122 122),Z7435,(R (R u106 (R Z2187 u105 105) 106) u122 122),(R (R u106 (R Z2187 u105 105) 106) u122 122)⟩,(R u64 Z3265 64)⟩,⟨⟨Z657,(R Z5177 u112 112),Z657,Z657⟩,⟨(R u123 Z1387 123),Z6843,(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2407,(R Z7727 u111 111),Z2407,Z2407⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z5540,Z895,Z895⟩,⟨(R u65 Z1689 65),Z7077,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2736 53)⟩,⟨⟨Z264,(R Z4740 u78 78),Z264,Z264⟩,⟨Z1088,(R (R Z5651 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u104 Z1951 104),Z7298,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z538,(R (R (R Z4984 u32 32) u96 96) u112 112),Z538,Z538⟩,⟨Z1211,Z6739,Z1211,Z1211⟩,⟨Z2242,Z7464,Z2242,Z2242⟩,Z3337⟩,⟨⟨Z675,(R (R Z5245 u32 32) u96 96),Z675,Z675⟩,⟨(R Z1446 u96 96),Z6891,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u64 Z2457 64),Z7787,(R u64 Z2457 64),(R u64 Z2457 64)⟩,Z3582⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z944,(R (R Z5590 u32 32) u96 96),Z944,Z944⟩,⟨Z1765,(R Z7134 u111 111),Z1765,Z1765⟩,(R u53 Z2762 53)⟩,⟨⟨Z328,(R (R (R Z4830 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨Z1115,(R Z5725 u112 112),Z1115,Z1115⟩,⟨Z2003,Z7358,Z2003,Z2003⟩,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u68 Z574 68),(R Z5039 u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1299,Z6770,Z1299,Z1299⟩,⟨Z2299,(R Z7536 u111 111),Z2299,Z2299⟩,Z3413⟩,⟨⟨Z718,(R (R Z5341 u32 32) u96 96),Z718,Z718⟩,⟨(R (R Z1499 u89 89) u125 125),Z6922,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R (R Z2608 u113 113) u122 122),Z3671⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4407,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z984 4),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1833 4),Z7190,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4869 u78 78) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1143,Z5806,Z1143,Z1143⟩,⟨(R (R u104 Z2077 104) u112 112),Z7411,(R (R u104 Z2077 104) u112 112),(R (R u104 Z2077 104) u112 112)⟩,Z3158⟩,⟨⟨Z637,(R (R Z5119 u32 32) u96 96),Z637,Z637⟩,⟨Z1346,Z6802,Z1346,Z1346⟩,⟨Z2356,(R Z7649 u111 111),Z2356,Z2356⟩,Z3469⟩,⟨⟨Z745,Z5396,Z745,Z745⟩,⟨(R (R Z1547 u78 78) u96 96),Z6973,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,Z2668,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3803,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R Z5493 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1594,Z7056,Z1594,Z1594⟩,Z2717⟩,⟨⟨(R u65 Z213 65),(R (R Z4464 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1053 117),(R (R Z5638 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),Z7260,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u104 Z2891 104)⟩,⟨⟨Z469,Z4951,Z469,Z469⟩,⟨Z1178,Z6716,Z1178,Z1178⟩,⟨Z2198,Z7444,Z2198,Z2198⟩,(R u64 Z3270 64)⟩,⟨⟨Z661,(R Z5215 u112 112),Z661,Z661⟩,⟨(R Z1415 u32 32),Z6852,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2411,Z7739,Z2411,Z2411⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3873,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z903,(R Z5559 u112 112),Z903,Z903⟩,⟨Z1712,Z7097,Z1712,Z1712⟩,(R u117 Z2744 117)⟩,⟨⟨Z277,(R Z4754 u78 78),Z277,Z277⟩,⟨Z1098,(R Z5680 u112 112),Z1098,Z1098⟩,⟨(R u104 Z1961 104),Z7316,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u57 Z2951 57)⟩,⟨⟨Z544,(R (R Z4989 u32 32) u96 96),Z544,Z544⟩,⟨Z1221,(R Z6745 u111 111),Z1221,Z1221⟩,⟨(R Z2265 u42 42),Z7479,(R Z2265 u42 42),(R Z2265 u42 42)⟩,Z3355⟩,⟨⟨Z706,(R Z5285 u112 112),Z706,Z706⟩,⟨Z1470,Z6902,Z1470,Z1470⟩,⟨(R u64 Z2466 64),(R Z7812 u111 111),(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3587⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z961,(R (R Z5594 u32 32) u96 96),Z961,Z961⟩,⟨Z1799,(R Z7149 u111 111),Z1799,Z1799⟩,(R u117 Z2782 117)⟩,⟨⟨Z333,(R (R (R Z4834 u32 32) u78 78) u96 96),Z333,Z333⟩,⟨Z1122,(R Z5737 u112 112),Z1122,Z1122⟩,⟨(R u104 Z2010 104),Z7379,(R u104 Z2010 104),(R u104 Z2010 104)⟩,(R u64 Z3070 64)⟩,⟨⟨(R u68 Z583 68),Z5054,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1310,Z6779,Z1310,Z1310⟩,⟨Z2320,(R Z7575 u111 111),Z2320,Z2320⟩,Z3422⟩,⟨⟨Z722,(R (R Z5347 u32 32) u96 96),Z722,Z722⟩,⟨Z1507,Z6934,Z1507,Z1507⟩,Z2623,Z3679⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4436 u32 32) u96 96),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u4 Z990 4),(R (R Z5622 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z7197,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R Z4881 u78 78),(R u104 (R u68 Z378 68) 104),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1155,(R Z5818 u112 112),Z1155,Z1155⟩,⟨(R (R u104 Z2081 104) u112 112),Z7419,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,Z3183⟩,⟨⟨Z641,(R (R Z5123 u32 32) u96 96),Z641,Z641⟩,⟨(R Z1363 u59 59),Z6809,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2363,(R Z7657 u111 111),Z2363,Z2363⟩,Z3473⟩,⟨⟨(R Z754 u111 111),(R (R Z5418 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R (R Z1552 u78 78) u96 96),Z6983,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2688,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3827,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z5512 u32 32) u96 96),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1598,Z7063,Z1598,Z1598⟩,(R u53 Z2724 53)⟩,⟨⟨Z225,Z4539,Z225,Z225⟩,⟨(R u117 Z1062 117),(R (R Z5643 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1914 117),(R Z7275 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u104 Z2904 104)⟩,⟨⟨Z493,(R Z4972 u112 112),Z493,Z493⟩,⟨Z1182,Z6721,Z1182,Z1182⟩,⟨(R Z2210 u59 59),(R Z7450 u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u64 Z3278 64)⟩,⟨⟨Z665,(R (R Z5235 u32 32) u96 96),Z665,Z665⟩,⟨Z1424,Z6865,Z1424,Z1424⟩,⟨Z2415,Z7759,Z2415,Z2415⟩,Z3550⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3878,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z914,(R Z5571 u112 112),Z914,Z914⟩,⟨Z1735,Z7114,Z1735,Z1735⟩,Z2753⟩,⟨⟨Z301,(R (R (R Z4786 u32 32) u78 78) u96 96),Z301,Z301⟩,⟨Z1103,(R Z5691 u112 112),Z1103,Z1103⟩,⟨(R u104 Z1965 104),Z7339,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u4 Z554 4),(R Z5005 u112 112),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1231,Z6754,Z1231,Z1231⟩,⟨(R u106 Z2270 106),(R Z7486 u111 111),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3373⟩,⟨⟨Z710,Z5309,Z710,Z710⟩,⟨Z1475,Z6908,Z1475,Z1475⟩,(R u57 (R u53 Z2518 53) 57),Z3594⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z4139 u32 32) u96 96),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z968,(R (R Z5599 u32 32) u96 96),Z968,Z968⟩,⟨Z1814,Z7173,Z1814,Z1814⟩,(R u117 Z2786 117)⟩,⟨⟨(R u4 Z340 4),(R Z4841 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1126,Z5793,Z1126,Z1126⟩,⟨(R Z2029 u111 111),Z7398,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u123 Z3087 123)⟩,⟨⟨(R u68 Z590 68),Z5069,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1328,Z6784,Z1328,Z1328⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z7601,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3428⟩,⟨⟨Z728,(R (R Z5351 u32 32) u96 96),Z728,Z728⟩,⟨Z1517,Z6941,Z1517,Z1517⟩,Z2645,Z3684⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1006 68),(R (R Z5626 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),(R Z7212 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2834 117)⟩,⟨⟨(R u1 Z392 1),(R Z4903 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1160,Z5827,Z1160,Z1160⟩,⟨(R u57 Z2102 57),Z7424,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z647 u78 78),Z5134,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1373,Z6825,Z1373,Z1373⟩,⟨(R u106 Z2380 106),(R Z7682 u111 111),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3493⟩,⟨⟨Z758,(R (R Z5434 u32 32) u96 96),Z758,Z758⟩,⟨Z1566,Z7004,Z1566,Z1566⟩,Z2696,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3784,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z783 u32 32),(R (R Z5440 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1571,(R Z7034 u111 111),Z1571,Z1571⟩,Z2705⟩,⟨⟨(R u1 Z176 1),(R (R Z4454 u32 32) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1015 68),(R (R Z5631 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z7243,Z1871,Z1871⟩,(R u117 Z2846 117)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4922,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1167,(R Z5842 u112 112),Z1167,Z1167⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u122 122),(R Z7431 u111 111),(R (R u106 (R Z2183 u105 105) 106) u122 122),(R (R u106 (R Z2183 u105 105) 106) u122 122)⟩,(R u64 Z3221 64)⟩,⟨⟨Z654,(R Z5165 u112 112),Z654,Z654⟩,⟨Z1384,Z6835,Z1384,Z1384⟩,⟨Z2404,(R Z7702 u111 111),Z2404,Z2404⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3839,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z888,(R (R Z5518 u32 32) u96 96),Z888,Z888⟩,⟨(R Z1603 u96 96),Z7071,(R Z1603 u96 96),(R Z1603 u96 96)⟩,(R u53 Z2731 53)⟩,⟨⟨Z250,Z4695,Z250,Z250⟩,⟨Z1070,(R (R Z5648 u32 32) u96 96),Z1070,Z1070⟩,⟨(R Z1945 u40 40),Z7295,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u57 Z2926 57)⟩,⟨⟨Z526,(R (R Z4980 u32 32) u96 96),Z526,Z526⟩,⟨(R Z1207 u32 32),Z6736,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u123 Z2225 123),Z7457,(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3319⟩,⟨⟨Z670,(R (R Z5242 u32 32) u96 96),Z670,Z670⟩,⟨(R Z1443 u96 96),Z6886,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2420,Z7777,Z2420,Z2420⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z938,Z5586,Z938,Z938⟩,⟨(R u106 Z1752 106),(R Z7125 u111 111),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2759 53)⟩,⟨⟨Z315,(R (R (R Z4826 u32 32) u78 78) u96 96),Z315,Z315⟩,⟨Z1110,Z5722,Z1110,Z1110⟩,⟨Z1977,(R Z7350 u111 111),Z1977,Z1977⟩,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨(R u4 Z563 4),(R Z5029 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u57 Z1242 57),Z6767,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2284 106),Z7526,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3385⟩,⟨⟨Z715,Z5329,Z715,Z715⟩,⟨(R (R Z1496 u89 89) u125 125),Z6917,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2602,Z3633⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4344 u112 112),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z978 4),(R (R Z5606 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1822 4),Z7183,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2807 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z4852 u78 78) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1135,(R Z5798 u112 112),Z1135,Z1135⟩,⟨(R u104 Z2066 104),Z7407,(R u104 Z2066 104),(R u104 Z2066 104)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z603,(R (R Z5115 u32 32) u96 96),Z603,Z603⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z6790 u111 111),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2350,Z7643,Z2350,Z2350⟩,Z3458⟩,⟨⟨Z739,Z5389,Z739,Z739⟩,⟨Z1533,(R Z6956 u111 111),Z1533,Z1533⟩,(R u123 Z2659 123),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3795,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5474 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1591,Z7049,Z1591,Z1591⟩,Z2714⟩,⟨⟨(R u65 Z207 65),(R (R Z4460 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z5635 u32 32) u96 96) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1900 117),Z7250,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u64 Z2868 64)⟩,⟨⟨(R Z462 u42 42),Z4938,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1175,Z6185,Z1175,Z1175⟩,⟨Z2189,Z7439,Z2189,Z2189⟩,(R u64 Z3266 64)⟩,⟨⟨Z658,Z5191,Z658,Z658⟩,⟨(R Z1388 u89 89),Z6844,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2408,Z7733,Z2408,Z2408⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,Z5541,Z897,Z897⟩,⟨(R u65 Z1692 65),Z7078,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117)⟩,⟨⟨Z270,(R Z4743 u78 78),Z270,Z270⟩,⟨Z1090,(R (R Z5652 u32 32) u96 96),Z1090,Z1090⟩,⟨(R u104 Z1952 104),Z7302,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u57 Z2947 57)⟩,⟨⟨Z540,(R (R Z4986 u32 32) u96 96),Z540,Z540⟩,⟨Z1212,Z6741,Z1212,Z1212⟩,⟨Z2248,(R Z7465 u111 111),Z2248,Z2248⟩,Z3341⟩,⟨⟨Z676,(R (R Z5246 u32 32) u96 96),Z676,Z676⟩,⟨Z1447,Z6892,Z1447,Z1447⟩,⟨(R u64 Z2460 64),(R Z7788 u111 111),(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3583⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3892,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z948,(R (R (R Z5591 u32 32) u96 96) u112 112),Z948,Z948⟩,⟨Z1782,Z7137,Z1782,Z1782⟩,(R u53 Z2763 53)⟩,⟨⟨Z329,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z329,Z329⟩,⟨Z1116,Z5729,Z1116,Z1116⟩,⟨(R u104 Z2004 104),(R Z7359 u111 111),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u123 Z3050 123)⟩,⟨⟨(R u68 Z577 68),(R Z5040 u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1300,Z6774,Z1300,Z1300⟩,⟨Z2316,(R Z7561 u111 111),Z2316,Z2316⟩,Z3415⟩,⟨⟨Z719,(R (R Z5343 u32 32) u96 96),Z719,Z719⟩,⟨Z1500,Z6923,Z1500,Z1500⟩,(R (R Z2610 u113 113) u122 122),Z3672⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4422 u32 32) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z986 4),(R (R Z5619 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1834 4),Z7191,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z372 68),(R Z4874 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1146,Z5813,Z1146,Z1146⟩,⟨(R (R u104 Z2078 104) u112 112),Z7413,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,(R u64 Z3171 64)⟩,⟨⟨Z638,(R (R (R Z5120 u32 32) u96 96) u112 112),Z638,Z638⟩,⟨Z1347,(R Z6803 u111 111),Z1347,Z1347⟩,⟨Z2357,Z7652,Z2357,Z2357⟩,Z3470⟩,⟨⟨Z748,(R Z5399 u112 112),Z748,Z748⟩,⟨(R (R Z1549 u78 78) u96 96),Z6977,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2669,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3806,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z5505,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1595,Z7057,Z1595,Z1595⟩,Z2718⟩,⟨⟨(R u65 Z214 65),(R (R Z4466 u32 32) u96 96),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1056 117),(R (R Z5639 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1909 117),Z7261,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u104 Z2895 104)⟩,⟨⟨(R u106 Z476 106),(R (R Z4953 u32 32) u96 96),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1179,Z6717,Z1179,Z1179⟩,⟨Z2200,Z7445,Z2200,Z2200⟩,(R u64 Z3272 64)⟩,⟨⟨Z662,(R (R Z5222 u32 32) u96 96),Z662,Z662⟩,⟨(R Z1419 u32 32),(R Z6853 u111 111),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2412,(R Z7745 u111 111),Z2412,Z2412⟩,Z3546⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3874,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z908,Z5563,Z908,Z908⟩,⟨Z1715,Z7098,Z1715,Z1715⟩,(R u117 Z2745 117)⟩,⟨⟨(R Z279 u78 78),(R (R (R Z4755 u32 32) u78 78) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1100,Z5685,Z1100,Z1100⟩,⟨(R u104 Z1962 104),Z7328,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u57 Z2953 57)⟩,⟨⟨Z545,(R (R Z4990 u32 32) u96 96),Z545,Z545⟩,⟨Z1224,Z6748,Z1224,Z1224⟩,⟨(R Z2266 u42 42),(R Z7480 u111 111),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3357⟩,⟨⟨Z707,(R Z5292 u112 112),Z707,Z707⟩,⟨Z1471,Z6905,Z1471,Z1471⟩,⟨(R u64 Z2470 64),(R Z7843 u111 111),(R u64 Z2470 64),(R u64 Z2470 64)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4072 u32 32) u96 96),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z964,(R (R Z5595 u32 32) u96 96),Z964,Z964⟩,⟨Z1802,Z7154,Z1802,Z1802⟩,(R u117 Z2783 117)⟩,⟨⟨Z334,(R (R (R Z4835 u32 32) u78 78) u96 96),Z334,Z334⟩,⟨Z1123,(R Z5789 u112 112),Z1123,Z1123⟩,⟨(R u104 Z2013 104),Z7388,(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u64 Z3071 64)⟩,⟨⟨(R u68 Z586 68),Z5055,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1311,Z6781,Z1311,Z1311⟩,⟨Z2321,Z7576,Z2321,Z2321⟩,Z3424⟩,⟨⟨Z723,(R (R Z5348 u32 32) u96 96),Z723,Z723⟩,⟨Z1508,Z6935,Z1508,Z1508⟩,(R Z2634 u59 59),Z3680⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4438 u32 32) u96 96),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z999 68),(R (R Z5623 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1853 68),Z7198,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4882 u78 78),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1156,(R Z5819 u112 112),Z1156,Z1156⟩,⟨(R (R u104 Z2082 104) u112 112),(R Z7420 u111 111),(R (R u104 Z2082 104) u112 112),(R (R u104 Z2082 104) u112 112)⟩,Z3204⟩,⟨⟨Z644,(R (R Z5124 u32 32) u96 96),Z644,Z644⟩,⟨(R Z1364 u59 59),Z6819,(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2364,Z7658,Z2364,Z2364⟩,Z3488⟩,⟨⟨(R Z755 u111 111),(R Z5424 u112 112),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1553,(R Z6989 u111 111),Z1553,Z1553⟩,Z2692,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R (R Z5513 u32 32) u96 96),Z864,Z864⟩,⟨Z1599,Z7064,Z1599,Z1599⟩,(R u53 Z2725 53)⟩,⟨⟨Z228,(R Z4596 u112 112),Z228,Z228⟩,⟨(R u117 Z1064 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1917 117),(R Z7284 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R Z2907 u128 128)⟩,⟨⟨Z512,Z4975,Z512,Z512⟩,⟨Z1186,Z6722,Z1186,Z1186⟩,⟨(R Z2212 u59 59),Z7451,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u64 Z3281 64)⟩,⟨⟨Z666,(R (R Z5236 u32 32) u96 96),Z666,Z666⟩,⟨Z1435,Z6874,Z1435,Z1435⟩,⟨Z2416,(R Z7760 u111 111),Z2416,Z2416⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3879,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z915,Z5576,Z915,Z915⟩,⟨(R u106 Z1743 106),Z7118,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2754 53)⟩,⟨⟨Z302,(R (R (R Z4800 u32 32) u78 78) u96 96),Z302,Z302⟩,⟨Z1104,(R Z5692 u112 112),Z1104,Z1104⟩,⟨(R u104 Z1966 104),(R Z7340 u111 111),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u4 Z555 4),Z5011,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1232 u96 96),Z6755,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u106 Z2271 106),Z7503,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3375⟩,⟨⟨Z711,Z5311,Z711,Z711⟩,⟨Z1476,Z6912,Z1476,Z1476⟩,Z2560,Z3595⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4167,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z969,(R (R Z5600 u32 32) u96 96),Z969,Z969⟩,⟨Z1815,Z7176,Z1815,Z1815⟩,(R u117 Z2787 117)⟩,⟨⟨(R u4 Z345 4),(R (R Z4842 u78 78) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1127,Z5794,Z1127,Z1127⟩,⟨(R u104 Z2057 104),Z7399,(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u123 Z3088 123)⟩,⟨⟨(R u68 Z592 68),(R (R Z5075 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1331,Z6785,Z1331,Z1331⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z7602 u111 111),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3430⟩,⟨⟨Z732,Z5371,Z732,Z732⟩,⟨Z1518,Z6942,Z1518,Z1518⟩,(R u123 Z2647 123),Z3686⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1008 68),(R (R Z5627 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),(R Z7224 u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2835 117)⟩,⟨⟨(R u1 Z398 1),Z4907,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1161,Z5834,Z1161,Z1161⟩,⟨(R u106 Z2173 106),Z7425,(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z648 u78 78),Z5157,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨(R u123 Z1374 123),(R Z6826 u111 111),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨(R u106 Z2391 106),(R Z7685 u111 111),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3495⟩,⟨⟨Z759,(R (R Z5435 u32 32) u96 96),Z759,Z759⟩,⟨Z1567,Z7005,Z1567,Z1567⟩,Z2697,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z5441 u32 32) u96 96),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1572,Z7038,Z1572,Z1572⟩,Z2709⟩,⟨⟨(R u1 Z180 1),(R (R Z4455 u32 32) u96 96),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z7244,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2847 117)⟩,⟨⟨Z440,(R (R Z4924 u32 32) u96 96),Z440,Z440⟩,⟨Z1169,(R Z5846 u112 112),Z1169,Z1169⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u122 122),Z7432,(R (R u106 (R Z2185 u105 105) 106) u122 122),(R (R u106 (R Z2185 u105 105) 106) u122 122)⟩,(R Z3237 u59 59)⟩,⟨⟨Z655,Z5171,Z655,Z655⟩,⟨(R u123 Z1385 123),(R Z6836 u111 111),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2405,(R Z7715 u111 111),Z2405,Z2405⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z890,(R (R Z5519 u32 32) u96 96),Z890,Z890⟩,⟨(R Z1604 u96 96),Z7072,(R Z1604 u96 96),(R Z1604 u96 96)⟩,(R u53 Z2732 53)⟩,⟨⟨Z251,Z4719,Z251,Z251⟩,⟨Z1076,(R (R Z5649 u32 32) u96 96),Z1076,Z1076⟩,⟨(R Z1948 u40 40),Z7296,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u57 Z2927 57)⟩,⟨⟨Z532,(R (R Z4982 u32 32) u96 96),Z532,Z532⟩,⟨(R Z1208 u32 32),Z6737,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u123 Z2235 123),(R Z7458 u111 111),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3321⟩,⟨⟨Z671,(R (R Z5243 u32 32) u96 96),Z671,Z671⟩,⟨Z1444,Z6888,Z1444,Z1444⟩,⟨Z2421,Z7778,Z2421,Z2421⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z940,(R (R Z5587 u32 32) u96 96),Z940,Z940⟩,⟨(R u106 Z1755 106),Z7128,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u53 Z2760 53)⟩,⟨⟨Z322,(R (R (R Z4827 u32 32) u78 78) u96 96),Z322,Z322⟩,⟨Z1113,Z5723,Z1113,Z1113⟩,⟨(R Z1998 u40 40),Z7353,(R Z1998 u40 40),(R Z1998 u40 40)⟩,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u4 Z564 4),Z5033,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u57 Z1248 57),Z6768,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2293 u112 112),(R Z7528 u111 111),(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3386⟩,⟨⟨Z716,Z5339,Z716,Z716⟩,⟨(R Z1497 u125 125),Z6920,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2605,Z3641⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4355,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z980 4),(R (R Z5607 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1827 4),Z7184,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2808 53)⟩,⟨⟨(R u68 Z366 68),(R Z4858 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1137,(R Z5800 u112 112),Z1137,Z1137⟩,⟨(R u104 Z2068 104),(R Z7408 u111 111),(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z609,(R (R Z5116 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1340 u122 122),Z6796,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2351,Z7647,Z2351,Z2351⟩,Z3462⟩,⟨⟨Z742,(R Z5390 u112 112),Z742,Z742⟩,⟨Z1535,Z6967,Z1535,Z1535⟩,Z2666,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3799,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z5481 u112 112),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1592,(R Z7050 u111 111),Z1592,Z1592⟩,Z2715⟩,⟨⟨(R u65 Z208 65),(R (R Z4462 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1903 117),Z7252,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z464 u42 42),(R (R Z4939 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1176,(R Z6689 u111 111),Z1176,Z1176⟩,⟨Z2194,Z7440,Z2194,Z2194⟩,(R u64 Z3267 64)⟩,⟨⟨Z659,(R (R Z5195 u32 32) u96 96),Z659,Z659⟩,⟨Z1394,(R Z6845 u111 111),Z1394,Z1394⟩,⟨Z2409,Z7737,Z2409,Z2409⟩,Z3534⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3866,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z899,Z5551,Z899,Z899⟩,⟨(R u65 Z1698 65),(R Z7079 u111 111),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2740 117)⟩,⟨⟨(R Z275 u78 78),(R (R Z4744 u78 78) u112 112),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1093,Z5672,Z1093,Z1093⟩,⟨(R u104 Z1954 104),Z7303,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z2948 57)⟩,⟨⟨Z541,(R (R Z4987 u32 32) u96 96),Z541,Z541⟩,⟨Z1215,Z6743,Z1215,Z1215⟩,⟨(R Z2263 u42 42),Z7470,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3352⟩,⟨⟨Z677,(R Z5261 u112 112),Z677,Z677⟩,⟨Z1450,(R Z6898 u111 111),Z1450,Z1450⟩,⟨Z2461,(R Z7791 u111 111),Z2461,Z2461⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3959,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z954,(R (R Z5592 u32 32) u96 96),Z954,Z954⟩,⟨Z1787,Z7141,Z1787,Z1787⟩,(R u117 Z2780 117)⟩,⟨⟨Z330,(R (R (R Z4832 u32 32) u78 78) u96 96),Z330,Z330⟩,⟨Z1119,Z5731,Z1119,Z1119⟩,⟨(R u104 Z2007 104),Z7366,(R u104 Z2007 104),(R u104 Z2007 104)⟩,Z3052⟩,⟨⟨(R u68 Z580 68),(R Z5041 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1302,Z6775,Z1302,Z1302⟩,⟨Z2318,Z7567,Z2318,Z2318⟩,Z3417⟩,⟨⟨Z720,(R (R Z5344 u32 32) u96 96),Z720,Z720⟩,⟨Z1505,Z6928,Z1505,Z1505⟩,(R (R Z2611 u113 113) u122 122),Z3674⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4423 u32 32) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z987 4),(R (R Z5620 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1838 4),Z7192,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R Z4875 u78 78),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1151,Z5816,Z1151,Z1151⟩,⟨(R u104 Z2079 104),Z7414,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u64 Z3173 64)⟩,⟨⟨Z639,(R (R Z5121 u32 32) u96 96),Z639,Z639⟩,⟨Z1349,Z6806,Z1349,Z1349⟩,⟨Z2358,Z7655,Z2358,Z2358⟩,Z3471⟩,⟨⟨Z752,(R Z5402 u112 112),Z752,Z752⟩,⟨(R (R Z1550 u78 78) u96 96),Z6978,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2671,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R (R Z5509 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1596,Z7058,Z1596,Z1596⟩,(R u53 Z2721 53)⟩,⟨⟨(R u65 Z218 65),(R (R Z4468 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1058 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1911 117),(R Z7262 u111 111),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u104 Z2897 104)⟩,⟨⟨(R u106 Z482 106),(R Z4959 u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1180,Z6718,Z1180,Z1180⟩,⟨Z2204,Z7448,Z2204,Z2204⟩,(R u64 Z3275 64)⟩,⟨⟨Z663,(R Z5228 u112 112),Z663,Z663⟩,⟨(R Z1420 u32 32),Z6859,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2413,Z7749,Z2413,Z2413⟩,Z3547⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3875,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,Z5565,Z911,Z911⟩,⟨Z1724,Z7108,Z1724,Z1724⟩,(R u117 Z2751 117)⟩,⟨⟨(R Z280 u78 78),(R Z4766 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1101,(R Z5687 u112 112),Z1101,Z1101⟩,⟨(R u104 Z1963 104),Z7334,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z548 4),Z5003,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1229 u96 96),Z6749,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2267,(R Z7483 u111 111),Z2267,Z2267⟩,Z3359⟩,⟨⟨Z708,(R Z5293 u112 112),Z708,Z708⟩,⟨Z1472,Z6906,Z1472,Z1472⟩,⟨(R u64 Z2473 64),Z7844,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4088,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z966,(R (R Z5596 u32 32) u96 96),Z966,Z966⟩,⟨Z1808,(R Z7164 u111 111),Z1808,Z1808⟩,(R u117 Z2784 117)⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4836 u32 32) u78 78) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1124,Z5790,Z1124,Z1124⟩,⟨Z2016,(R Z7389 u111 111),Z2016,Z2016⟩,(R Z3076 u59 59)⟩,⟨⟨(R u68 Z587 68),Z5056,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1325,Z6782,Z1325,Z1325⟩,⟨Z2330,Z7586,Z2330,Z2330⟩,Z3425⟩,⟨⟨Z724,(R (R Z5349 u32 32) u96 96),Z724,Z724⟩,⟨Z1509,Z6936,Z1509,Z1509⟩,(R Z2635 u59 59),Z3682⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1002 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1854 68),(R Z7199 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2822 53)⟩,⟨⟨Z387,(R (R Z4887 u78 78) u112 112),Z387,Z387⟩,⟨Z1157,(R Z5821 u112 112),Z1157,Z1157⟩,⟨(R u57 Z2095 57),Z7421,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z645,(R (R Z5125 u32 32) u96 96),Z645,Z645⟩,⟨(R Z1367 u59 59),Z6820,(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2368,(R Z7664 u111 111),Z2368,Z2368⟩,Z3489⟩,⟨⟨(R Z756 u111 111),(R (R Z5431 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1564,Z6992,Z1564,Z1564⟩,Z2693,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,(R (R (R Z5514 u32 32) u96 96) u112 112),Z882,Z882⟩,⟨(R Z1600 u96 96),(R Z7065 u111 111),(R Z1600 u96 96),(R Z1600 u96 96)⟩,(R u53 Z2726 53)⟩,⟨⟨Z243,(R Z4624 u112 112),Z243,Z243⟩,⟨(R u117 Z1065 117),(R (R Z5645 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1919,(R Z7287 u111 111),Z1919,Z1919⟩,(R u57 Z2916 57)⟩,⟨⟨Z514,Z4976,Z514,Z514⟩,⟨Z1198,(R Z6728 u111 111),Z1198,Z1198⟩,⟨(R Z2215 u59 59),Z7453,(R Z2215 u59 59),(R Z2215 u59 59)⟩,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨Z667,(R (R Z5238 u32 32) u96 96),Z667,Z667⟩,⟨Z1436,(R Z6875 u111 111),Z1436,Z1436⟩,⟨Z2417,(R Z7763 u111 111),Z2417,Z2417⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨Z916,Z5583,Z916,Z916⟩,⟨Z1744,Z7119,Z1744,Z1744⟩,(R u53 Z2756 53)⟩,⟨⟨Z303,(R (R (R Z4813 u32 32) u78 78) u96 96),Z303,Z303⟩,⟨Z1105,Z5706,Z1105,Z1105⟩,⟨Z1968,Z7343,Z1968,Z1968⟩,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u4 Z557 4),Z5021,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1233 u96 96),Z6760,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u106 Z2272 106),Z7507,(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3376⟩,⟨⟨Z712,(R (R Z5314 u32 32) u96 96),Z712,Z712⟩,⟨Z1481,Z6913,Z1481,Z1481⟩,Z2576,Z3596⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4183,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z970,(R (R (R Z5601 u32 32) u96 96) u112 112),Z970,Z970⟩,⟨Z1816,Z7177,Z1816,Z1816⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z346 4),(R Z4847 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1128,Z5795,Z1128,Z1128⟩,⟨(R u104 Z2059 104),Z7400,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3098⟩,⟨⟨Z595,(R (R Z5089 u32 32) u96 96),Z595,Z595⟩,⟨(R (R Z1336 u89 89) u122 122),Z6786,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z7624 u111 111),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,Z3451⟩,⟨⟨Z733,Z5382,Z733,Z733⟩,⟨Z1519,(R Z6943 u111 111),Z1519,Z1519⟩,(R u123 Z2648 123),Z3718⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4446 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1010 68),(R (R Z5628 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z7229,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,(R u117 Z2836 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4908 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1163,Z5837,Z1163,Z1163⟩,⟨(R u106 Z2175 106),Z7426,(R u106 Z2175 106),(R u106 Z2175 106)⟩,Z3211⟩,⟨⟨(R Z649 u78 78),(R Z5158 u112 112),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1375,Z6829,Z1375,Z1375⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z7694 u111 111),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3498⟩,⟨⟨Z760,(R (R (R Z5436 u32 32) u96 96) u112 112),Z760,Z760⟩,⟨Z1568,(R Z7006 u111 111),Z1568,Z1568⟩,Z2699,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z806 u78 78) u112 112),(R (R Z5442 u32 32) u96 96),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1573,Z7043,Z1573,Z1573⟩,Z2710⟩,⟨⟨(R u65 Z202 65),(R (R Z4456 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1023,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1023,Z1023⟩,⟨(R u53 Z1879 53),(R Z7245 u111 111),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2848 117)⟩,⟨⟨Z446,Z4929,Z446,Z446⟩,⟨Z1172,(R Z5848 u112 112),Z1172,Z1172⟩,⟨(R (R u106 (R Z2186 u105 105) 106) u122 122),Z7434,(R (R u106 (R Z2186 u105 105) 106) u122 122),(R (R u106 (R Z2186 u105 105) 106) u122 122)⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨Z656,(R Z5174 u112 112),Z656,Z656⟩,⟨(R u123 Z1386 123),Z6839,(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2406,(R Z7724 u111 111),Z2406,Z2406⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,(R (R Z5520 u32 32) u96 96),Z892,Z892⟩,⟨(R u1 Z1663 1),Z7073,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53)⟩,⟨⟨Z254,(R (R (R Z4738 u32 32) u78 78) u96 96),Z254,Z254⟩,⟨Z1087,(R (R Z5650 u32 32) u96 96),Z1087,Z1087⟩,⟨Z1949,Z7297,Z1949,Z1949⟩,(R u57 Z2928 57)⟩,⟨⟨Z535,(R (R Z4983 u32 32) u96 96),Z535,Z535⟩,⟨Z1209,Z6738,Z1209,Z1209⟩,⟨(R (R Z2237 u105 105) u111 111),Z7459,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,Z3331⟩,⟨⟨Z672,(R (R Z5244 u32 32) u96 96),Z672,Z672⟩,⟨(R Z1445 u96 96),Z6889,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2455,(R Z7779 u111 111),Z2455,Z2455⟩,Z3577⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z941,(R (R Z5589 u32 32) u96 96),Z941,Z941⟩,⟨Z1761,Z7133,Z1761,Z1761⟩,(R u53 Z2761 53)⟩,⟨⟨Z327,(R (R (R Z4829 u32 32) u78 78) u96 96),Z327,Z327⟩,⟨Z1114,Z5724,Z1114,Z1114⟩,⟨(R Z2001 u40 40),Z7357,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u4 Z566 4),Z5035,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1288,Z6769,Z1288,Z1288⟩,⟨Z2295,Z7535,Z2295,Z2295⟩,Z3412⟩,⟨⟨Z717,(R (R Z5340 u32 32) u96 96),Z717,Z717⟩,⟨(R (R Z1498 u89 89) u125 125),Z6921,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R (R Z2607 u113 113) u122 122),Z3647⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4370 u32 32) u96 96),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z982 4),(R (R Z5617 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1828 4),(R Z7185 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2809 53)⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R Z4868 u78 78),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1138,(R Z5801 u112 112),Z1138,Z1138⟩,⟨(R u104 Z2072 104),Z7409,(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z615,(R (R Z5118 u32 32) u96 96),Z615,Z615⟩,⟨Z1341,Z6801,Z1341,Z1341⟩,⟨Z2352,Z7648,Z2352,Z2352⟩,Z3465⟩,⟨⟨Z743,Z5393,Z743,Z743⟩,⟨Z1544,(R Z6968 u111 111),Z1544,Z1544⟩,Z2667,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3801,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5488 u112 112),Z811,Z811⟩,⟨Z1593,Z7053,Z1593,Z1593⟩,Z2716⟩,⟨⟨(R u65 Z212 65),(R (R Z4463 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1905 117),(R Z7254 u111 111),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R Z2882 u40 40)⟩,⟨⟨(R Z466 u42 42),Z4948,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1177,Z6713,Z1177,Z1177⟩,⟨Z2196,(R Z7441 u111 111),Z2196,Z2196⟩,(R u64 Z3269 64)⟩,⟨⟨Z660,(R (R Z5209 u32 32) u96 96),Z660,Z660⟩,⟨Z1398,Z6848,Z1398,Z1398⟩,⟨Z2410,(R Z7738 u111 111),Z2410,Z2410⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3868,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z901,(R Z5552 u112 112),Z901,Z901⟩,⟨(R (R Z1706 u105 105) u113 113),Z7095,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u117 Z2741 117)⟩,⟨⟨(R Z276 u78 78),(R Z4750 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1097,(R Z5673 u112 112),Z1097,Z1097⟩,⟨Z1955,(R Z7304 u111 111),Z1955,Z1955⟩,(R u57 Z2950 57)⟩,⟨⟨Z543,(R (R Z4988 u32 32) u96 96),Z543,Z543⟩,⟨Z1218,Z6744,Z1218,Z1218⟩,⟨(R Z2264 u42 42),(R Z7471 u111 111),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3353⟩,⟨⟨Z705,(R Z5278 u112 112),Z705,Z705⟩,⟨Z1469,Z6901,Z1469,Z1469⟩,⟨(R u64 Z2464 64),Z7792,(R u64 Z2464 64),(R u64 Z2464 64)⟩,Z3586⟩⟩,⟨⟨⟨(R u4 Z143 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 Z143 4),(R u4 Z143 4)⟩,⟨Z956,(R (R Z5593 u32 32) u96 96),Z956,Z956⟩,⟨Z1796,(R Z7142 u111 111),Z1796,Z1796⟩,(R u117 Z2781 117)⟩,⟨⟨Z332,(R (R (R Z4833 u32 32) u78 78) u96 96),Z332,Z332⟩,⟨Z1120,(R Z5734 u112 112),Z1120,Z1120⟩,⟨(R u104 Z2009 104),(R Z7367 u111 111),(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u64 Z3069 64)⟩,⟨⟨(R u68 Z581 68),Z5053,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1305,(R Z6776 u111 111),Z1305,Z1305⟩,⟨Z2319,Z7574,Z2319,Z2319⟩,Z3418⟩,⟨⟨Z721,(R (R (R Z5345 u32 32) u96 96) u112 112),Z721,Z721⟩,⟨Z1506,(R Z6929 u111 111),Z1506,Z1506⟩,Z2613,Z3675⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4434 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z989 4),(R (R Z5621 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1848 68),Z7193,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z4876 u78 78) u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1153,(R Z5817 u112 112),Z1153,Z1153⟩,⟨(R (R u104 Z2080 104) u112 112),Z7418,(R (R u104 Z2080 104) u112 112),(R (R u104 Z2080 104) u112 112)⟩,(R u64 Z3174 64)⟩,⟨⟨Z640,(R (R Z5122 u32 32) u96 96),Z640,Z640⟩,⟨Z1358,Z6808,Z1358,Z1358⟩,⟨Z2362,Z7656,Z2362,Z2362⟩,Z3472⟩,⟨⟨(R Z753 u111 111),Z5417,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1551 u78 78),(R Z6979 u111 111),(R Z1551 u78 78),(R Z1551 u78 78)⟩,Z2677,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z849 65),(R (R Z5510 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,Z7059,Z1597,Z1597⟩,(R u53 Z2722 53)⟩,⟨⟨(R u65 Z219 65),(R Z4528 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1059 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1913 117),(R Z7269 u111 111),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u104 Z2901 104)⟩,⟨⟨(R Z487 u78 78),(R (R Z4966 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1181,Z6719,Z1181,Z1181⟩,⟨Z2207,Z7449,Z2207,Z2207⟩,(R u64 Z3276 64)⟩,⟨⟨Z664,Z5232,Z664,Z664⟩,⟨Z1422,(R Z6860 u111 111),Z1422,Z1422⟩,⟨Z2414,(R Z7751 u111 111),Z2414,Z2414⟩,Z3548⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3876,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z913,(R Z5568 u112 112),Z913,Z913⟩,⟨(R Z1734 u42 42),Z7109,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z281,(R (R (R Z4771 u32 32) u78 78) u96 96),Z281,Z281⟩,⟨Z1102,(R Z5689 u112 112),Z1102,Z1102⟩,⟨(R u104 Z1964 104),Z7338,(R u104 Z1964 104),(R u104 Z1964 104)⟩,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u4 Z551 4),Z5004,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1230 u96 96),Z6751,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2268 u42 42),Z7484,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3372⟩,⟨⟨Z709,(R Z5297 u112 112),Z709,Z709⟩,⟨Z1473,Z6907,Z1473,Z1473⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7849 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z4138 u32 32) u96 96),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z967,(R (R Z5597 u32 32) u96 96),Z967,Z967⟩,⟨Z1813,(R Z7167 u111 111),Z1813,Z1813⟩,(R u117 Z2785 117)⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4837 u32 32) u78 78) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1125,Z5792,Z1125,Z1125⟩,⟨Z2022,(R Z7392 u111 111),Z2022,Z2022⟩,(R u123 Z3086 123)⟩,⟨⟨(R u68 Z589 68),(R (R Z5060 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1326,Z6783,Z1326,Z1326⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z7600,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3427⟩,⟨⟨Z725,(R (R Z5350 u32 32) u96 96),Z725,Z725⟩,⟨Z1510,Z6937,Z1510,Z1510⟩,(R Z2639 u59 59),Z3683⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5625 u32 32) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z7200,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,(R u117 Z2833 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4888 u78 78) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1158,(R Z5822 u112 112),Z1158,Z1158⟩,⟨(R u57 Z2100 57),Z7423,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z646 u78 78),(R (R Z5126 u32 32) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1372,Z6824,Z1372,Z1372⟩,⟨(R u106 Z2379 106),(R Z7679 u111 111),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3491⟩,⟨⟨(R Z757 u111 111),(R (R Z5432 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1565,(R Z6998 u111 111),Z1565,Z1565⟩,Z2694,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,(R (R Z5516 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1601 u96 96),Z7068,(R Z1601 u96 96),(R Z1601 u96 96)⟩,(R u53 Z2728 53)⟩,⟨⟨Z248,(R Z4656 u112 112),Z248,Z248⟩,⟨(R u117 Z1067 117),(R (R Z5646 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1924,(R Z7290 u111 111),Z1924,Z1924⟩,(R u57 Z2917 57)⟩,⟨⟨Z515,Z4978,Z515,Z515⟩,⟨(R Z1203 u32 32),Z6732,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u123 Z2223 123),Z7454,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨Z668,(R (R Z5239 u32 32) u96 96),Z668,Z668⟩,⟨(R Z1441 u96 96),(R Z6878 u111 111),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2418,(R Z7766 u111 111),Z2418,Z2418⟩,Z3568⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,Z5584,Z917,Z917⟩,⟨(R u106 Z1746 106),Z7123,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u53 Z2757 53)⟩,⟨⟨Z304,(R (R Z4819 u78 78) u112 112),Z304,Z304⟩,⟨Z1107,Z5717,Z1107,Z1107⟩,⟨Z1970,Z7348,Z1970,Z1970⟩,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u4 Z560 4),(R Z5022 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1234 u96 96),(R Z6761 u111 111),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2278,(R Z7509 u111 111),Z2278,Z2278⟩,Z3378⟩,⟨⟨Z713,(R Z5320 u112 112),Z713,Z713⟩,⟨Z1487,(R Z6914 u111 111),Z1487,Z1487⟩,Z2581,Z3613⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4202 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z973 4),(R (R Z5604 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1817,Z7178,Z1817,Z1817⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z351 4),(R Z4850 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1129,(R Z5796 u112 112),Z1129,Z1129⟩,⟨(R u104 Z2060 104),Z7401,(R u104 Z2060 104),(R u104 Z2060 104)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z599,(R (R Z5102 u32 32) u96 96),Z599,Z599⟩,⟨(R (R Z1337 u89 89) u122 122),Z6788,(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z7627 u111 111),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3455⟩,⟨⟨Z734,(R Z5383 u112 112),Z734,Z734⟩,⟨Z1520,Z6944,Z1520,Z1520⟩,Z2649,Z3719⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4447 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1012 68),(R (R Z5629 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z7235 u111 111),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u65 Z418 65),Z4913,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1164,(R Z5838 u112 112),Z1164,Z1164⟩,⟨(R u106 Z2177 106),Z7429,(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u64 Z3219 64)⟩,⟨⟨(R Z650 u78 78),Z5161,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u123 Z1376 123),Z6830,(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2402,Z7700,Z2402,Z2402⟩,Z3500⟩,⟨⟨Z762,(R (R Z5438 u32 32) u96 96),Z762,Z762⟩,⟨Z1569,(R Z7028 u111 111),Z1569,Z1569⟩,Z2701,Z3776⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27442 ok27442)
