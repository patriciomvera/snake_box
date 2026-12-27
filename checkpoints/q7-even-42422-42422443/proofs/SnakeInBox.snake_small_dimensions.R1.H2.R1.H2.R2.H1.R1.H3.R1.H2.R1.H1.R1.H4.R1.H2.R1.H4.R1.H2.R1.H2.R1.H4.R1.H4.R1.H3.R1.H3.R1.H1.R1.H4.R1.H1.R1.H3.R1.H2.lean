import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s24727 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473785) (lf 90117) (lf 90117)) (node (lf 11611234467) (lf 125358956118106) (lf 11611234467) (lf 11611234467)) (node (lf 101553901350691461164236816) (lf 15235219512) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 7584211023)) (node (node (lf 13624254603) (lf 138547391594526) (lf 13624254603) (lf 13624254603)) (node (lf 31339638464533) (lf 1135039055815114782) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 127552879132686) (lf 66526426865737) (lf 66526426865737)) (lf 16712114357)) (node (node (lf 7748434236364146507923) (lf 1135024762902249558) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980091053) (lf 8855446073854818779212) (lf 16980091053) (lf 16980091053)) (node (lf 6510338129) (lf 96768163708966) (lf 6510338129) (lf 6510338129)) (lf 3260681)) (node (node (lf 10551960965571011592206) (lf 1032238) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (lf 132506789404873) (lf 3227973))) (node (node (node (lf 1335443) (lf 1105950) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 15301853284) (lf 95119232770189) (lf 95119232770189)) (node (lf 8855446076609906966672) (lf 16846094424) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192074449)) (node (node (lf 7527046280383705464964) (lf 112159112134702) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9002839869819446395028) (lf 119852807913518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117012018962432152) (lf 127553281785876) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2023655)) (node (node (lf 10256777027746147745798) (lf 1135039055815114757) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13356277955) (lf 9298122896727891165262) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 12348801080) (lf 827491) (lf 827491)) (lf 3293461)) (node (node (lf 11476983971) (lf 688186) (lf 11476983971) (lf 11476983971)) (node (lf 5167996997) (lf 1022395190134030348) (lf 5167996997) (lf 5167996997)) (lf 909421) (lf 3424597))) (node (node (node (lf 1171591) (lf 13691314252) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013457934) (lf 98961684070430) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 48933972369477) (lf 107761535320076) (lf 48933972369477) (lf 48933972369477)) (lf 811059)) (node (node (lf 3288473615) (lf 1135006071070359604) (lf 3288473615) (lf 3288473615)) (node (lf 1405154423310975000) (lf 8412724202890844700724) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6107603021) (lf 127553416003606) (lf 6107603021) (lf 6107603021)) (lf 1121531563521802424)) (node (node (lf 10805780631) (lf 16107044894) (lf 10805780631) (lf 10805780631)) (node (lf 1026932878649892996) (lf 1035947767908483156) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 134705812644005) (lf 14496284760) (lf 134705812644005) (lf 134705812644005)) (lf 3244321)) (node (node (lf 8412526037914533249156) (lf 126457528238156) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062963875027648652) (lf 1022407285298987028) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2056431) (lf 3277151))) (node (node (node (lf 1384581) (lf 15301927012) (lf 1384581) (lf 1384581)) (node (lf 16174686353) (lf 119852807913502) (lf 16174686353) (lf 16174686353)) (node (lf 103367511405016791359471638) (lf 7674566188674247294990) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1859763)) (node (node (lf 14027071633) (lf 1026933973798649934) (lf 14027071633) (lf 14027071633)) (node (lf 33539064487979) (lf 1135039055815114810) (lf 33539064487979) (lf 33539064487979)) (node (lf 69825498701903) (lf 972865486751203360) (lf 69825498701903) (lf 69825498701903)) (lf 139105000128700)) (node (node (lf 14631002258) (lf 136350985551916) (lf 14631002258) (lf 14631002258)) (node (lf 7047028807) (lf 8265123247394833252438) (lf 7047028807) (lf 7047028807)) (lf 9076870068535266394278) (lf 3473717)) (node (node (lf 7046766629) (lf 15033172052) (lf 7046766629) (lf 7046766629)) (node (lf 8781587041621250719886) (lf 15235022880) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7315693613) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3391869) (lf 548899) (lf 548899)) (node (lf 26941055131685) (lf 138553095848026) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 15235317828) (lf 132506252353743) (lf 132506252353743)) (lf 7449927727)) (node (node (lf 11476885643) (lf 810742499852582956) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593222676) (lf 1008900880973905964) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103972048137830297584074776) (lf 84672327663636) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 1135043461982748852)) (node (node (lf 83418980840614172431630340) (lf 1135026961791287386) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1548465) (lf 8855473095452583051340) (lf 1548465) (lf 1548465)) (node (lf 53332689952801) (lf 11140841510) (lf 53332689952801) (lf 53332689952801)) (lf 3195149)) (node (node (lf 10625756950164884619280) (lf 12080283700) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99739700883462732043010058) (lf 9298185957018279116896) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 136905372803301) (lf 3211591))) (node (node (node (lf 106501) (lf 1105966) (lf 106501) (lf 106501)) (node (lf 103915728511117) (lf 15436071014) (lf 103915728511117) (lf 103915728511117)) (node (lf 5839167571) (lf 2056286) (lf 5839167571) (lf 5839167571)) (lf 132506789224625)) (node (node (lf 25840603766799) (lf 119855693643822) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416606359) (lf 1035947767908483118) (lf 12416606359) (lf 12416606359)) (node (lf 6376087627) (lf 84672461881366) (lf 6376087627) (lf 6376087627)) (lf 66527500640313)) (node (node (lf 1253401) (lf 11543085086) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 8855419053356566134862) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 114361826410556) (lf 1876195) (lf 1876195)) (lf 3227927)) (node (node (lf 55528894341157) (lf 15301640250) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436448781) (lf 1022407284762116108) (lf 5436448781) (lf 5436448781)) (lf 909355) (lf 3178841))) (node (node (node (lf 139269) (lf 688135) (lf 139269) (lf 139269)) (node (lf 62125695688745) (lf 5637619742) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 81373390077966) (lf 48933972254741) (lf 48933972254741)) (lf 2056437)) (node (node (lf 5435957261) (lf 119855693643834) (lf 5435957261) (lf 5435957261)) (node (lf 12416622761) (lf 112155823800378) (lf 12416622761) (lf 12416622761)) (node (lf 8389402709) (lf 87971265249306) (lf 8389402709) (lf 8389402709)) (lf 2056315)) (node (node (lf 12416393365) (lf 11543101484) (lf 12416393365) (lf 12416393365)) (node (lf 98530627489893313900199942) (lf 1080987063388209236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8707908163813707907236) (lf 3260709)) (node (node (lf 56628003282983) (lf 13691240524) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535523106831) (lf 1044959918052671508) (lf 44535523106831) (lf 44535523106831)) (lf 1859755) (lf 3375461))) (node (node (node (lf 1646737) (lf 16644087928) (lf 1646737) (lf 1646737)) (node (lf 3959840787) (lf 981902372551442462) (lf 3959840787) (lf 3959840787)) (node (lf 135804250415255) (lf 90169483231246) (lf 135804250415255) (lf 135804250415255)) (lf 8389599349)) (node (node (lf 1543675923) (lf 123154362794068) (lf 1543675923) (lf 1543675923)) (node (lf 11585104750433446281242) (lf 981896874993287244) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 69825364451415) (lf 91270471270436) (lf 69825364451415) (lf 69825364451415)) (lf 1720444884832141422)) (node (node (lf 18144022454287) (lf 475182) (lf 18144022454287) (lf 18144022454287)) (node (lf 7047094345) (lf 981902374967394390) (lf 7047094345) (lf 7047094345)) (lf 62129454243941) (lf 3277113)) (node (node (lf 11342766245) (lf 16643981396) (lf 11342766245) (lf 11342766245)) (node (lf 1712209) (lf 882795695173042212) (lf 1712209) (lf 1712209)) (lf 16175177957) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 131956428636256) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579145) (lf 15235334214) (lf 132505178579145) (lf 132505178579145)) (lf 16175194343)) (node (node (lf 9887652990688889487364) (lf 94563637493767) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 99517816152213) (lf 9298185928430976794668) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622509721) (lf 792714904586289172) (lf 123709622509721) (lf 123709622509721)) (lf 8121147479)) (node (node (lf 810731505810817156) (lf 1035953267681312868) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685090993) (lf 9298239989218691383372) (lf 12685090993) (lf 12685090993)) (node (lf 53332287299617) (lf 107763951239216) (lf 53332287299617) (lf 53332287299617)) (lf 3162383)) (node (node (lf 15100813465) (lf 125356405981236) (lf 15100813465) (lf 15100813465)) (node (lf 13758980235) (lf 1135030259856408672) (lf 13758980235) (lf 13758980235)) (lf 136904835899561) (lf 3162443))) (node (node (node (lf 1155205) (lf 12080701492) (lf 1155205) (lf 1155205)) (node (lf 6936768500368374268044) (lf 138555109113976) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151123) (lf 81373255860236) (lf 5839151123) (lf 5839151123)) (lf 1085498367919390896)) (node (node (lf 81605370651179753903570950) (lf 8926511150) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16577405079) (lf 1008905279020417076) (lf 16577405079) (lf 16577405079)) (node (lf 137453652033738) (lf 87970996813846) (lf 137453652033738) (lf 137453652033738)) (lf 113643491687329514818043960)) (node (node (lf 5972893719) (lf 13690830878) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 9298194954321929224270) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 127555966140476) (lf 1876069) (lf 1876069)) (lf 3162395)) (node (node (lf 125905692565667) (lf 16912449594) (lf 125905692565667) (lf 125905692565667)) (node (lf 130306155323589) (lf 1022431474018287628) (lf 130306155323589) (lf 130306155323589)) (lf 614443) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 14362402902) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11215841098488869093392) (lf 1117004865827602462) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 675618015739559950) (lf 48934106587207) (lf 48934106587207)) (lf 2056439)) (node (node (lf 9731956877) (lf 8926511162) (lf 9731956877) (lf 9731956877)) (node (lf 2039993) (lf 117653516222522) (lf 2039993) (lf 2039993)) (node (lf 1567320846489043020) (lf 103364428267546) (lf 1567320846489043020) (lf 1567320846489043020)) (lf 1007675)) (node (node (lf 14564139161) (lf 113261241024556) (lf 14564139161) (lf 14564139161)) (node (lf 7896134315035445444742) (lf 1135032458745249876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 108203214782563847118798918) (lf 3457325)) (node (node (lf 1035920284480454790) (lf 123159127523406) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929432590) (lf 1044959918186889238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224444023323630321834) (lf 3506533))) (node (node (node (lf 7379454317793767374980) (lf 16912539772) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1466531) (lf 1008926169741606942) (lf 1466531) (lf 1466531)) (node (lf 9076770979996205891734) (lf 828740403070435342) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8389566565)) (node (node (lf 10403094675) (lf 126452897726548) (lf 10403094675) (lf 10403094675)) (node (lf 1548349) (lf 1135019264605585484) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 828752497698340900) (lf 69825364451359) (lf 69825364451359)) (lf 3162371)) (node (node (lf 52229017165839) (lf 14362001454) (lf 52229017165839) (lf 52229017165839)) (node (lf 14564270279) (lf 1135024762298269782) (lf 14564270279) (lf 14564270279)) (lf 66527500738633) (lf 3440955)) (node (node (lf 12416524453) (lf 123159664394326) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192783) (lf 1022418281623388198) (lf 62128917192783) (lf 62128917192783)) (lf 16980484325) (lf 3424627)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 126459138850916) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 132506252353737) (lf 15235416144) (lf 132506252353737) (lf 132506252353737)) (lf 62129454063665)) (node (node (lf 112711552835723) (lf 1135001673023848492) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025301) (lf 113255335444526) (lf 134702591025301) (lf 134702591025301)) (node (lf 136904298930329) (lf 107762072190996) (lf 136904298930329) (lf 136904298930329)) (lf 16712130791)) (node (node (lf 47830836387863) (lf 125353252077668) (lf 47830836387863) (lf 47830836387863)) (node (lf 1597507) (lf 1135020364117213262) (lf 1597507) (lf 1597507)) (node (lf 15101264032) (lf 118759067680816) (lf 15101264032) (lf 15101264032)) (lf 3178773)) (node (node (lf 2617548835) (lf 138550545711156) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 9298276031209849946212) (lf 14698504387) (lf 14698504387)) (lf 9150666052579048063144) (lf 3211601))) (node (node (node (lf 122887) (lf 1105978) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 1135001672419213342) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 90169349013516) (lf 14430134419) (lf 14430134419)) (lf 958515)) (node (node (lf 113259295359110) (lf 1026919680013271092) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107986675349635222) (lf 1008905279020630068) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126020317460381850) (lf 103364159832086) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 136905641107641)) (node (node (lf 3825475609) (lf 14630469662) (lf 3825475609) (lf 3825475609)) (node (lf 918844288368394372) (lf 1008923970718318676) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 107598678058756990325784612) (lf 114362497499206) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3408159)) (node (node (lf 125906229469349) (lf 117661435084876) (lf 125906229469349) (lf 125906229469349)) (node (lf 936861435992506508) (lf 137998239514638) (lf 936861435992506508) (lf 936861435992506508)) (lf 2056429) (lf 3539291))) (node (node (node (lf 1384583) (lf 15033491552) (lf 1384583) (lf 1384583)) (node (lf 11879686289) (lf 1008919572671741982) (lf 11879686289) (lf 11879686289)) (node (lf 48934106488855) (lf 6789095451536813932558) (lf 48934106488855) (lf 48934106488855)) (lf 2056419)) (node (node (lf 10805715085) (lf 1135019265209892940) (lf 10805715085) (lf 10805715085)) (node (lf 136901614280873) (lf 138546787287098) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690034719) (lf 7674638256163890004000) (lf 53332690034719) (lf 53332690034719)) (lf 14020088513050675347516)) (node (node (lf 50031738740763) (lf 123156845821996) (lf 50031738740763) (lf 50031738740763)) (node (lf 1646665) (lf 1117024657037197396) (lf 1646665) (lf 1646665)) (lf 131407277777063) (lf 3244337)) (node (node (lf 3825541159) (lf 138552290541646) (lf 3825541159) (lf 3825541159)) (node (lf 114912858267791) (lf 1022418281220735008) (lf 114912858267791) (lf 114912858267791)) (lf 7584194637) (lf 3457383))) (node (node (node (lf 1812062219) (lf 1106046) (lf 1812062219) (lf 1812062219)) (node (lf 31339638579237) (lf 123153758814238) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348821) (lf 107761669537806) (lf 53332287348821) (lf 53332287348821)) (lf 7852564533)) (node (node (lf 12013723795) (lf 138547391594580) (lf 12013723795) (lf 12013723795)) (node (lf 68723570810925) (lf 8412697194487219961932) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364353055) (lf 107763145932836) (lf 69825364353055) (lf 69825364353055)) (lf 3383707)) (node (node (lf 52228882882575) (lf 15435874350) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638012101) (lf 9298185953719744233562) (lf 15638012101) (lf 15638012101)) (lf 132506789404901) (lf 3309885)) (node (node (lf 15637881001) (lf 136353804124246) (lf 15637881001) (lf 15637881001)) (node (lf 62127843418129) (lf 15235153968) (lf 62127843418129) (lf 62127843418129)) (lf 16980484269) (lf 3375481))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 11611234443) (lf 126458467762266) (lf 11611234443) (lf 11611234443)) (node (lf 123709085573325) (lf 16845832248) (lf 123709085573325) (lf 123709085573325)) (lf 7584210991)) (node (node (lf 10403045515) (lf 138546786844679) (lf 10403045515) (lf 10403045515)) (node (lf 33538661720085) (lf 8264952087519248678956) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526426865689) (lf 5903633724897170210836) (lf 66526426865689) (lf 66526426865689)) (lf 16980549861)) (node (node (lf 1220629) (lf 1008926172358901850) (lf 1220629) (lf 1220629)) (node (lf 139100905971885) (lf 9298167931624653324364) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510338081) (lf 101166210285606) (lf 6510338081) (lf 6510338081)) (lf 3293449)) (node (node (lf 1318945) (lf 12080070708) (lf 1318945) (lf 1318945)) (node (lf 5302231115) (lf 1135026961321525338) (lf 5302231115) (lf 5302231115)) (lf 132506789404841) (lf 3260741))) (node (node (node (lf 1597587) (lf 11543085061) (lf 1597587) (lf 1597587)) (node (lf 103915728511141) (lf 131956831289446) (lf 103915728511141) (lf 103915728511141)) (node (lf 8855446076609906933904) (lf 127558583386206) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507191877809)) (node (node (lf 918828891447050372) (lf 113258623778862) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857884217955877012) (lf 131948912214062) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9150593986187843141784) (lf 5903651740395191353366) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2023639)) (node (node (lf 14429659287) (lf 1135039055815114759) (lf 14429659287) (lf 14429659287)) (node (lf 13624713411) (lf 963883578411368526) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 127555697705016) (lf 843875) (lf 843875)) (lf 3326229)) (node (node (lf 8338730055520019054755) (lf 14362001466) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 1022398488668962828) (lf 42336231399437) (lf 42336231399437)) (lf 892971) (lf 3490133))) (node (node (node (lf 1237127) (lf 13825531982) (lf 1237127) (lf 1237127)) (node (lf 11142328842320922066958) (lf 1026919677798285342) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5704933397) (lf 114358605185036) (lf 5704933397) (lf 5704933397)) (lf 679987)) (node (node (lf 5435957263) (lf 98964973010996) (lf 5435957263) (lf 5435957263)) (node (lf 11511308765289616048152) (lf 9298167918430513791028) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389353557) (lf 6493974574551758274586) (lf 8389353557) (lf 8389353557)) (lf 9187586568371679461560)) (node (node (lf 12416393367) (lf 16643981342) (lf 12416393367) (lf 12416393367)) (node (lf 1630279) (lf 1135026961187029076) (lf 1630279) (lf 1630279)) (node (lf 128108474179749) (lf 127557845188696) (lf 128108474179749) (lf 128108474179749)) (lf 3326241)) (node (node (lf 8412526040113556504708) (lf 131955086458956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 1022418280415428628) (lf 1695823) (lf 1695823)) (lf 1958091) (lf 3318163))) (node (node (node (lf 1646725) (lf 15436128358) (lf 1646725) (lf 1646725)) (node (lf 1080961228892078224) (lf 123151745450014) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 103367511432038939215052822) (lf 720654012013346830) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1728691)) (node (node (lf 14027202705) (lf 1135020364855738446) (lf 14027202705) (lf 14027202705)) (node (lf 33539064487963) (lf 8043708269816829296716) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332689936415) (lf 118757993938976) (lf 53332689936415) (lf 53332689936415)) (lf 139105000063164)) (node (node (lf 14631002250) (lf 138550008840236) (lf 14631002250) (lf 14631002250)) (node (lf 5436416069) (lf 8412697199984778100822) (lf 5436416069) (lf 5436416069)) (lf 9076843046387410583718) (lf 3522869)) (node (node (lf 3825606697) (lf 15301640276) (lf 3825606697) (lf 3825606697)) (node (lf 1071971074416656526) (lf 16845635616) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 8389501005) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3416479) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 14630764634) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573265) (lf 16845930564) (lf 123709085573265) (lf 123709085573265)) (lf 8523735119)) (node (node (lf 13624369291) (lf 94566925942828) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740197) (lf 1026915279751823404) (lf 101716973740197) (lf 101716973740197)) (node (lf 103972048137830297449857048) (lf 6789122476433113088020) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2023543)) (node (node (lf 10182981059645284720644) (lf 1135026961925505114) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548449) (lf 9150621000632472748108) (lf 1548449) (lf 1548449)) (node (lf 6510288977) (lf 101166881374256) (lf 6510288977) (lf 6510288977)) (lf 3244301)) (node (node (lf 1297089471455674392) (lf 117659824472116) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13893214411) (lf 1026943868799320160) (lf 13893214411) (lf 13893214411)) (lf 132506789388489) (lf 3227975))) (node (node (node (lf 172037) (lf 12080021509) (lf 172037) (lf 172037)) (node (lf 130304007577741) (lf 136355548954736) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 15570108515) (lf 6107603027) (lf 6107603027)) (lf 1085498367919587536)) (node (node (lf 25840603750411) (lf 119855827861550) (lf 25840603750411) (lf 25840603750411)) (node (lf 1515671) (lf 1135026961187029038) (lf 1515671) (lf 1515671)) (node (lf 6376087579) (lf 6493974572352735019030) (lf 6376087579) (lf 6376087579)) (lf 13872496543863466164312)) (node (node (lf 1677910037) (lf 376862) (lf 1677910037) (lf 1677910037)) (node (lf 8338874188302428700867) (lf 9298140911126400680014) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 972880879913992252) (lf 1892579) (lf 1892579)) (lf 3277079)) (node (node (lf 88253503491431971867082756) (lf 15435874362) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5167947789) (lf 1022408384273760268) (lf 5167947789) (lf 5167947789)) (lf 811083) (lf 3211609))) (node (node (node (lf 204817) (lf 1106004) (lf 204817) (lf 204817)) (node (lf 62125695688721) (lf 138546787074078) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704818709) (lf 5903633721598635327502) (lf 5704818709) (lf 5704818709)) (lf 2007267)) (node (node (lf 3288604689) (lf 125353251864634) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 1135019264605519930) (lf 16711622837) (lf 16711622837)) (node (lf 8389402701) (lf 738675007592628250) (lf 8389402701) (lf 8389402701)) (lf 1024123)) (node (node (lf 14563877013) (lf 98967589650476) (lf 14563877013) (lf 14563877013)) (node (lf 98531217821732469624815622) (lf 1135030259721961556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9003074083391570215076) (lf 3162407)) (node (node (lf 10847144904496058220550) (lf 13825114190) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 52232238784527) (lf 15234924564) (lf 52232238784527) (lf 52232238784527)) (lf 2056395) (lf 3391845))) (node (node (node (lf 1384601) (lf 16912449541) (lf 1384601) (lf 1384601)) (node (lf 1482931) (lf 1008923970718318622) (lf 1482931) (lf 1482931)) (node (lf 1108004270019068102) (lf 91268994875406) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 8121131109)) (node (node (lf 1812111379) (lf 125353251864660) (lf 1812111379) (lf 1812111379)) (node (lf 11585104750433446215706) (lf 1008918473160163404) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 52232909938719) (lf 7231916400593078714404) (lf 52232909938719) (lf 52232909938719)) (lf 1720444884832141406)) (node (node (lf 52229017165851) (lf 13690830894) (lf 52229017165851) (lf 52229017165851)) (node (lf 7047159881) (lf 9298167937122211463254) (lf 7047159881) (lf 7047159881)) (lf 66527500755045) (lf 3309881)) (node (node (lf 11879653543) (lf 16912449620) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412365) (lf 15235055652) (lf 53331750412365) (lf 53331750412365)) (lf 16980517101) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 136354475212896) (lf 59926672416781) (lf 59926672416781)) (node (lf 132506252353741) (lf 16845946950) (lf 132506252353741) (lf 132506252353741)) (lf 16175194319)) (node (node (lf 9887797105876965343236) (lf 1026915281966759980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103916265447573) (lf 113254932627502) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043081) (lf 96766955749396) (lf 136903762043081) (lf 136903762043081)) (lf 8523800679)) (node (node (lf 98966046916740) (lf 1117018060839911524) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685090977) (lf 1135019264740130892) (lf 12685090977) (lf 12685090977)) (node (lf 123709622460577) (lf 108863462883376) (lf 123709622460577) (lf 123709622460577)) (lf 3211535)) (node (node (lf 15100813457) (lf 126455917625396) (lf 15100813457) (lf 15100813457)) (node (lf 13893198019) (lf 9298194966416557129828) (lf 13893198019) (lf 13893198019)) (lf 136905372803273) (lf 3457359))) (node (node (node (lf 1220741) (lf 475141) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 16644030584) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107586579) (lf 82472767504396) (lf 6107586579) (lf 6107586579)) (lf 1085498367650955440)) (node (node (lf 79174434898054) (lf 98964972453940) (lf 79174434898054) (lf 79174434898054)) (node (lf 1466519) (lf 1026919677798334516) (lf 1466519) (lf 1466519)) (node (lf 137453652033690) (lf 738672808569372694) (lf 137453652033690) (lf 137453652033690)) (lf 136905775456473)) (node (node (lf 2214797333) (lf 13825064990) (lf 2214797333) (lf 2214797333)) (node (lf 97926090784102505085681668) (lf 9298239990318203011150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139018789) (lf 114362363281476) (lf 57731139018789) (lf 57731139018789)) (lf 3195163)) (node (node (lf 125906229436579) (lf 1032250) (lf 125906229436579) (lf 125906229436579)) (node (lf 114912724033677) (lf 124803965763596) (lf 114912724033677) (lf 114912724033677)) (lf 109412288176133264657432618) (lf 3391835))) (node (node (node (lf 1106053) (lf 14630838362) (lf 1106053) (lf 1106053)) (node (lf 11216124826914660876304) (lf 1135019264605519902) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106587159) (lf 82472901722126) (lf 48934106587159) (lf 48934106587159)) (lf 2023651)) (node (node (lf 10805715087) (lf 112159112200268) (lf 10805715087) (lf 10805715087)) (node (lf 12416622761) (lf 119852807913530) (lf 12416622761) (lf 12416622761)) (node (lf 53332690034775) (lf 118757591285786) (lf 53332690034775) (lf 53332690034775)) (lf 2072827)) (node (node (lf 7969822190145161576596) (lf 11543412780) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 8486430125394151096454) (lf 1080990361923141716) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 108203214782563847118798886) (lf 3522861)) (node (node (lf 1384489) (lf 125358150811726) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 16845553686) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1941613) (lf 3539301))) (node (node (node (lf 1138699) (lf 1032197) (lf 1138699) (lf 1138699)) (node (lf 1466515) (lf 1135026961187029022) (lf 1466515) (lf 1466515)) (node (lf 1108004270018969750) (lf 101164599672846) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 8389566549)) (node (node (lf 12013707411) (lf 131950321729620) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504365) (lf 8043744298613848326220) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 103365099356196) (lf 69825364418639) (lf 69825364418639)) (lf 3195139)) (node (node (lf 17044242358287) (lf 14630469678) (lf 17044242358287) (lf 17044242358287)) (node (lf 15638012103) (lf 8412724223781565628506) (lf 15638012103) (lf 15638012103)) (lf 66527500738601) (lf 3473723)) (node (node (lf 15637749925) (lf 125358687682646) (lf 15637749925) (lf 15637749925)) (node (lf 62127843434513) (lf 1022425978204897318) (lf 62127843434513) (lf 62127843434513)) (lf 15906676941) (lf 3473779)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 131956697071716) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132506252353681) (lf 16846028880) (lf 132506252353681) (lf 132506252353681)) (lf 13577312605488510992464)) (node (node (lf 112711552868493) (lf 94566926499884) (lf 112711552868493) (lf 112711552868493)) (node (lf 6936804533563976614036) (lf 981897974504865838) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867454570696) (lf 108861583835156) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 16712130775)) (node (node (lf 47830836371475) (lf 125353386295396) (lf 47830836371475) (lf 47830836371475)) (node (lf 4765294659) (lf 8043744299713359953998) (lf 4765294659) (lf 4765294659)) (node (lf 15101198496) (lf 11811930160) (lf 15101198496) (lf 15101198496)) (lf 3195157)) (node (node (lf 11208532131) (lf 12080627764) (lf 11208532131) (lf 11208532131)) (node (lf 14698504331) (lf 9298240003512342544486) (lf 14698504331) (lf 14698504331)) (lf 8855486620552901755048) (lf 3244369))) (node (node (node (lf 188423) (lf 13690830853) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 5637521438) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698569923) (lf 96766418878476) (lf 14698569923) (lf 14698569923)) (lf 974947)) (node (node (lf 1187857) (lf 1026919680147488820) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 1026919677798547508) (lf 1515577) (lf 1515577)) (node (lf 6510305365) (lf 114359276273686) (lf 6510305365) (lf 6510305365)) (lf 136904835801273)) (node (node (lf 5972959257) (lf 15033171998) (lf 5972959257) (lf 5972959257)) (node (lf 8412634141899923931268) (lf 1135024762163740756) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 13288325190) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3490079)) (node (node (lf 125906229502117) (lf 119860458373196) (lf 125906229502117) (lf 125906229502117)) (node (lf 8707800064226900869260) (lf 15234875406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1941707) (lf 3195229))) (node (node (node (lf 1646727) (lf 15301640197) (lf 1646727) (lf 1646727)) (node (lf 16174686381) (lf 1135020364117164062) (lf 16174686381) (lf 16174686381)) (node (lf 52232641372183) (lf 84671925010446) (lf 52232641372183) (lf 52232641372183)) (lf 2056403)) (node (node (lf 11879456909) (lf 112159112544332) (lf 11879456909) (lf 11879456909)) (node (lf 136901614280857) (lf 1135024762163740730) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690001999) (lf 96767761055776) (lf 53332690001999) (lf 53332690001999)) (lf 139104664527037)) (node (node (lf 10404368998033136959498) (lf 125355869110316) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4899528773) (lf 1135039055815114836) (lf 4899528773) (lf 4899528773)) (lf 128108608413863) (lf 3260721)) (node (node (lf 7046766631) (lf 13825458254) (lf 7046766631) (lf 7046766631)) (node (lf 131405666967695) (lf 1022431475360464928) (lf 131405666967695) (lf 131405666967695)) (lf 7584194605) (lf 3359083))) (node (node (node (lf 9597722763) (lf 5637390341) (lf 9597722763) (lf 9597722763)) (node (lf 31339638579221) (lf 1035953265466703902) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882133) (lf 108861181181966) (lf 66526426882133) (lf 66526426882133)) (lf 7852433461)) (node (node (lf 14161207443) (lf 138546787287047) (lf 14161207443) (lf 14161207443)) (node (lf 1423171021246464044) (lf 8486484170782192386124) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 105784551419033653416149022) (lf 891802892481642532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3178761)) (node (node (lf 10551960966121102983190) (lf 16107044910) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 14564335817) (lf 1026940570264436826) (lf 14564335817) (lf 14564335817)) (lf 136904835916005) (lf 3350935)) (node (node (lf 3154485291) (lf 138552827412566) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192721) (lf 16845766704) (lf 62128917192721) (lf 62128917192721)) (lf 15906480301) (lf 3408249))))) (node (node (node (node (node (lf 548875) (lf 3219847) (lf 548875) (lf 548875)) (node (lf 94569476931722) (lf 131956025983066) (lf 94569476931722) (lf 94569476931722)) (node (lf 132505178595533) (lf 15235252284) (lf 132505178595533) (lf 132505178595533)) (lf 8523735143)) (node (node (lf 11476787339) (lf 138547525812254) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593337380) (lf 8412526040109193527340) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 6789077440436839301140) (lf 66526963769417) (lf 66526963769417)) (lf 16980549813)) (node (node (lf 10182836929063844724740) (lf 1026940570734198874) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 138551150149804) (lf 9298185946023162839116) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690018385) (lf 846767995719483430) (lf 53332690018385) (lf 53332690018385)) (lf 3326217)) (node (node (lf 53328528793617) (lf 112162266251316) (lf 53328528793617) (lf 53328528793617)) (node (lf 6107537483) (lf 8486529217773582450784) (lf 6107537483) (lf 6107537483)) (lf 136904835915977) (lf 3342661))) (node (node (node (lf 1597603) (lf 11543814188) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 136354877866086) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609772716176) (lf 811102) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132507057856721)) (node (node (lf 918828891648401540) (lf 8926167086) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 9002857885867424645268) (lf 138546787287086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454455960) (lf 6493947550754970746902) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2039929)) (node (node (lf 14429642899) (lf 1135043454465704056) (lf 14429642899) (lf 14429642899)) (node (lf 14161584323) (lf 8265123242996786741326) (lf 14161584323) (lf 14161584323)) (node (lf 811075) (lf 107764756545596) (lf 811075) (lf 811075)) (lf 3162391)) (node (node (lf 1351717) (lf 14630469690) (lf 1351717) (lf 1351717)) (node (lf 5436448837) (lf 1022399588180606988) (lf 5436448837) (lf 5436448837)) (lf 909411) (lf 3408215))) (node (node (node (lf 1368199) (lf 688133) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1035926877187244062) (lf 1450033) (lf 1450033)) (node (lf 5973385285) (lf 9396011020) (lf 5973385285) (lf 5973385285)) (lf 111830139851395718072385586)) (node (node (lf 2214731789) (lf 112159112134714) (lf 2214731789) (lf 2214731789)) (node (lf 1405189058262794264) (lf 9150611980239078457396) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 8389353549) (lf 6789122479731647971354) (lf 8389353549) (lf 8389353549)) (lf 1121531562716496056)) (node (node (lf 14563877015) (lf 16912449566) (lf 14563877015) (lf 14563877015)) (node (lf 47834058006599) (lf 1026943867054456916) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229124) (lf 15570108510) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195173)) (node (node (lf 8412526040113757855876) (lf 136353133035596) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 44535523139655) (lf 1022420479438716948) (lf 44535523139655) (lf 44535523139655)) (lf 1958059) (lf 3342687))) (node (node (node (lf 1253521) (lf 15436144742) (lf 1253521) (lf 1253521)) (node (lf 1466419) (lf 138546787287070) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 87970459942926) (lf 119311441748119) (lf 119311441748119)) (lf 9224480056518695862450)) (node (node (lf 7674638256168252850316) (lf 119855693643860) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 32439015923739) (lf 9150512914241415659596) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 10738188320) (lf 69825498701855) (lf 69825498701855)) (lf 1139548161054703804)) (node (node (lf 119857170497674) (lf 11543756844) (lf 119857170497674) (lf 119857170497674)) (node (lf 5973286981) (lf 8855419057754612645974) (lf 5973286981) (lf 5973286981)) (lf 9076870067985174806694) (lf 3211577)) (node (node (lf 7046832169) (lf 15435874388) (lf 7046832169) (lf 7046832169)) (node (lf 1071971074416623758) (lf 1022418281489170468) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 8389500973) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 125359358771296) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178595473) (lf 124807858077766) (lf 132505178595473) (lf 132505178595473)) (lf 8523735087)) (node (node (lf 7453250302387237781643) (lf 918828890909671468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1008900880974118956) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709622509769) (lf 738671709057744916) (lf 123709622509769) (lf 123709622509769)) (lf 8523817079)) (node (node (lf 810731505810817156) (lf 1135030260460388448) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515681) (lf 9298194953222417596492) (lf 1515681) (lf 1515681)) (node (lf 6510288929) (lf 846773493277622320) (lf 6510288929) (lf 6510288929)) (lf 3260685)) (node (node (lf 1297089471455674384) (lf 119858847760436) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13758980291) (lf 8855473106447699329120) (lf 13758980291) (lf 13758980291)) (lf 132506789388457) (lf 3260743))) (node (node (node (lf 303109) (lf 12080685108) (lf 303109) (lf 303109)) (node (lf 103915460010125) (lf 138554572243056) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 15571116136) (lf 6107619411) (lf 6107619411)) (lf 1085498367919587504)) (node (node (lf 43433863667727) (lf 125353251864622) (lf 43433863667727) (lf 43433863667727)) (node (lf 2023609) (lf 1135030259721961518) (lf 2023609) (lf 2023609)) (node (lf 52232909840411) (lf 6789122477532624715798) (lf 52232909840411) (lf 52232909840411)) (lf 13872496543863466164280)) (node (node (lf 2214797335) (lf 12080021534) (lf 2214797335) (lf 2214797335)) (node (lf 1613893) (lf 981897976920883278) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 118759872987196) (lf 1859779) (lf 1859779)) (lf 3293463)) (node (node (lf 88255274414891845003001860) (lf 16107044922) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912724082885) (lf 1022418279878557708) (lf 114912724082885) (lf 114912724082885)) (lf 811051) (lf 3227993))) (node (node (node (lf 598033) (lf 14362001413) (lf 598033) (lf 598033)) (node (lf 62125695672361) (lf 927853678659469342) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974708232082422267924) (lf 6493929531958414721038) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2007251)) (node (node (lf 5436088337) (lf 125353386082362) (lf 5436088337) (lf 5436088337)) (node (lf 1515689) (lf 113255335444538) (lf 1515689) (lf 1515689)) (node (lf 8389304397) (lf 96767358402586) (lf 8389304397) (lf 8389304397)) (lf 1040507)) (node (node (lf 12416458905) (lf 11543199788) (lf 12416458905) (lf 12416458905)) (node (lf 127007486189767) (lf 123153758814292) (lf 127007486189767) (lf 127007486189767)) (lf 1892455) (lf 3375405)) (node (node (lf 15503532199) (lf 117661569302606) (lf 15503532199) (lf 15503532199)) (node (lf 52232104501263) (lf 16845537300) (lf 52232104501263) (lf 52232104501263)) (lf 2056363) (lf 3424613))) (node (node (node (lf 1646745) (lf 16912523388) (lf 1646745) (lf 1646745)) (node (lf 12148170915) (lf 1135024762163740702) (lf 12148170915) (lf 12148170915)) (node (lf 972895731106496662) (lf 7674638246268285353998) (lf 972895731106496662) (lf 972895731106496662)) (lf 8121131093)) (node (node (lf 1812127763) (lf 125353386082388) (lf 1812127763) (lf 1812127763)) (node (lf 94905178115550791936065562) (lf 1026932871938080844) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451407) (lf 96768029491236) (lf 69825364451407) (lf 69825364451407)) (lf 1720444884832075870)) (node (node (lf 18144022421519) (lf 13825065006) (lf 18144022421519) (lf 18144022421519)) (node (lf 13490512069) (lf 1008923972731666518) (lf 13490512069) (lf 13490512069)) (lf 66528037642343) (lf 3359035)) (node (node (lf 15637749927) (lf 1032276) (lf 15637749927) (lf 15637749927)) (node (lf 62127843434573) (lf 16845668388) (lf 62127843434573) (lf 62127843434573)) (lf 16175177933) (lf 3359091)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 138553498501216) (lf 33538124849165) (lf 33538124849165)) (node (lf 123709085556881) (lf 1044959922079203408) (lf 123709085556881) (lf 123709085556881)) (lf 16040911055)) (node (node (lf 9887797121270329483268) (lf 1035922481221517356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 101716973625493) (lf 5637619758) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043033) (lf 846758100114833428) (lf 136903762043033) (lf 136903762043033)) (lf 8523800663)) (node (node (lf 98966248267908) (lf 1135032459349426276) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416589985) (lf 981897974504915022) (lf 12416589985) (lf 12416589985)) (node (lf 15101264080) (lf 114361021104176) (lf 15101264080) (lf 15101264080)) (lf 3244303)) (node (node (lf 123156108083344) (lf 131953475846196) (lf 123156108083344) (lf 123156108083344)) (node (lf 14698537163) (lf 1035953267077333092) (lf 14698537163) (lf 14698537163)) (lf 136905372803241) (lf 3490127))) (node (node (node (lf 1351813) (lf 1089594) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 16912466044) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698602707) (lf 84671790792716) (lf 14698602707) (lf 14698602707)) (lf 1085497268139327664)) (node (node (lf 927820697673220230) (lf 918833288956182580) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1368215) (lf 918833285667848244) (lf 1368215) (lf 1368215)) (node (lf 137453651968154) (lf 96767089967126) (lf 137453651968154) (lf 137453651968154)) (lf 136905775325369)) (node (node (lf 3825410069) (lf 688158) (lf 3825410069) (lf 3825410069)) (node (lf 97926681115943860034904068) (lf 1135020364251758670) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304280644) (lf 13154107460) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244315)) (node (node (lf 99517413531813) (lf 113263388508236) (lf 99517413531813) (lf 99517413531813)) (node (lf 130305886822541) (lf 1044959917515800588) (lf 130305886822541) (lf 130305886822541)) (lf 1958125) (lf 3440987))) (node (node (node (lf 1187975) (lf 15033171973) (lf 1187975) (lf 1187975)) (node (lf 11879686313) (lf 963883575726948382) (lf 11879686313) (lf 11879686313)) (node (lf 52232775721031) (lf 5903651735997144842254) (lf 52232775721031) (lf 52232775721031)) (lf 2023635)) (node (node (lf 11879456911) (lf 981896877879017548) (lf 11879456911) (lf 11879456911)) (node (lf 12416622745) (lf 123151745450042) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 10335535130) (lf 53332690034767) (lf 53332690034767)) (lf 2056411)) (node (node (lf 1269787) (lf 117659287601196) (lf 1269787) (lf 1269787)) (node (lf 8486466154191170060422) (lf 1117019159478976596) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 108203214782563297027211302) (lf 3457327)) (node (node (lf 2751782949) (lf 131955220676686) (lf 2751782949) (lf 2751782949)) (node (lf 114912858300559) (lf 137999044821018) (lf 114912858300559) (lf 114912858300559)) (lf 7584194661) (lf 3359079))) (node (node (node (lf 1006739467) (lf 1089662) (lf 1006739467) (lf 1006739467)) (node (lf 1482805) (lf 119855223881758) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 846754801579950094) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 8389566517)) (node (node (lf 14161191059) (lf 136348368306260) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 9298122895628379537484) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641437727) (lf 7674728330355460833316) (lf 52232641437727) (lf 52232641437727)) (lf 3416479)) (node (node (lf 52228882915351) (lf 15033172014) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027399365) (lf 9298167939321234718810) (lf 14027399365) (lf 14027399365)) (lf 66528037642313) (lf 3506491)) (node (node (lf 12416589993) (lf 126458199326806) (lf 12416589993) (lf 12416589993)) (node (lf 62127843418185) (lf 16845684774) (lf 62127843418185) (lf 62127843418185)) (lf 15906676909) (lf 3539315)))) (node (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 136354743648356) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609906966728) (lf 1044959922616074328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13577312605488510992432)) (node (node (lf 774698310208405636) (lf 98964972404782) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759972) (lf 1135020364117164078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 114359142055956) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2040055)) (node (node (lf 10256524826167014998022) (lf 1135033558995271782) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 8265105228598277226574) (lf 5033730115) (lf 5033730115)) (node (lf 123709555343520) (lf 127555160834096) (lf 123709555343520) (lf 123709555343520)) (lf 3227925)) (node (node (lf 11476967587) (lf 13690830906) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 9298276032309361573990) (lf 1679437) (lf 1679437)) (lf 9150634525732254580904) (lf 3260753))) (node (node (node (lf 319495) (lf 13691297868) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 119852807602206) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698569875) (lf 101164465455116) (lf 14698569875) (lf 14698569875)) (lf 974931)) (node (node (lf 1140973581) (lf 1080962875541815348) (lf 1140973581) (lf 1140973581)) (node (lf 66524279119913) (lf 1116991671688134708) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510305357) (lf 118757322850326) (lf 6510305357) (lf 6510305357)) (lf 1121531563521933528)) (node (node (lf 5973155865) (lf 15301640222) (lf 5973155865) (lf 5973155865)) (node (lf 1026930679425286276) (lf 1008926169741606996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307766132933) (lf 1044949469739335760) (lf 130307766132933) (lf 130307766132933)) (lf 3178785)) (node (node (lf 6641602578041397330052) (lf 123158993305676) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1062963875027697804) (lf 16845488142) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 1941675) (lf 3342685))) (node (node (node (lf 1187973) (lf 15301910628) (lf 1187973) (lf 1187973)) (node (lf 132503030833297) (lf 113258154016798) (lf 132503030833297) (lf 132503030833297)) (node (lf 103367511432038939215151174) (lf 6493974567954688507918) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056371)) (node (node (lf 14026940557) (lf 113258758045774) (lf 14026940557) (lf 14026940557)) (node (lf 16711622825) (lf 1135026961187029050) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 103364830920736) (lf 69825498701911) (lf 69825498701911)) (lf 139105000128748)) (node (node (lf 10403070090) (lf 126455380754476) (lf 10403070090) (lf 10403070090)) (node (lf 5436416071) (lf 1135043453861691476) (lf 5436416071) (lf 5436416071)) (lf 135805189808295) (lf 3309873)) (node (node (lf 3288670245) (lf 14362001492) (lf 3288670245) (lf 3288670245)) (node (lf 1071971074416656582) (lf 1022435873407041568) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 8389501029) (lf 3441003))) (node (node (node (lf 10403029131) (lf 5637390343) (lf 10403029131) (lf 10403029131)) (node (lf 33538930286629) (lf 1135033558256893982) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 114358739402766) (lf 66526963769431) (lf 66526963769431)) (lf 16980582645)) (node (node (lf 12013756563) (lf 138547525812308) (lf 12013756563) (lf 12013756563)) (node (lf 12685058221) (lf 9298140910026889052236) (lf 12685058221) (lf 12685058221)) (node (lf 1843297) (lf 936838888755429412) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 10551960966121102983182) (lf 16643981358) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 15638077641) (lf 8855473103149164445786) (lf 15638077641) (lf 15638077641)) (lf 128108608659625) (lf 3547567)) (node (node (lf 3959791659) (lf 14362329174) (lf 3959791659) (lf 3959791659)) (node (lf 101553310987325458780586000) (lf 1022420481854636088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7584211047) (lf 3424633))))) (node (node (node (node (node (lf 548883) (lf 3375485) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 136354072559706) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 16845865020) (lf 123709085573321) (lf 123709085573321)) (lf 7449927759)) (node (node (lf 13624270987) (lf 94566925844524) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025196665124454420) (lf 94563637608492) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103971162662587912732344344) (lf 82473304375316) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 16443547829)) (node (node (lf 10182981044251920580612) (lf 1026940570868416602) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1548473) (lf 1026932873683042380) (lf 1548473) (lf 1548473)) (node (lf 53332690018337) (lf 103365233573926) (lf 53332690018337) (lf 53332690018337)) (lf 3178765)) (node (node (lf 1297054836638023696) (lf 113261777895476) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 6107553867) (lf 8855464099248444571744) (lf 6107553867) (lf 6107553867)) (lf 136904835915945) (lf 3162439))) (node (node (node (lf 7158066364012550996100) (lf 1089582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577765) (lf 138553901154406) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 1859678) (lf 1728595) (lf 1728595)) (lf 132507057660081)) (node (node (lf 1171471) (lf 117656804573230) (lf 1171471) (lf 1171471)) (node (lf 1515699) (lf 981902372551442478) (lf 1515699) (lf 1515699)) (node (lf 1794139) (lf 6789095455934860443670) (lf 1794139) (lf 1794139)) (lf 66528305946681)) (node (node (lf 963853893275631750) (lf 138547525828732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13624729795) (lf 8486484171881704013902) (lf 13624729795) (lf 13624729795)) (node (lf 811043) (lf 108864268189756) (lf 811043) (lf 811043)) (lf 3211543)) (node (node (lf 55528894308389) (lf 15033172026) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 1022401787203895308) (lf 44535388872717) (lf 44535388872717)) (lf 909387) (lf 3424599))) (node (node (node (lf 1630343) (lf 1089620) (lf 1630343) (lf 1630343)) (node (lf 62125695688749) (lf 98964502642718) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973385237) (lf 666610816484802574) (lf 5973385237) (lf 5973385237)) (lf 2023669)) (node (node (lf 3288473613) (lf 8926167098) (lf 3288473613) (lf 3288473613)) (node (lf 1515701) (lf 9298185932829023305780) (lf 1515701) (lf 1515701)) (node (lf 6510256205) (lf 720660609083113498) (lf 6510256205) (lf 6510256205)) (lf 1121530463204868280)) (node (node (lf 10805780629) (lf 1032222) (lf 10805780629) (lf 10805780629)) (node (lf 56630687948871) (lf 1035951066443415636) (lf 56630687948871) (lf 56630687948871)) (lf 9003074085041039229092) (lf 3227941)) (node (node (lf 1368103) (lf 138552156323916) (lf 1368103) (lf 1368103)) (node (lf 52232238784583) (lf 81370505003028) (lf 52232238784583) (lf 52232238784583)) (lf 1859787) (lf 3514795))) (node (node (node (lf 1384593) (lf 16107217008) (lf 1384593) (lf 1384593)) (node (lf 3959857203) (lf 8456405022) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 738668410522861582) (lf 119311441649815) (lf 119311441649815)) (lf 2007157)) (node (node (lf 1204243) (lf 119855827861588) (lf 1204243) (lf 1204243)) (node (lf 11585104750433446281258) (lf 9298086866831360507980) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 52232909938767) (lf 127554087092256) (lf 52232909938767) (lf 52232909938767)) (lf 14093884496544902529118)) (node (node (lf 18144022454295) (lf 12080021550) (lf 18144022454295) (lf 18144022454295)) (node (lf 5973352521) (lf 9298140915524447191126) (lf 5973352521) (lf 5973352521)) (lf 1908841) (lf 3227961)) (node (node (lf 7046897705) (lf 16107044948) (lf 7046897705) (lf 7046897705)) (node (lf 1071970524325265550) (lf 1022420480512458788) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 7315497005) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 126458870415456) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 138001997611078) (lf 123709085556937) (lf 123709085556937)) (lf 7449731119)) (node (node (lf 1155085) (lf 94566926155820) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 9298167914032467279916) (lf 103915996995749) (lf 103915996995749)) (node (lf 136904298930391) (lf 8560027921910960783380) (lf 136904298930391) (lf 136904298930391)) (lf 8121147495)) (node (node (lf 83572884127876) (lf 1035953267547095140) (lf 83572884127876) (lf 83572884127876)) (node (lf 1450145) (lf 9150666036628746534988) (lf 1450145) (lf 1450145)) (node (lf 6510223393) (lf 103365904662576) (lf 6510223393) (lf 6510223393)) (lf 3326221)) (node (node (lf 10625756950164884619280) (lf 123157382692916) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14698520779) (lf 9298194964217533874272) (lf 14698520779) (lf 14698520779)) (lf 136904835899593) (lf 3342663))) (node (node (node (lf 565253) (lf 12080021511) (lf 565253) (lf 565253)) (node (lf 130303739076749) (lf 16107159664) (lf 130303739076749) (lf 130303739076749)) (node (lf 5839151171) (lf 78074720927756) (lf 5839151171) (lf 5839151171)) (lf 8892402629997261095088)) (node (node (lf 81604190059559036492267526) (lf 136348368306222) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12416508055) (lf 1135039055815114798) (lf 12416508055) (lf 12416508055)) (node (lf 104576584825607806998102042) (lf 720658410059857942) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 13872496543863466033208)) (node (node (lf 3825410071) (lf 475166) (lf 3825410071) (lf 3825410071)) (node (lf 55531042054213) (lf 1008919574685155406) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859747) (lf 12617236540) (lf 1859747) (lf 1859747)) (lf 3326231)) (node (node (lf 99517413499043) (lf 16643981370) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713566560397) (lf 1022425976460066828) (lf 112713566560397) (lf 112713566560397)) (lf 1007659) (lf 3277145))) (node (node (node (lf 598041) (lf 14362001415) (lf 598041) (lf 598041)) (node (lf 62125695672337) (lf 963882476215304222) (lf 62125695672337) (lf 62125695672337)) (node (lf 1761367) (lf 6789077437138304417806) (lf 1761367) (lf 1761367)) (lf 2007219)) (node (node (lf 5436219409) (lf 138547391594554) (lf 5436219409) (lf 5436219409)) (node (lf 1515673) (lf 1135020364117164090) (lf 1515673) (lf 1515673)) (node (lf 1567305452923551820) (lf 101165404979226) (lf 1567305452923551820) (lf 1567305452923551820)) (lf 1007707)) (node (node (lf 14563942553) (lf 112161729380396) (lf 14563942553) (lf 14563942553)) (node (lf 127008023109831) (lf 1117018059967332436) (lf 127008023109831) (lf 127008023109831)) (lf 57731273252903) (lf 3440941)) (node (node (lf 15503515811) (lf 119860592590926) (lf 15503515811) (lf 15503515811)) (node (lf 100949364644900102929465358) (lf 137998776385558) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1663147) (lf 3457381))) (node (node (node (lf 1646761) (lf 16912449543) (lf 1646761) (lf 1646761)) (node (lf 12148170899) (lf 117656200593438) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270019068054) (lf 96766553096206) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 8121131061)) (node (node (lf 10134659219) (lf 126452763508820) (lf 10134659219) (lf 10134659219)) (node (lf 11585104749883086422042) (lf 1080976068271833164) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 52232909873183) (lf 7231952429390097743908) (lf 52232909873183) (lf 52232909873183)) (lf 14093884496544902529118)) (node (node (lf 52229017165847) (lf 688174) (lf 52229017165847) (lf 52229017165847)) (node (lf 14027399367) (lf 9298239994716249522262) (lf 14027399367) (lf 14027399367)) (lf 66528037642341) (lf 3391803)) (node (node (lf 11879653541) (lf 119861129461846) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434569) (lf 1022413883576811558) (lf 62127843434569) (lf 62127843434569)) (lf 16175177901) (lf 3391859)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 15033417824) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132505178579089) (lf 13959454800) (lf 132505178579089) (lf 132505178579089)) (lf 1974385)) (node (node (lf 95117487743115) (lf 1116987274514333740) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702591025317) (lf 138546787074094) (lf 134702591025317) (lf 134702591025317)) (node (lf 136904298930377) (lf 103364025614356) (lf 136904298930377) (lf 136904298930377)) (lf 7986798679)) (node (node (lf 1237015) (lf 1135032459483644004) (lf 1237015) (lf 1237015)) (node (lf 103366442483872) (lf 1008919572671791182) (lf 103366442483872) (lf 103366442483872)) (node (lf 123709555343520) (lf 972874282844225584) (lf 123709555343520) (lf 123709555343520)) (lf 3260687)) (node (node (lf 1335331) (lf 136351522422836) (lf 1335331) (lf 1335331)) (node (lf 13893197963) (lf 9298240002412830916708) (lf 13893197963) (lf 13893197963)) (lf 9150666052579048063176) (lf 3178833))) (node (node (node (lf 1613957) (lf 475143) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 94563637493790) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 7231862344203410636812) (lf 14430134467) (lf 14430134467)) (lf 974965)) (node (node (lf 113259362508934) (lf 98964972666932) (lf 113259362508934) (lf 113259362508934)) (node (lf 2023575) (lf 8265060178308352278580) (lf 2023575) (lf 2023575)) (node (lf 1126020317460381850) (lf 101165136543766) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 136905641238745)) (node (node (lf 5972893717) (lf 14362001438) (lf 5972893717) (lf 5972893717)) (node (lf 125907840344261) (lf 981902372551442516) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 127556503011396) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277083)) (node (node (lf 125905692598437) (lf 13690896460) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062963875027697860) (lf 16845471756) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1941731) (lf 3490139))) (node (node (node (lf 1253511) (lf 15033171975) (lf 1253511) (lf 1253511)) (node (lf 132503030833321) (lf 981897974504865822) (lf 132503030833321) (lf 132503030833321)) (node (lf 52232775720983) (lf 6493947546356924235790) (lf 52232775720983) (lf 52232775720983)) (lf 2023603)) (node (node (lf 14026940559) (lf 1026932874152804428) (lf 14026940559) (lf 14026940559)) (node (lf 16711622837) (lf 131948912214074) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 127553684439066) (lf 69825498701915) (lf 69825498701915)) (lf 2072701)) (node (node (lf 32437673615371) (lf 119858310889516) (lf 32437673615371) (lf 32437673615371)) (node (lf 8486466157489772093574) (lf 1135033558256894036) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 131407277777095) (lf 3178801)) (node (node (lf 3288670247) (lf 136353267253326) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967751) (lf 15234973722) (lf 131405666967751) (lf 131405666967751)) (lf 8389533805) (lf 3424615))) (node (node (node (lf 1812045835) (lf 1032199) (lf 1812045835) (lf 1812045835)) (node (lf 33538930286643) (lf 1135030259721961502) (lf 33538930286643) (lf 33538930286643)) (node (lf 1777753) (lf 103363622961166) (lf 1777753) (lf 1777753)) (lf 7852564565)) (node (node (lf 10403111059) (lf 138546787287045) (lf 10403111059) (lf 10403111059)) (node (lf 68723570860077) (lf 8265123241897275113548) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 7969876235535350530084) (lf 69825364418591) (lf 69825364418591)) (lf 3514795)) (node (node (lf 52228882915343) (lf 15301640238) (lf 52228882915343) (lf 52228882915343)) (node (lf 14564270277) (lf 1008926171754922074) (lf 14564270277) (lf 14564270277)) (lf 66528037642281) (lf 3522875)) (node (node (lf 15637815465) (lf 131955757547606) (lf 15637815465) (lf 15637815465)) (node (lf 62128917192781) (lf 1022418282294476848) (lf 62128917192781) (lf 62128917192781)) (lf 16980484301) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 138553766936676) (lf 97318390292621) (lf 97318390292621)) (node (lf 8265082710607389065360) (lf 15235481688) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 13577312605488510795824)) (node (node (lf 918813498284261508) (lf 8925954094) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9002857885867424759956) (lf 117653516222510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454570648) (lf 9932881940) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 126452763705446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5570617411) (lf 8412679181188222074958) (lf 5570617411) (lf 5570617411)) (node (lf 123709555343520) (lf 103366441533496) (lf 123709555343520) (lf 123709555343520)) (lf 3277077)) (node (node (lf 12013838499) (lf 13825065018) (lf 12013838499) (lf 12013838499)) (node (lf 44535388921869) (lf 9298276037806919712880) (lf 44535388921869) (lf 44535388921869)) (lf 9150666052578913616040) (lf 3342673))) (node (node (node (lf 581639) (lf 13690830855) (lf 581639) (lf 581639)) (node (lf 11142328842871013457958) (lf 138546786975774) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5973385299) (lf 103363488743436) (lf 5973385299) (lf 5973385299)) (lf 974899)) (node (node (lf 2214731791) (lf 1116991672560844852) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119897) (lf 1135006070466052148) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402715) (lf 10067099670) (lf 8389402715) (lf 8389402715)) (lf 1121531563521933496)) (node (node (lf 10268893333) (lf 15435874334) (lf 10268893333) (lf 10268893333)) (node (lf 1026932878448541828) (lf 1026940568519524436) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130307766132901) (lf 13959413840) (lf 130307766132901) (lf 130307766132901)) (lf 3211553)) (node (node (lf 8412490009117514285188) (lf 125358016593996) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1062962225558880396) (lf 1022405086275698708) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1958115) (lf 3244383))) (node (node (node (lf 1253509) (lf 15301640199) (lf 1253509) (lf 1253509)) (node (lf 16174686377) (lf 117653516222494) (lf 16174686377) (lf 16174686377)) (node (lf 103367511432038939215151126) (lf 6789122473134578204686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1859795)) (node (node (lf 11879587985) (lf 963883579015348302) (lf 11879587985) (lf 11879587985)) (node (lf 16711622809) (lf 1135030259721961530) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001951) (lf 114359947362336) (lf 53332690001951) (lf 53332690001951)) (lf 1139548161054703804)) (node (node (lf 119857170497674) (lf 131952938975276) (lf 119857170497674) (lf 119857170497674)) (node (lf 5973286983) (lf 138546921832532) (lf 5973286983) (lf 5973286983)) (lf 9076870068535266394310) (lf 3375413)) (node (node (lf 3825541157) (lf 14630469716) (lf 3825541157) (lf 3825541157)) (node (lf 936862535504150670) (lf 1044959918857977888) (lf 936862535504150670) (lf 936862535504150670)) (lf 7315693645) (lf 3457387))) (node (node (node (lf 11476770955) (lf 138546786844677) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286613) (lf 126452293746718) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526963769429) (lf 9530228750) (lf 66526963769429) (lf 66526963769429)) (lf 16712114405)) (node (node (lf 14161240211) (lf 1026938371845161046) (lf 14161240211) (lf 14161240211)) (node (lf 16980091061) (lf 8412724216084984234060) (lf 16980091061) (lf 16980091061)) (node (lf 6510338137) (lf 11006623780) (lf 6510338137) (lf 6510338137)) (lf 3227913)) (node (node (lf 10551960966121102950414) (lf 16912449582) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 15638143177) (lf 9298194960918998990938) (lf 15638143177) (lf 15638143177)) (lf 136905372803303) (lf 3195205)) (node (node (lf 3959808043) (lf 123159932829786) (lf 3959808043) (lf 3959808043)) (node (lf 101553901350691461298454544) (lf 1022435875017654328) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8523751535) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p24727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x96c5478aad03fa384c6d64a85921a097a48dc8d70ca2197435d8905122f22ec46b86290b2a245460d850f17c524560a7890781be01c2482c04311ff011415c48e185ee0bd444448d78c921944466c2d10d7d173645d86590ca2170432488ff0b9a1624316862b0a8a1afc2a381f501c600dc038801703ea0b5c12d81bc8b9b22ec2e089050b9a07d42ca862c917719442e086490b2618ac1bd86bc8b9b241447f88d70b9a241c60382611175173648288ff11ae17342e08631122a301c45d80dd046e0b5c46688e11565233617a899091770b5c45d8d8311960bd445c48bb919a0bd445d49158daa2de448a891700e2106c20b8b89097a2c12488c0e100e1241647f88d70ca2192435f85950b262412483c915122e097a482cc03180e244448382f305ea09fc5488905179924462e088cd119638844888070920f19742e0864913220a7c0198907122e01c412f89118c62038418b490785ee256c482c0330b82096c318831701c2218403848ff91ae1974328864911fe162460382df0d82300c0a7814b053e2f3413f8ac715660c5c17b825b150923fe32886490d7a054435f48e185f22a2a46bc6510c920b4436088ff11ae053c5f148d791fe192432882d10d7e164c2ca8e17143e2f8c48285cb0b8218c460d88d701be01c46c8804118260f845de83c911c123fe324865105a21afc2bf85930b2a1b0470b8a1f0daa17044838aff0c62306c47f848f123523fe46b85cb0b822bb40388d910082244447f8c1307c20d1c4704aed81b62edc60d86d50b960ef41d48af909862bb257fc5930b2a241636a8b3f0daa130c2648aff1209241e48386490ca20b4435f857f0b261b0470b8a1f0daa017c02b8499092a05140a58bd3179a2dcc58f84050682302c2258b3f9c3e12fc59f4b1f8daa0d5c6148c13163e116c5b14b738daa306c48dc50f16e6130c5a249079c2e192432882d10d7e16542c986d516f61b0450f8907097e2e2a483c91b1232170424c8e1904be106c3184905920e24140384b1f89d213b458f4e21919a232c12f4aff8daa105c20d8aff098a2dca380c0510e021eba70fcb3f168a13142098aec9c3b1bfc3fb879a9c37097403848d79836172c01b80310776302c5db83a711ad1d1e3fb87469c33246448d80709c2f19442e086490b1218b4188c3110d7d385606b80709c27071c15c4e1190361f646fd416382a201c20b0c16300360582707c4ed1641097e130825f00e138360fe82f705d5382e097813d08bd371e1758dc7095d382621a832906a107760ee81aa9c0f37f425b85d1087a10ec1018201004d371e3bb877d0f711e9e3ff87a68fb716cc30d8dc70fb5381607180709c071df43bb47d98fd61f626dcc5b31b721dca409c8130eda1ba636686e90c7e0b9a700c421100d37fe34986050dcd37f62e3865f096d37ee1a385509bf317ac36f4df7880a0f826fac38b076d37ce1bc80709be31cf4398c8030e6137be38080509bdb1d043b3c7f70ecd37ae0568c7e8ed71f0c3b54de98ab616726dbc5ff0dcd1f7e3ef85b28dc336dc3704809868e34ea37ac6f51011379e1f6861e8df31be440386d88ddb1b34376449f80d201b40ca449b88f2117a239c49b00da127a236c4730caa11b26f2c6130ba10e4e1cb8393004d378e6e08de18d9a1a4c30286e88aab148c2aa4ddf8a5618541a7869f0ac937760f681e90a8d376e295852f03a1376637c87db0b651ede2d98807102a1f6a37bc6f70f6d375e40587b29bab0e441c680269ba71f5c40c4dd18a5a14bc0134dcf8d2a13cc3734dcd8bee1b8a6e5c80910161f926e4cd490fc5371e40a87e29b8b17fc6e1c6cd0dd137066d988128faf1ffc3eb4dbf83fe08fa6dec1fb048e08fa6ddc3011b0936b63778dad047d36e63f587de9b6f19342584db588521172373c6cd0dcd36ce40a88069b631fac3aa4daf8d9a07fc12186ef1b5b1d543f5881a9b570b1402887690e031f843804da986420d4a2acc0450ab20742152c03503d2066c0e0429b8536193c152409d806208a404e4da78e36201439f4da5886a12ca6d1c0f501e619926d0c6a3024d367e019868102293676019814900e1366e0cd81be9b33011c193838b06a1365e022820103a136561b6836f076d0006002800108960cca6c9c1e305810436078814902193646023837300e1339e673861919bd363e1168d8d806202723a2c8050e891e1e40187869b17103c0384d89815a05f26c3c0db013d361636985f10d061b7a6c1c2dd1b030b7c0384d7f86fa01c26bec64505ce35ee3f887ff0ee135e607781129aaf1b546ab4d7780ca12726bac42908f21172210c8150ed9107620e8069084135ce366860d03fe1bb46af82ea9aa7148433c85e11aa535c629485449adf091410c4d6d8daa0e3c25b46e58da617dc1c786e50c9a12da6b5c2d7053d35a61bb86bc9acf05641774d658cfa358e36986e09ab31b546ac4d4f8daa353a6b0c6750bca0be436c4d5b8d9a35823b7c6cd1ab61be44038d510ede1bd440b8d618dd61bb431b85a10db1354617486391aa1357e40b8d5d90161dba6adc6cd0eda204c174863f0dd5356621a8d57872a12c26aac26705cd354e0d4853a9aa30bac2d186d89a9f0e5425cc43509713536190836d0cfe0cf26a5c6cf02b20baa6a4c8151025351e37b881c8b3312dc21d843d004d165e2cb806f0b31) (q (ReplayFast.packedGroup 6 0x19c4461876d8c1a1d56365881280a71b2c01b854500a622b44658b130eda20544038d6080a71b2c0d48053113e099c0fe82e70eda20545af88a480a706a4006805d00a602cc1688011006a01843aa8cf303a20c2457e4755806a31a459e830919d208f467646f9913620b43aa86750d9600dc2a288871116224c58985dd0df11d56018803504b608d457e85c9104e1a7436580370a8a218c3aa88ca90c722c443148d58c9a119436048b18bba19d457b489b918600dc2a289191136096c46a8afd0ace22c448f4b618a421f243af8537050a159c15d86be96bf19c42ee85210f921d7c29d844b050d2cfe33885dd0db31b2c36c4b058a562c123a8c7eb0ea12cf60198035166b33cc64b82811a3d2c7e018803708260f0258dc34718192c4e0ff8d54960b15fc34c88ba8eab183401b854503fe099c17387730eee1fac3be8755103e3784487857f11762c0e57e81c7048a08fa57fc613081218c257ec57f1567184431648db835233b2409c6d91b66204a3c9c7eb0f25234627486e69163177429086750d9600c401b88d1156622c40ff826705ce0e043b688150f9214d41d083bf11b51be637c876c95ef1b2c6f186d89567234445881ff04ce0b9c3048db89213207c6f047cf850a1d863e787eb0ec1241e10b874f8f9a1ffc3a746c98d021b2247cc5c50c6123966d8877291c735ec32246c9806600d413586c8812b0144559809491b3184c204862a91af101431548d5806200d431685c5046922ee30885608e871a6c24786bc8dff0b4434e86be8a8b14a433f85890a8905960b28031006e172c1df86d50e861bfc48484c111f11bfe36a84cd0dfd1eb63f587ce8e87236446a84c30dff234c26288e48d930b4415045cd8c0a154226dc7f70dfe0142269c79f03121dec3a1440187fe387402841658802192432888bb11ae16542e084d30c6217340b284db120e15fc2b385310d92197430b86a518362f8c06687ad0d76300c09c826100e212540a2814b17a62f3401d802b11c6304c1ae8af104b607145f681df1b552bc633885dd0a420a8414f81a505e214dc36c87cd0ffe2032471c355004a197432881d105711eb660d86490ca2241c5f180cd0d4a1b046108367027614441ff879b0fee1eb42458489089e238c1aa80230642302c2248bcd0292043a471cc1308aa30a2200c6490ca222ec46b85950b82134c31884db120e15fc30b86a50786306c5f180cd15e21b04610813b0a2210041ab88e301aa3602200cc1b18420d9c1e1865b0ca2113c24487ad0fee1e6c2008af711c611c406a814300e12bde1ce83531b52007c60583a71b0e2eda578cc1b15e2125403880d5177a0f2c6144af198360f0c1ab8c13078e30a2483c915114e1b023d4c7a90e4b200c39248df893201c2453c14d120d136e2e085cb0082011c1f084db0d76229c47188de8fdf202c3f7864491c7306c60983c91779237e32d8043008e194423888df1842116460948a780862f4a269c5cd02ca235c45d88e30ca2192426986c10c5216544538d809237062448d8728914f30845fd865b0ca2010c0208045008e2f4c5de8bf5182611c411e8459114d1eae3d5871b900a1c6a471c8bb0b9a235c0b284d301ba038420d841711c52a2617a8a8891c714c46108be311c62eda576c05101222ace38486fc91c70d0460584450756143457544d38a621b5426980dd01c2106c20b83411852302c5f18bb70756140c4718af6955b12fc47144d38d7618a42ca84d309b62a42269c5310d4a134c1a08c0317f6302c26d81e3005e01c4094814502962f4c5e680e90896041c38d88050eca0b1248bcb3d099a2bda471c4c509862baa269c40509a6136e02280430ca2197415c44d581d2047a269c071092a30a426d88e309a6135426b8b2291c7238c59784e716d9238e27484ed1639136e36a84db16ee2c942798b6089b71b544718b6909b62cb2471c4dd09c22c6a0b2c8d70afe165445d85c111c618c41688164897b245c25e8b0309822d2a25ec4bb097a2bc248bcb7515fa131c5a1440d8ece1d620b2c6510c921b0432e86d5120a2a44206816501ae01c424a814f1852245c2818be2922f1b545c88b7509d22daa206ca9115562ab425d8aa482cb194432486c10cba24140b28bf5177a08f45fd41658daa196c32885cb0b820ad40e88025003a00840b2840d06a62acc23a8916881b10340388495158f0d541f34ab38cb619441a98bb9179e2f5423a8c0f02e629b453e834714b52a4624c8a8b883601c2542c6790fe31ffc3f88644924f1fdc3d6491d8e7a1c46401871092371fdc3a049178daa245c5c18b3509ce2dc248bc9171c1e2d9a48bc4e909e62caa471c8e30ca21924480c2d10d81238e47189010daa2e0c5af84bb1721240645d88d70b2a238c4938629093201c45af80db0daa2e0c2e583bd09822c4a471c8d70c5215fc2ca85670b9a14c429088bb0daa172c2e08617122e13f424c848f1236240454286950d92172c2e08041008e24741f086050dde38444714a8580e202ec06d80d5077a0d0460d8bb7177a302c01483a900ea0d8c20080930f321c2640287089203240412f491b923613a42768901164201c406a83e29237242c5b3807109e603541f18b2a922f1b5448d8b751216245a48dc8d70d7615fc45d891b171e2a1424a814516d613a4349860515be0914364865d0ca2) (ReplayFast.packedGroup 6 0xbba727c2f50fc1393630686ec9aab09ac6aa4e4b8d0a1b7a724c5670a6d391e168867d0d81391634787f081bf037c0ca4e438d0a390617f86de8fd707fc3f54e3f84d60b2c14e428583520a1271ec3310a7538ee1c3860f07a535ee3438d7a9c7337043754e35891e38d2708c6151c2138de34c8e309c6b1a6c7184e3388f6117a718c68105ae1b02717c1bb0a8d38b62b385609c570914714c0ad0c1e0902713c703100d3896037806b09492b1e056860f158d126e214849a9ad71a046b54e23870e02b430783ce9c43019c0358194881b10341294dbd885236f270fc71b0df538760dd85f50a9538662f9833c9c2f0e3c2584e11869e0f72707c6651c1b0c9419c4e098cf61fc2703c5670686157a6fec5671bf711dc3554df99b821b626f1c19f0379377619083509bb715942af81ed0b3d373e24b85850d79373607b8bd29b8f0ccc3c280509b7b11ec22e4db98be21a0c36e479d8f3a1fe26d9c6cd04ce1b9c3f788169b5f0aec14e4dad810602ca6d5c3d91a7536a6335856b0d591d763ae86fc9b4b076c26d47778eee1eca6d0c1a91015366e04180b89b0f15ac46ac5df11a93606201851a9af706ec14e4d798efe0cca6b3c1851b5535860f381d90f293556340829e9aa3048439286f29a9b020c05a4d478b761b72674c40307160f72610c697103620643ec87a70b9a11742b384770d8920261ab88089837099c1774c138bee1b72607c0d7016d30362fb86de981703840ca4c0383c636aa5fac67d0d7d2d860fb859a84ab096412a8070962719b423f86aa95e31bf43ae8252952310d425848d5866214d2453c1ff05dd0f7e2e183de8de30c841aa411b8232046c37886f2902b11ec355480b8cf22d82200c03f080102560148094900b1b2c57848038daa381a3ffc6d11b8d1ff63668dac810f010404346c780261b1a3fbc4191521166636a85988feb1b2c6a847f38d2e37ea370c6d50dc11fb63068dae8fd71b446b347958a461e523f4c65511a91f863688b1289ab00ec26a45cd8a46173237cc5ef0df11f7e0fa88a68fbb1b4470641dd805a07723eac6031b79045601881148f9701f40ae42eb8da20baa29ac5210a69041601581048aa3148c2a841ad805a06b20d5c02d03550cce0178332812300a404840938052024a090c03b0241047e01d811e823b00ec08e410980560422057c039015d02c601c80b0839700f40e5410b8056042a19ac02f0669041e0158106869700fc1a54349807e0d22375c6cd0dd5154e29185528f8f202c3e54703902a1c0a3cec8150fa91e0e3f087828e931f843a4470d8fc21c323adc7e10eb51c5e3f087168f1b1f843ce478b8fc21e323c0c7f70f011ca63fb87288e3b1fdc38e477d8fee1e2a3b1c77d0ec51d4e3be87528f471f1c3d1473b8f8e1cea3e6c7eb0fbd1f163f587e88f871ffc3fe47a18ffe1e823dec7ff0f991dee3bd87c48f771dec3de47858ef61e123d8c77b0f611e7e3bd879e8f1f1dec3c747798f861de23aec7c30eb9002e402800a8f2320143dd477f900a1dfa399c8050e650e2640183888de3200c378474b90061d2a322c7f50c891c163f986448e071fb432245b38fba16ca1c4c7910711014638280508dfb1c0c02846fb8dfa0142379c6fb00a1002e379800a8eef1ddc3be881f0dcd1ece278815905d2190c36682eb0b6218fc2d486e7102e202c3d984ae85cf1b4417342ef8da20bba174c6d105d10bb636882ec895f1b3c25745378a4214da29cc5210a7114ee290853a96bf01045af48bb8a5622ea48cc405123122b62f688ac963f17b458f41658da605925f6c0471c112f8e3698df897a7010c6d0455983d6156204ec0db01392f3e2948ddc979b011c6d44bbd8da637325dcc60b1b9d12e636a84b8976f1b546d24b8f83d2366a086c0330219074602281d086ab011c1aa4353808e0d4a1a8c04706a10d5e0238356837f00d40df44b58daa12d2259c6d5096512c636a84b0896f1b5425b40a38062028a04fc031013d068e29781a2865714b419541138066044a087c033021d02e602080b88acb14ac2b24b8b806635e2093c043024d02de02080b68167010405940b5808202d2050c0310141029601880a4822300cc0884b89806604522a3c5290a8d158e29585628ac314ac2b0455f8a56157a0dec0350379071601a81c4838300d40e041c3806a070a19dc03706750ce601b8338867f00dc19f433d806e0cf21a0c03706812e0e3658d608a9314a42a4454b8a52152a371c6d30dc51b7e36986de8dbb1b4c36e4add8d962b72461c035118515162f4854496f71b546fe4b79808a376a5bac0371a992dce108820d18711bc6378800a88030d7420040878166021404385d0886f10dc21c80268f2b18142a946ef8d9a182c1e786ef1a8e1e525b1c64b0ca61af25afc08701692b7636786d115b92c8659084f309f229b2590ca5b09ee2c8259ec5e10352085a57bc04708d92b1e1c183eb079d242609189088d8f007c1cb8ac68d8b1b1432386c6923f147c46fc49711bd22c645889c6828705140a186c09233184c1c583e29213125423648c380b2005c0e048b193d6130450448ad8c261014318489b8eee1df448446c99a921f22029c6c900a5218e0ff876c80a721b40298813806200d417886f911c222cc17c888a8df3096c11d4053806e151437c85e500a6227445c88b303f6))) (q (ReplayFast.packedGroup 6 0x3c40894f5f9ebe3db47bcc56d0ade28627bbc0bd1bdd3d4639e872502392e36294852f1ea12e167bb8b850ade2e327bbc56b0ada2e1a3afc4210ebd3dd6096811e95e3032c5784f73813e006c0884f7193ca15ac4f14f6f86fe16727b6c5290a563dae511856b14353da60f982349ecf09743184f658a5214b419e4f63905a20c40384f6186ea0cea482c6530cc224127afc5290a563d7650e8a2b0ad228927adc37506793d660a48b889eaf14a429589e713ca15a44f1489b91361f820c7c4db031d1d763ae82509eab037420f4f5389e6296258ec4f916393d460f881c080db14a4295806d00d6166a7a7c0e308453d362ff868d1b8538be3438e2e9bd30dcc6f4455d8076157462947018e02121a7a5c6fd0ed6364a7a4c2811e8f04446244f458bea35c27a1c14508ce3d061b884a09bd307b46f44f3f86420cf23c1c7830f5d157601e82b518d5063e3a0818e8ab7156c2ae86bc9e7b066c0de4f3b81b6363279cc1eb03ee158a79bc54b03e635c2777c66b1ddd3cd606d80e30775189e0698dac8c47189c31185d09e670e3c25a4f318c660c543624f2f9b0601c42ca86c49e5b18442bf862a9e233c444b74e498c6606947244f2b8bba15ac6d747378e2e1cda794c5eb0dc53c9e6fc86e69e4b12ec4b7463584be18ce31a85b50c653c8e2f684130c551fce29187f29e4305040934f1f8cfa304a78ec43508d53c561448f1512fd3c6e1a7869f08d5234634a88d09e3315bc3554f1784fa14da466c28912fe23344b98f15898625ba789c8190f861aaa788c4c912e912e61c784b89e1f1a1c0dd8f0d85fa0a72776c39507b933be7768536919b10d44b784cd1c2e25aa3cec28912fd1b6e77686aa8a731aac3ce8550851325a436d82890d0a259c37185390bf20bcc4a4453985121a144b382670d0625dc4b786db177a25ac198867d12fa33bc290864d1dfe1b8c2fc85eb129225ec0fe81a90ade3c343e485388db70a2434189770a4219f44be868512ce25bc3268eff05e21b6c6778301119a25244b485e103fa06a478687c90e9a14dc10b85670ade15ac122897b156625e2786c6d11dfe108438182ed0856055425989729e17370c2d482e685cb16b417287ee85130a244bd8f098bd61b72782c4910a390a266b18c1312d61764144897d1dfe0bc436e85f90be225244bb856f12d207f417f896704ce06a429b87c91c1b10841734d6983521c143d6853699df1a344c04be98f9a1c12466c2ff12ce099c4b447d19cfe370a3d1ce0d06720c84235476386820de46b4428998261b746b185d30bf217c417882ff12de25ac4bb83310a42252477f8967035214ec3e487d10fa61e8c3b1869d051211dc24b848f068225c4214844d13021a5446686bb1e022fa4677827b0e053c060f981c485131af41448cf786f20d02144c6bd0d820aec0fc8289038a111c67b46c38af61b0a77fceff12ee19dc4b74eff9e023bfc4b34f019e0225fc2f88f049e0f17fc2ec83f70c353c167808e4312fd3c0e0fe82e69e0319cc4b74eff8cf625ba77ec5f71c853bee0fe89489df31a843324ee38bfe1a342b78ee31b853bde119823904b2027a6fac4031be93bd619683be9b5f206c40c87ad0f8614dc35681a51b5d3bae775881a9de706ec2fa82328fcb0b5c36247c78f8e1f92747ce8f10313bc62b785371dda1ab2777c56f0a693bb63e387fa9dd71f1430e4ee98caa1b0a773c67505ea1b62772cdc90dcd38be2fa8e2e9dc7372430d4ee19dc20514093846505663b7a770c0f901f63b7e35b86b30cc93b766d186f29cd70d541a88d991cd53b6e07d80f90cc93b6603d80d101653b5e0a28467024d3b5607481089da716d42e183ba87830f042dd83b889a7033426983fc9da30414160876b0e411bce0a3810e8a7b00a406486f2876314f41d8833a9d9f0df421286218c4a18842e843e58f1e1cba1efc3df07c93b361b983569d9716d42e183bc9a8b18646a24ec99cf2043c25286811b453b1e1b084da9d8b16ec2e782329c9717e47254ec387b202d2760c7d90e093afe07e86649d7b03a40834ebb820e39b426a4eb984d619920cfc19f03813ade2a1859e9d6b03c40874eb385620aa43324eb18e1a041a757c54306793ab607581069d5701f404f4ea986421bc42bd833c9d4f17d42e882210a8d3a960828e6d023d3a8e13980269d0f3a1c38a473581da056c08f87290e691c1e0ad87310e0d3a8603d80d101691ba66a484210dd13a7e330865305713a763688e9b0f9a1dcc40d86e89d3718ec3208e999b863a5e6af82e69d2b01fc06e809e9d270e5425b4e9183de07026f9c0371be53a3e3e186ac957b19dc33c866b1579238e47187e09d1b18fc1734cd9818202fc66c4e8b80f202c2744c0cd01863172743c72902393a163508564839706640e54e838bca19cc36c4e818ef61cba2e6c6931bc2374c2e6424183fe0902378c36d0de139fe3e188189cfb06640d54e7b806e00c41dd4e7982962e2273bc14f093a01a40ca4e7581b20292739c0d3016d39c630a81cf0ac939be0828e6d8e361c9a735c6150ba139a606880a49ccf183437341e183c237ba732c5df1c791c36386871e9cc71a343754e618d3a38c272fc0f7024d39760fd8e289aab0b2c6aa4e5b83fe352a72cc5f91caf0c0436f47fd8c1a1ff272ac6150d3e0d3c2af4e53835219e429b4e518b62) (q (ReplayFast.packedGroup 6 0x16be2818fbe815f01e405742e58b5e0b922d2c5a51d351dde278877689170dac245491180862442591c2c716453e7e09a8f9e9f4f030c7d34fa182623e82806c39920193aa61bc8ea89b9f1a646e74da98d1e36a2563c4e3158d40fe1bb84a0971307cc5c443b186fa0ec21ebc37307ad128e0a784a2855b04fc1564eb783e63ada7d9c5131f6539f60ea8e7c9ddf175477747f38c0e1fca738c6a11ce133660618cd89d13033c7444d618d2635823cac6930f29135609584d4a07b07ac0e84115828e045248bc07b122d40ee0a38eb48abb00e42ae4f3f86da3cfa81cc3771ec938763438e1c9bbb0db46ee41658b7205925e6c36d17992e3e01a8b8e9fff09bc7ff47ab826e1eaa711c4ef1c4516862d085a31d313c3e13582c71e1d40de2c4867f0dfd40d618086e2a06702b430784f90dce206c6d88793048616c41e9503186fe1292817c38f1521058e0fa8162a05b0cec00f80a0978705245e14ff186723fc419e502b81ba0292814c37b09412f0e5e18296a04f1aa416250258cfe151a811c5bb07c52e262a181c0801f043c5c4801b001e06d46c6448b827a1aa42454003805e1e0426d80030665402606d9008a04303546d650198b6a1714119501586460ce27decfbd13fe277c2648a08a01f0ecc7e84bfd83ee2ff2044c08b011217422abc0e108490f5e2ab83d706a53f9606e8fe49fff09b40134911828224423c1c78306653c362f6891916d303540434b2384d63c3253ac64d0caa1b023f4c46d0d361fa42354a5d86de0d4a273cb2314de29742738a7496473ffc59184ef16d13ffe27a84eb16593a1e7d180ed1d0d0ee680783b913c139de40f86ec893f3ffc1db43b9a01e406473b8fbd13fe2854801901514262164258864d0caa10ec1dc814d0d810ee624f8e21032a0f6c07083b8a02b403c80a89f1203239dc23d89f11276285c27b8d40a02b403c80c9014a03f0bdc4d343b98772407670c83bca0370ee41de85f31e7d40667de89ff202f28541c790029cef39dc80acfbd152227fa807cfbd201e13242638a09138e0e3c548900f099227ec23c8e77146a13244a284e51a81404e0698d4ca01f3ef44f589df099626dc1c7900f126a27b427284b10c9a198c185830d053e34bc808c9a105ea2622807c147021e3ad407a84b6a01b007c011843b02ba12da805c0d9201301f46c64fbd9f7a12ec25f89eaa00f175c77350058cd23c9a801c9e1200313344de4fff8bf636341e04fbd942a130c4f04ebd82563af27dccfb9078e3ef27fecdef0f5e12227fdc3df0de23f446cc861507c53fe63848fcc9fef0d447d583549d7f03fc75f4ff587523fce03a80bd01253fc62f98546844308842e84fef86363f2a7f6c501095613ea7f5c37100e13fa61b783d906a13f9e1ce83fc9fcb0ecc04f46258c4a167a7cbc2811f2d08ee0a784a4846308c42de823a9fc70f941a54fe180463aba7efc14f07b53be601081d104e63be23c1c783090d3f761bc833c9fb70dcc1aa4fd982a21aec1bf84a09faf036404f4fd58c8e0ac414f4fd380460c64093844f06913f46190836d06713f3e06483a701253f3603b80929f7f04cc0b78fbe9f7b1e6c3cc877d0e123ef47e5c35d0691246e09681671236047a7e4c1f900e13f1e09781e7023a0b143b5872c9f8b01d405e80b09f873b6c0934ded830e37b416242b785660adc3324fc186e20d427dfc0e91afd034603d80d1013d0ab60778126854f0ab4153866489470dec28984a29f7b00140494f9581e23e52763c03f1d8d003e007801500e13eee006801300e13eb67d6810e852f368c087428b852e0a2c3324fb986ba0f1c1fe4fb78756024a7dac06500d212927d9c37b01c2107a7d8c32306753ebe0888fad9b3e368a6e3c03f0636371a14cc1f90b390a36088828d053219927d5c6150ac13ea603f80810ba13e9e1e5817101613abe1bc8eae9e7b07a479e40af82e608f40574fa382e63a2a7c7c02b026e0d9c7c74f679352264417a8a1e9c9717bc7b34ae9828a397a556c933127213b44a3491781a236321edc03101b201c21eac3d507b617423c4c35b06360d24199877f0f110c0e1818e4a897b2ab425e89170992132c5744aad955a12f2458c8b11f463e9426689ba9f4b277c7d1c4c3098a26da7d0c459023d3e7e075828102093ade1bc8eb68a8315041524f9d8dfa3e6e3b582c0804b01a4033833d004a07020f0c02d026200ec1b581e09f3304b40768167123604723d5c1070f56121a7cbc1df05813e560a5810e9aef01a46bb41ad83aa06640d64f9383f207c42a34ebb825603a40ba8eba9f2339b40834e578846107c6d3c5ed077d35fe0c48da7020d2ff60718d7e97cb00bc1b28dee97870a647ac4bc1810637425aacbc117ca2ff41418bc296a717e43258e56961f09fc09a8104961704ac074811c961314ac5848b5506622c3c2b48b0a961315bc2b58b0906622d4a7c7cdef0e3e041a7c6c07b01653d467a881869f1700d401882389f13006c0874f8780ee0242748c5290a5e3a427c2c14b09492f9e1bb833c978b04fc077810e97832f9c5e2827d17812f9e13f828117cd3e0e06280cd17613e064e0856b137d01560098055013d3dfe395811e9efb1f343b982ec9dc717547714f5f8a5214ac7af4b59828e2e225aac5290a562d645a7856916a93dee09884570f53047c3d484869edb) (ReplayFast.packedGroup 6 0x417a6becd7d142215c471ec3011e5135f650885710bd6390c36e864d1af91d7e13381fd03520bb43af82869afb1b34290866d12b2263c6be81fd0bc206a421489f11ab2274430584b107020e3c6ec89bd0f9238f2889c6110d42381a888c5711b7228326b8c47b085219b43d087c31ae21132887c2670d1a3a6630681ff1d3135c66b88814a21b02240ae42798ade1754346866d1036206422087ad0f8614dc13c86ac964b15bc346866d1e9a206c40c87ad0f862c926bec2f31af911062b785210d1a1b34336881b10321eb43e184410fe1431e2ef8e3d11aa06942b390190c59411634686cd0a4215bc6b44be98d9a148c3028be89afb099c0fe868d0d9a14846be4d1785da1ed621087c88b57056436887eb0f6a1dc42d584ae99c3205c6ae8f0295e315e431648578c1e0e0c6ec4855870e431a2b8ca150cda15c450b868d142e269c822898e8ae324ec50b868d221a1fe44038975134e1a343068dc310321e9c33684cd04ea3ef43528e8303fe215442b89bd12b20e3c7878a0d209a0ee4508825b152211cc4f8842908f613dc83488151c16079c2b88d1715e23382886cd491b8618344ba510b8bde08d2884c6631d460e6425b5053a01a414c2585107a05e400a882c60b09f21b9a881c56b0f2937f672a8dfd1e3544062f78236a1ff15ac72945558c0a15523b6c2f703fa17943b6504585ea099c2d090451dcd43f60f18f4a9c0f1a4423d84290f4e1f0c22e8e0710293a0e17b8e829c4f099c7138ee6a1f7034c05a50f983fa091c7144ea384e23a8a87bcd2d1a621aa468f4f8b8b9e0e641cd8f8b004d43d681590710c6143ce4de8331141943c61478664a1df0dd41ee50ed8daa10d435186851d7143ae7a686c921452b061988ac099ef33dc1a083750c5519163668644a1d318346e14f539a923d3265ec6a111752c766718cbd02ce334a535ca6b09ee3d4a535cb1d14d53c2e2ff85d71bf12dde2b78b259dde111435546458b4a19143f88e0310323c2a2d2c5ad0b49296652c8b7709f213c45924b7796ee13bc59750e798ee05c466e4a5994f229c42768a58889334b46928449192d4296291838721493c3678688ac9cf734bc63b81791971026620280989c27045c7094e5780c600dc018805d1cae39ea872c40507160eea737c0e9025639ba77ac08f1de9427e818837f213d438e1bb8340a1c300dc01a854aa1bf0de43d14e33885238ca86ec19b0469436e20985ed21b30e3c1de50d7899a272286ac6ab088a14d2080c12508720402722c5231c8902661c586130bda0f7448c8f3f0776026404d80b2a1130ef484483bea1a70dac7fe50d18c2a157a867c6730d9638b62148e2c8c8316b432082e6a19b05645054ee98c9a3ba2865c64d096d43262618a0a9ae3159c1968d70a18f183c3e644418d56110477750c5808a011c2b250c3938640bc4fb50c18986281285fc19b03a1154e2fe856d0d1e154a85ed02f134542ee266899ca17305540c050b781d60412737ce6f023942d62b6868f0d5942060ac9080a167180430e4e2d8a4638b2858c155215f0e5425a50ad9d7e057271fc6811c7d42ae3478550a153148c30387cca14f10d433250a58c0e376240ac66d102941a63369068a133180484c50a386623bba850c33d078120563488814a13f01ac2cf509d8bb606a42b78ef10a6e18fc3e7509b8baa15bc30d509987da186a84bc6010ade175419883ed1dde42563e3861a8b5716ac3f84e2d8d2e1fc23dccdb10f8a08fc30e81c71c5916ce3de85b28f6b1b443da87b90fe2380c2d682eea1270ddc19c50918b76173c11c507d871641f2847c035006208c2846c15914110e7e1cf861ea117007c011815c9c671a447195089881e0cf2843ce1d1c5e0de419c50858d3e22ea050c0db0141420e2f387cca10310ac277907f870e12ba6f3c6011bcd41f620183e2973f2e7c5cbcb970ad62e6a5cec56f173941ee1d783b50ba141e63e2861e9de3175477850779f52027a0afd02f02bd41d62ea856f1dde1f1c30e50738e061f22838c0db01490cfe2da85c3076d0c8e191833ea0df180c30e50658d32158279bcf3720ca0ce2836c023022541ae028879f07f941a6348847b0d5d049e0a281269b17362c2585067811601f41de50659e6e01bc1bc9064979f2f3c0e85065837a151a6e3c3a91b8d418e367842b0fdd3cde2a58f37037941862f686130716417e48c83dd122e3cfc1dd505d80fa028a82dc25b0bde18c282cc7ad0f8a14dc106861ca0af159c30e50558bba19c429b50538736009a6c5c65f0ba1105620a8d8aa0a317542b787ad0f8a3bbc1d2861aa09b3bac7a682490496206c8268db1007a00e4121504f85ee254a826cf4d10361eb477788190f863bac2b7868d20921aac09e8be50ed2364a825c61307c541262b790479d1e3d327bec6d11ef93bae2ff85d51e9a15bc77550459bf2383640385a91c192c0e5818b048c7b13c40ac86ed0dd616a42d3863d0ffd410e1b983508dc31b8c2dd86e09def00741008ef6a08339fc7a6502785f207ec1238b83167a40163a988109bf337e46e14a8b88322a2a7dccee71c02393a781c26705e63c0a08dc03b02351e0e1b287829aff04cc6bf4dc781923ee2146c35b1b8d05260a4828c9da304d47684ea78a523a9a7dfc13d204d3a1e0b98e86923703b448d4ef996f23be274dc68d2009)))) (q (q (ReplayFast.packedGroup 6 0x15842af81c706861fb48198b191caa2cec23e846308ba05cc8b841c983fe183434288f711f645dc34682750cce1ab435582bb027a12140e481c70ffa1fb40f180a91e950726342917708fa2cec32786470aca0ae41a1834f022e2c6405683d10a2205fa0c2d18d1cc6206c40c87c3103a1cec2b1868515c223dc47d87d922ee1a348b582750cce193c323856b220636a42e686ab038e072415d813d06be0ae408b82c10ed237bc0c280a902fd2b863428aa48ac713242b18adb8d0a25fa54bc685144d158e8c686470d0a45dc731881922d6132434687c308fe3c6458985670ad62a5c33386af0576207439d881b0f2636c4327860d03fe2b6c25d80ad158e090c0e385630ac22dfc58682b9071e2b822b1c2bb231a1a1432786470b86158c5bf82b915c3045c85c84b48ac70aec8c6864f0c8e158c1a182b907a2045c287817e95b745ac8bb8e6310321f0c3468b130ad611fc78c84c90d0a2b6c57086110c2a2cca570ca230c262cc256dd17722d6398c40c87c30d1a2c4c2b584c90d0a289c323868522ee398c40c84c90d1a1f0c58985671c0e27ec72a89d8952f1a344d58ae10c22381c2b0855f15b6071c1a18a971caa40cc5674e639cc645da8c6cdc120331a144a24dc1899224d247fc4c913d11bb634a89f889a3370437642d58f221a1c26842d38c9e191c20c891111fe2a2a145c6870d02193432586490c8e17bc12d908f062e0a2c16982d52302406454584190c5a43142ce50c78bde096c17e90c6a31707f41755175a2ea27a28c4c4131c930bf412d8e492301461e1a7912f1c2239c409283929d1b1bb437585a91d19026604c84d0a30b0e0c27c91392307206c72651818bde4064318426981d609a4453517f8bc21f328bec1c70ff945ee3a48768a2ef1a048bb89e8a2f3185434386810c9a191c78d834f091a376a8bbd179098645dc340864d1c2e281a8bbd17722f31a143408a30a2ef45dc34089e8a2ef1a048bac4cd138945ce2b488d4a2e3190c177516b8d0e45ac4f14dfd8cce19346fe516f815a071c3f64555807e00f42aa516d9fba18ca8b5d16b0d0e193426684c31402385c4df516b8d0a1a1c50f50fd8c1613b43734b77903620643d687c316ed2d762ea856f16b93a3e3468e8f0ae141d606790fc96bb187483a87e7088a1f0c78c4b5196b62d742b78b50973315b42b48b9896ef1a345bb5169891e391a8b3c5ff22cb13dc34a86e6a2c70dc41aa4fc986fa3f228b0cc7f02da32fa8afc4dd22bb1a546db515b85a21a7436051598d1a1b9a8abc67d0db945561c58405076d35be0478d6ea29f17b48a75153870a1f3287fc5e121fd43b629490eca14b1b3c852504b8812412a7dfc1e71f7d02be06080ae9caf2c7c72b4e658cee39922aac6930aa943962f690e491ab19dc46a4e538bc2394a723c69d1c8d390e2f58e429e5719c47954daf8cd636ba3e7c5e11ca606a43e7441f86f6107a77dc1ff1df50e3620983bd07823b2c1c68fdd1e4545461c785f71af9453e2098630a29b26142668998a1c32614260898c9de717c48704e1d84b60bf470e81bb1de6406437c82031fca416a2bcc5790a91452e30083f10c3545262b78a20a28701e48a14ea581d23a928a3c1ff05cd379e2ec8de6a13718041f8909aa25f1a7c897514586420cea728cd5d1bae39428a1c1730e6945061f8861ea27f17fc30d4b258c162c9289ecf4d10321f0c771850b1e311ea609887a8a27706ac29d4e519ca212ba893c2bb05a60b5489347b38f6612c289cc5210bbe44d289bc5ef15fd44d6368860d03fe1f321fac3f507f21c0278cc66b1e313a56204851a8f6717bc12d85cf0b860e6c89a82368def257c17989948467096c118901904663a5482d463d8f66357c31e45a79c06207c3ba86f7085a13a437385a7095d44d682d841b013d44ce2f58afea2630fdc771512f869e11d246bc6130bda235a6a3c4b3096a19346a3512da0b618b42c18a8aa257183489542278b76170c316421d843a089c2e8512b8c162a72893d1270d5944a62098632a24f159c5458632a24b13344e151238eb20942890c4c3134939761238e5c9c7702b471d511f8b4237e282fc38b20bd445617f91118d0a358a6becd7d0db9428e3098f0c96ef19b45bb5061802a41820c5c73d0315420e2f7862c95e3184457846db8cda0cc436d45f98bf21b8a82cc56f20b1395e2f680370062439472b506180ae04426c3c03700620efa670cce11e9935f632684b0888311047a64d698ad62f8e2f08d68831b00840ae418b8316012c0c64af18bd22bc242bc1ff10ad1b6e2b786db1ddd2d4e36881fd164b0e0c84147f98a4241cc46a45ab8cda361a2b8c68d1b6d0cbe4d38571065e10ac336898f04ce24ec4ba8a1709e21a342d5479184b622b22b8d1150ae21a1417f8be314222c9450b44d1880a4182197c5710dae35f48888b53142e27c42ff856f0baa205440087f90f5a1f146a490a31dde187430d8bb9065e033c1fe87990f22134288ec38f076d2d4e2b889ff222214c45a98d7d142e263c13c8f4ca1db14ac2cb8c2c96a71a8c1358685058e0bfc876829f053a2d4c5e2911b971e0ae288cc5d5048e394c3a7c74f1679434635090d09faf01f47eb51178d06304a88ad11514190a1e0d48e530ec20a1a88ac5711c8317c43418e409afb444450b89ff1afa269a82fc613080a) (q (ReplayFast.packedGroup 6 0x206c40c87ad0f864352053d17722d600240e4868d0c9a029c6ab81190dce20645bb89ad0c8e45dc3088e07217a42ea08cc60b0c1a2a4a053c1c909862694004c00922ee1a348b5838915b600248bb868d22d61a14326860d03fe1b9c40d88171aba1bd41758155167e029c8468d6d138e44e41c084b6814f45ac8bb80090d1a183437388170dea2cfc80c4009841a45dc34682330dd6206c05381c9023211ec23b868522d6094c290864d02fe060c00489630bc244d44fd838102f6055425b908c82f71bac40e873b0c9a191c0bd811708dd02a61ca904a801345dc00481c9065e094c05480a702fe060c106868d04661bac40e873b10361eb408c847b22d61a1433385ef218e2bfc4fd89c713b240bc8468d8884671a14129897e82ff0bc40bec2c7062d046608c80a78152096c122820d0d0a45ac8bb81c900120cbc129868d0a4225fc4b18efb0c1a1bac2f0881b226a36c41c082411c52029c82589d8823345dc00481c9065e02a4106868522d6094c178868d0cce193c323823305aa453c89586110dce2a5c40d8819103a05f43ec87a70e760aec8818317038e060c15c811702f638cc0bf8159023227ea128c6110bde423c8964233841a1a148b581c904a619344e384c112fe28248c28d5713b105f6346856b0c0a1ac473f86e682331a1416a902f165602b455540a9a2d645dc0e480a9090606148bb81c90152120c106868500120cbc1298e630516206412887a716de046471940a9841a1a148b591770392002419782530d1a1a1c34082750cce193c323817d015208cc1638e63103620643d687a7051609445578b6f1c6610a422e811706860ae40e387ed014e02b459986151bb6157c203856707c223541c58b108517398c40c87c322ee1a3434386850cce2e5c35540a982fa0834342916b22ee0724004832f04a61a3434386810cce3bac4908e63103620643d68db10fb21f0c145859717362e5c88185ab0c0a15443588b1103b22abc0ff82411c5202a45998401080634f2145c2530d0a45ac8bb81c900120cbc1068eeb1cc620643d382c70d1a193c3238251155e2dbc0ff87fd1c2638ca0bec20d0d0a45ac8bb81c900120cbc129868d0d0e1934323847708f605f47758b6f1cc6206c12887d917362e5c3028551068611aa0bec25322ee072423d86850cce09d48b58009065e08cc5b7820d0d1a1bac40d88190fb21f0c1288b9b1b5235840be4251902e375c40d916b0d0a45e45578b3321022e048178b11070644e20bec81d0e76206c3d6847b16de248c49084810d52364c46a8769162237bc81780cb01822e040ac817c84671a342b885d50bfe11048248ee310360b840f18d93019e416482687690eb60942106c68522d645dc0e482530d1a09d4333887f110608341198a80841b094c342917703920024197868d04ea199c51f860d03fe1b9c40d8819102e1e843d38dd70516190c171820d14a617b420982d514b60b4c83f8a7285a70e3c81783b714da0cb423d8e331cde1132106d1770d1a1834373881b0f5a07248b586850cce191c86385ab1cca235451c8a7d041a159c308917d0ac10a2e6ae81ff22ee1a34366916b0a421a14333864d0fe2418c21482ef14e629b40aa902f096e294c1c0913884a70bdc0e491770d1a45ac2ee8009065e1bac266881b16ee1eb4129892922d6199c4a091891261094e8bb868d0dd6206c3d681c90cce45ac2ee84cd09860bc4004832f0c9a094c1458e4908261ecc4dd428ba2ee0724346916b0dd62ddc860917703921a348b586eb16ee0b1c40c87a7099a193c32686471aae430c4ea8e33022e0ae48b7897a84a745dc34686eb039245ac5bb84cd05ee130c004832f12be255c343864d129e40342f68413071e35b41c683b7201245b2119c1851dd641247718481090641d20e4c66722d645dc346831d08c614441c4823304ea094c4f3868d0dd6206c3d685dd0a42061477590491dc64144777813d03c6033c1b380030392448a119c31d05e245ac8bb80090ac615cc3d684630bba1a3437588190f8627848bb916b0cce254c423884b0bde0a2c72491270322104c16981b5046515ce346881b0dd5158e8bb8511063a45ac346825b0dd6205c37a904f167d14462319177063a45ac543851105e215cc2b18ad68ae717742b885ff0ade206c3d687c51dde415430d861d065a0e940d283e9048a2b2476285fb076d158e18e800915aa292428882f108c62a1c2f7825b05162bfc0c98acd152a02dc6f54511a2ee45ac2ee868d0cce3c9c3068a94890b0bdc4d04463934245dc18e916b0d1a0bdc1c4ce39167d0c7634289ea84a717fc3068aa2830b1a342b88e7f1e3102ae1a190328013158c4b78e6322d645dc0c284cb0ac620643e1881b08c600242b589e4801345dc8b5918d1cc6206c40c87c30ac6061440b86f509962cfc25f868d227a118c2b985670bba1eb429089a105ee44d44f381ff22ee1a348b582750cce191c30888bb0abe071c1a187fd0fda40cc05580a904a61d643ab87470712002418e913a88c745ac2ee87ad22ee1a3429082750cce1ab435590550a6a04f424281df1342072689a82c1063a35e43b241858ac64634731881d0e76205c6ae88190f861e9c40d87c50f2645ac34386810d0a2b64570818516ae0724308861516b62d4458c85d5229507260ff91770d1a1a1432381c90ace) (ReplayFast.packedGroup 6 0x2d1257dc1e31da10b5616a89fa95e707e46ce4ae198122bcc81c851515c22bea593c3d917992bee2db85bf0c562d8c6168afb15a72b4c5094af395e63022590c12b1d492c561e184e114b12c36294852b0c522d8251ecc2d147a306257dcc19184e141460f4af58282397a579c3751ec92b9e0a7819495c703640ca4ae18a5214b47ee4adb8086011c2384ad786f61272529c31314a52b4e294852b17092b460778dd0959f14a42958f80959b3e246c64aaf8a0604b40c44a9f80822a7a555c1eb16f1024603b80c701212aa63fd86aa954f04d47cb42c3819a06220d5c2c322f606aa551c6610c9628ec14f8e9091ef07b447b4aa18c3a372c2b04a398ca614a4295864b14721afa54fc0330a5e14b404180f1004d2a7686689469537266c54cca3505ea26ca543ca8712c92a5e4f68a350992285a54acb7b09792a4e1498f58950f26cc17b8a349503394c3dac7b51e0529f67dd8d8c94bf0dfc52f4a6d83f223da52fc1f70ac9296e1bf856494a7194c32586c0949f0bf418b41bf8a5214bc01a81ef1c3606fa526c52b0a5e40f474f4a4b8b6e192c36e4a498c961bfa51fce9f03da2de22cdc5290a5601a4033859a947b18645fc4a3b8a5214bc11181ef037d28e6360837f16c1248e07b8bc092430dfc2cd44239f6a0dec21148e591ca284a47dc1fb223123de1be8564830f0314099818691cb0cbc5a648ab86f63852442ccff1a36083c6224883865e284a440c5b5204521fe17c8f6290af164c2ca8070903b100c1ef47fd98fa0f3469c47b79a7e34ec1e48c7e8f671a6c252479580b6015c24e47898c26011c020838b1bed1da63059158836317d40d88ef68eb70ab46aa47598bf637d23abc6a304e219923aac45508b232fa3a3c09f014a17bc7d4473982621cd2343c0471fd51a162e785bd1b0d1a0617b81fd0b5318342b145a786022ef2177c4e9085a169c72882ef102e16a437346459bc2374c3ca46398c721b62321c4290d2a191231bc1cf1d09181e7818d5f177117e62158e088b57091c6f345a183fe38a44728d4a8ae714842ee87b7167d0bae0ff82ea8acb14ac294859c8ac71d542b186391d2d158e6e186370ea915862eb86d88a7315942b08327208502767d4809c8a6b1a4c79345118daa429a254c3010bf1120e2d0911f1c1a1b62240c009006a00cc15042a380120a745e182a288ff15ac3f944638fd6190c257431d82b20e1c6c487391bae35742578643114d0b4e34883470c0e0b4a004c0090639083623b851481331b4442b40098012026486b820c833b0674102409981320832200c5ed082644721c4c21f1e750c7600489ec84831a446de420d80121a1451a417b89c62cb204cc0090c9a385c8644009841a0904266809907120e54004864d02f6385c27c89b4841b45ac18e85df001245dc0bd84f90d1a1484342820d159e2a741c48381226a206c87443898c9a12c404c420d841a09048b5831d00120264326917702f6139419784f70d0a2c841ca8e9321d62dbc309840920960f74041815d01ee1a1c340864f0c8e0b1c15c90211bd218ca18ec009013219340bd8e1709f213dc3428ae71ab22bd2170c68d05c10a2e2668e171339094e83a861c82f70a2c0bd825285170a2c129824122ee1a34366916b0a421a143338a530bbe0c7430590970706370c540881b0f5a1f3452590c703fa28e218ec0990d0a356452d428b8c9a385c04c42538132193414582530d0a0a2c53684cd04810a2e04c824100121a1432684f31c2e0a2c6ab8a4c851713344a242539c2e293a0bdc099048213340bd420d9ab2026208cc2f71bf102668bb82410012026426b832f09d213c4276868d22d61a14333864d0c8e046452d8881110a29b41068a7d0ad60a2a08cc2410986026604c8a3d22ee090400484e5065e13e427b916b04a6177404c868d0cce2a9c45488ab15360464106c64d041a45e2129c0990d0a2aaa106c409230d026604c800922ee1a34342820d14e613dc27c90e916ce2cac40c87c31bf9083604c8241001245dc346916b0cce177449c84e509ee13e4874832f103620643d687c3099a2ddc86a8567063a37f41068af281330904004917722d61a1c33382531272177434684f921d2206c40c87ad0f8613345bb90d50ad62c9c57d809916f9094e00491770d1a45ac34286670c9a191c5398b7f09ee43a42b5825316cd0466554856b0232378218ecae302fe2ca2170d0411e310b5626189ee85a715ac29c4241801245dc346916b0a42193417085dd04820b4c16a860d1b86206c89a838109610b5651d84f709f22a7c6ac8a9885a7090416a8008848300241208aa109e228ea120d1770d1a18341208dc3001213c4170916b0bba148440d84a9226a2922120c0090482113c8bb82e122d6177434685210cce298427c82d321d2206c40c87ad0f8637f45a08ad30ad6173489a853507421e22170c68500120b845a184f114c90b86342800914ca13dc27c8b3b1ab22c62129c2530b990b5652484f709f22b446ac8acc85a713c427c8b14851717346f082538686206423587c31bf509061208a6109d2297a120c4f109ee2cda119cf9b0e5908360bf8b648393131c4e340a788fe0cba004c0a700121a144d8417f8c223c8a0bdd02f1261029e00481c9014e26ac8bb916b0bba1a34333856b023237fa055c611210a157c0e380aa8233))) (q (q (ReplayFast.packedGroup 6 0xd437c88988ae719f436f405380be15cc44c85ef0af2014c492457980be233c34682f1104e017c74c826705fa23022b9c3011c8617ac17888270c1a222444581ff04ce1f8474c87730d1a1a4c6d88897160622522a5c301211d152633e8e5880bf15cc2a5805f0bae15242bc84810eda218c445476d8af215cc02f85d70eda1a144638813071e130c46448138ae617ec6c3476d89022dda342c2f50b5115e62bc8481113915e602f889f200e203c3e285730a92221c2eb85ff006200dc2bc82450c3e0fa41e045798bf600c401a86850469152602f85d70bfe152444f856385ee07f42b145498ae6152c02f85d70bfe00d401b876d048e12044598b45204e203c46587c50be6415c2a4454b8cce19cc338854b11d515ce423883c80bf22bc2bc85e3110600dc40984811146017c2a288b711ea229444782f90d1a18346fc405f910622944098883111e120444188eb00be0174030806310fe07ec30685790d9a017c02e806100c62cfc2b9880f0f5a22341d18d531ec5223659f880f0ea215e40fd85e31106086c0d488b690c723844314813890217bc2bc85e31106209c451888d1026218a446c883118d15e644188a1090222bc469888f111a22a42ee88b7114a23ac2bc88ef1bc2205c6ae8e4f118d22a645b8031006a19d44548b7d102e1bd436c82f12122395a454c6d70d1a22a2457c88311e522a6446805311e916a60ff85a8914312044508883115222943b688c6915319a433a88be914719d445b48a1910623cc36b80530bda234a441c6d710ce220c02985ed099a20f2441c88311461a344344883902e357426688830902228445a8e4f1189220e2648b1f1105228e26690e9006200dc45788a121ca228c2618b4116f222a25bec031006e43a46e188a10c1643944514b798802220a2bcc035006e15e2446c5ed0bde2232423c4cd108d2dde02f805d00c2018c7b14b6f884235242728e8c96cf002416b86be9127226452188928a9700d401b85f30a952d962ff861c96c717ac8ab4b05838e2c125a8c38f1b4d2d165c186d905ee22ca5a1c03b1aa12d062708768950b14845424b3b82ee05cc6574b3798c605d46254b13868e36d2563c8cb1486233a555c68f0ada2c4a551c5211bb21d3459e474f9ca60bcc3a74a9f8d460024135851094bb0cc46a94a438d063bca240c26b058e120251dc26705ea447a491c36d2289241e037834d03a100e601480391eed1d1e73c8009052d04662f281188517059c0968f508417220c4f040ab8416269c14589a30156267c4d08d5909762692145c20b134e0a2c23c89a0851726cc10589a709ba0a2c4d68923135e06143a389a88517082c4d380ab133e1d1c14589b10bd62684794830120be22ee263899c8e8f082c3a389a68157082c4d380ab1346248c4d7847d120e29744d688bb1355241e10589a71366138449189af0156268c23e8185148522ee3338923135e26cc05589a30d2a082c4d3847d09c21da440c87c30d56159c4b486470c2222ec2af81c7068640cc49740ab8416269c4838a3b14ba26ac10589a71366138433386470d1a1da440d88190f261f0c355856712d224bc56380ab133a26b41f88e2314f740bc4d24a5d8416269c4d984e10cce1a4c49189af0ed220643e186ab0ad6290e4d487478d061d1a51dc20b134e28ec483c907135d28ee10580a71341248e10589a7120f19f43a3c9b109922682105c20b13650a2e4d0864d0515082e326820b135e19f44d8828b1341082e10589a085a715bc2ff85dd0d1a36dc40d8e9b1d1e1eb478b420b8416241c4d442898986269481790ba84170b4c4d186a50012260c29886890e8e12a44d6894d041617842e186130c222a444cf8289135626940fd90ff214a1f22169c64d08f6241c4d482d309e613a44cf8d571349241e326868313620a2e261828b13490b4e35280090cce14c40c28689135a082c3098611133e0b4c4d547478baa15bc254894d1ca61ef43d687e7100226cc34685ff1e32186c316c4770a670fa428a420b8d0626a4254894d0bc200244c181a90d9a17ac29089a10c96192429986310c5a2bfc8a7841b0ace3c044cf899d19ee1d1c46a860b07060cc43e48c3719d6082c6ec45338d0626a4254894d0bc200244c181a90bd61b8c17889a10c961924122809d071a0a244ce81fb120e39921ecc5c70b6e0efa09fc147032902ce0268ae1018a02fc59b80b31f062e845868aab176a2eac1ec8baf0636153c09f8ba50a662e9c076816712460d2c1f28f7492470f645d7845b176514ce57083d9175e0c6c54f8ba3176605bc22d8fe309a904fe06280b3166e3e0c5868bb5017e2e845558bab07b22ebc2a785330082248c09f453395c214a429580350a66243a09fc0b3018a2cdc05f8ba115562eac7c18b0d176a0f645d7854f00822b84329865f0a5214ac5d38a3b006604fc156846b176622ac0b581ef14f614ce2998ba8947703140598ba7166e297451d80b3018a2cdc7c18ae1161a2ed45d4853317461984294864b05562ecc5d682a102d60a045214a5d974e198432582ab17662a8c14e8b5502d624b23a2c7450eca0b02059c0bf01662eea1ecc3d90a5614b452e40b380f602ec0594b0d86fa2c3259bc0cb17f12cce1b08dee9663289c4f284c314052b460218ad0850f19e41434b2d807e00f45f94b2b82722ffa594cb470ad6) (ReplayFast.packedGroup 6 0x1f3e50889bd07da27423b0c6770a6d1d4e1338752806f00dc3b08d528ecb256c17989908ea7247c5b1867d0dfe36e43a9424d83fa0bcc35281a90e9e202c14387cf049a108409a82ed058a1d9438d8eac8ea719f436e85d31386159c34e81fd05e61a944df81a90e9e202c72982870f9e093412784210fa604d41768753058a086c7fc8764948717846d049259b722c1a48fc549129d245653584e509c2137452a4913962a135c2728a56922333c409a8c8c921f01bc035849c9217099c831456585c61fc21c5c5650716428a484c1930322242442b84970a2618d2484c193032222a442b84191e6115a613582cb054115462b48e5288a31a443eb87c31c8a154422886aa91fb19ac3de87c30a6e1ab40d282bb053923d683c881a91e707cc0fc82a091df099c54248eb957a2b1433d8b4e8f9b00a40638dee873f17643e2839f0f99209e17a882691cf10d409248d18bfe2344828881a91c303b40b9815a91bf14a433f866491b309ac14e48d38d3215ec460c67f0d7d189617f89948b0725844cb8f03135d11ae09e8f9c886f040c15d829e836706cc5e743e783d242fa1cbc2470e9d021e0e68583197902163508615218a377c1a78e55039e07b4092865b086e0e5c70883e706fa035c0428071010e3b3c48485f30c49049672a8ddf03da073c1a786a10c2a4314460846b225e04940a2839311560f9a467c24720dd232e36791529193159c37f45798bd2102446c8aff0b1615e4782825e918f1aec18b48c583ae09fc768400d801a2b42455c00d1155215e00688568d0f003434348c1801a461a31ac00d0c6922fe0068ea2917b003482948b9801a442220ac00d082922de0068a8a916b003448848b3801a3ffa457c00d17f922a60068f2e886f003421b4255801a0952452c00d123d228e00688de8fbf00343ef47f7801a1fda401c00d1005097e006825e872700341c948a1801a37522ccc00d0b31227e0068d90804f00340134071801a01c244ec00d1b05226636a8160846f08dc101815c841f30fc1078cf289a313442b04897801a0dec702425184b60942443c5e1110d17e636785f8851703b41454895818a2aba177c69505dd224e8648a34850f178414347578cb612023a7c1fd0e9d06560a081948a73170c29c452f8a5e1d5a0e4c4c903911d7e179875e906b04ac41a488f81d62c3a080c273020122360048b22853b002414e429f80120a7a344c0090d11192601d8cbe82931924325864d0c8e0522445c0091e5522260048dae910f19bc822438d8bda0e32441c69317d121fe337909c900b002440248758d9a2c923e7c6790f9d1d7e33c875e90db16ec7c548558d9e2152434c66b1de1219e36a8d8a90c71a34823428d805e0a3242ecb0915c1211e006837f03ee245241ecfa70a1224742cf483581d204122a0c0090a8120b60bc812b01d2116c1a48f7e904f1bd46ae82671dce168c17346c98ae21b247774825904a12fc25d88fc904b239c264890a9027310c1d58d328f17011c02184350d3611c23b6c68d1e2644123a6ce171e660e3c8178ddd17da0dbc1b88d950782145c2fd900a87c3100c67483df1db23b2a1c5c8d7115a10142f6838b0c2614b42958ae11fb60cb41f090e51e6a3e322b2c00d11ae22b40fb84050c260e2c48c83dd1e1a03541b98d910c96197c3298565092a050c237474782963e143a3869b09391d1e0a58ec88543002415046fb8b062aca001c365088a000a048c21101211be60068fc88dd3400c50a46c788b6246a345c167023d0d2638b878b016200141a4462386c600bc06681390df506e6087802300ce01bc0dc800f2141167e0b881888b0303dc3e54579801a064412f454b89e613e4534448182961d1a1ddc69108fa3c621d1c0830d8d0a1609e80cf0e01098e06b8ec282bf01f40af8eaa847304c408f4163801a01c40b181f70d7d085600680e317fa058c35f42138bd2162481242059eb60efa031c5810c5501862da85c50471017e2eb8fb880bb3c0c0d484211015014e6878c3b042a33b201bc679050900360068874806b17ac31840338bc22a8a018c61308123bb2006c037001a15240188868801b2094413800d090200cc01a803700a607ec2f081a9040a0e8a01ac8bd048e2222019c481105a0174006806104c600c4019803500be225c6768c9305020b44685405f801a00dc029805d00c2098c01a88da80a7290c42e403180c20034031803714861a942cf868d0902209c02f8033006a014c0188245048e152c449888b111219ac2b78011208e09f413f8c8e80a700344334031806e290c775885c801b017c436800d00a600cc0188e43040a084c1078c3f186220b414083071879084e029800d040a390c41381fb006200d461c8213105a0e8e52188270c1a217441a83a304ce1ba4008867d0d16202a1d1c827106a443c4344205806200d45b9400d801a0bc4794803780be21b2006c05f001a21b2008c2671d310036413860d00a607ec2408a4300be003445c8ac71e06099c3b98e991b621a34349823f12262c14487400d8d9a209c306805303f612040188035006e17840068579105a06a45518c39074633e2006c011001a014c10386cd104e18340fd84810bd60814369882d0bc200c401a803703522a8c6768beb0702188c1dd4579904e07ec30688b5118a2cf4374874c80a7017c0298f290062)) (q (ReplayFast.packedGroup 6 0x276426189ce96fb030c0678c6e94d3146c53448c1996233940bc8c648c0f031c0648d14864b0b2c2b48607064a23025bcc5d70bb2271a460cbe71d5e23025bbcca902de33525b9cf6900e12cee84989bd8cfa26dc0e489bc94d32cec1f58a6919bd2d9e30c8d32969f0b544ee4b459272130c49a4a439ada0f0486c843b06ee3862488ca4312212cf6168831682c7036c0b14b3b928a24c4265893a966f324c650861919392cce2db915711610a4e00482930d7d2c9622583a5136d2c8e649844b1a211be61149070849b093437c8c5b02da32a2212c37b08492c7e6f8815a9243185c2958529124228f237cc1690df1017602e8b1f02d2059c6264b1f98ba05cc65540d581aa058a58ac58700e12c3e6738cda851f0a3c6f14b0982223ebc00d8d8d07b1231607488c494e7132425d8a72960f40e458243918782007c1c8901c960b16dc2e383b6960709ac14f4ad191660a7a564c37720292aa60378aa8958f01a403284a0955301ac2504a85926a24ec264894483ef07dc2f84a55931e285417a89a6893f28c44d782f5132d027e24f809e8fdf19bc3f78aa88f9f185c56343f194aa2a121f5c6170f9e0fac1f889b4958f3de47ae4ac586e20d5a55ec5fb07790a8613582a0956b07f47be4ab38a42148c5ca422f8baa19ac6778f18844308bc1104aaf97322e745c94aa38cea1582550c1391bd92a165428c83025e322a1eec39307b9290e0658a42922324445214a5582662952488c0cf122122560b78894951701140f58070950b04d4099812b195917c602085f0899f12ac2674a6b8d3a2d9a534cc7d02da32ea52ac139025a3212521ccd91d1231b2491c5d70cd22a822dcc5b90b960ef248fcd9b01c924460608c6091f7011c1b68070917703b40ba8f7a824303a409048ab807e2cca450c17700f2056a311c71b0c4520b62f69154902713547368ebc90171c94585417b89b205ea3fcc0ef0de50a4600482910cc91f1e68181d71a151d4e0a286868df3059c0b58c50849b1be41268b368df331546518179198d1a061ae83c7105919f640983a9074a3102107c7b707960f1c63d405380a62dcc10746399caa276a173c2f703fa179431c82e68c4b053407086f88c0f002487845998bca1a022acc0411155042609780e904fe04222a1c36b03ce1aa47fe4001874a0d8c06483fd0f361e643c0870900023eda06ec1e7005604d47634055876603741ba81471fca40ac02a8071003e06dc7b0421d8336156402283790a862e3c10e88a11f6115460a7849c8a931b2c713424d82d22cea02ecc57198605b465240378f8e189416880370a9219f430385991b7209344aa89f30bb61a7402e424d8aa236e43e38549006e0b44312824d0c0e166413386d108521fe434e87528ff31a544ac895b22be2a1440c47538aa21a5412684291b7215246b2803705a218943e386070b3219ec178867d0bb6202c00889768aa336e42a4803705a2189412687c70c0e166433d867d12ca27f451085db08521544514869900b9154629082670da21a5c83985508b3326cc4a689a3134e457c40d87ad0b321ed2303c7c71aca0bc45b185490cfa181c37f85671b721d4a3dacdb91351181e33e8c13049a1f1c33d862505a200dc2a486d104ce181c4b28955129e10a434a87b512ba1a644698bf512b6159c3fc47b58d2a10a429187030f9236e48b9895a8c0f1f1c33e8c13049a36e430389c914421c1619887b51aa5181e6dc81fd0c4a176c3e382670da219f4609824d006e359417885ff0c0e27cc4dc8521035239943e484211bb20bb41c1838502aa273485789ee8c0f18942ff8db90bb61f1c133867d1826093433d8d6505e210a434a8e470d3a1bfc24c880b137e218438285231432161c45181930c0e274c203851a8e0b07f436887f10e0a1dc443a88cb05da274c8588a009017099c36888ba8f8f359417f899b0c4a17fc33e824d006e359417f86dd1b7217dc37f89850ace262c4c888d5125a1f246a49164849b359417f8989049a15244a9424d849a26822ccce530aa2159c40589aa849b166431282d10d3a175433e8bf50ace0932312cb6313ce35945b186250f8e2d8c6dc8a1a8f8f19ec47d82670da200dc6b282f116c6152433e8521145e257c4fb869d0bc2368421487c691f72d8c4d646778cee19ec4c848bb8a4222ea3d2c3470fde1e946da48bb8e0636823e3c6950e051d8e4888cfd19f6319c6658cb307923a1a3a9c969135a253447d89a88be303540384399934e05644ff424d84ce093201bc399006e1a6c6b282ff0a9219f44c489531342179c02e85999b72278a1ccc3991e3e00dc3a98ac8873300dc6b282ff1e3e2ad201bcd6505fe3c7c1cc8985098e00da297c4c114010e6601b84c707323c7c3a94399806e3c7c45d4037806e45a44d34037a2d2359417f898f0f8e3c7c6b282ff05e22d8c2a4867d0da6216448f8435006e17c42978f37003e0e648458598806f26f413381fd0d3619f450687630352290c1988421006e0bb415d815517ea353c780841d0f9e33d248fc9bd098227fa489c04503da01c23e3c5491b72256c5b1867d0dfe45a42b3895f12b2304c48f896511aa1f1c7834341924643bc1a0480b8d322fd202ec26705e60172205c4fd1225101e205840700e11bbe05686ee8fa72ab427884f9139d0fde27484ed13990fae1fb83eb13a9) (ReplayFast.packedGroup 6 0x198c32a81b31dd101f627f815500c20be44de85d10ede2a5a030c2f9201a13fc105875b05ae01f41028e2f1af606ec843857b0b1e22cc848823100c22af41d18f4e840b4034374838f0bf6081455e475b89fe1d6c50b89f109ee24ea3adc4ff02aa29547b6875b1a56111c64a42f982aa13fc53482f91cc22396472895885f313fc53482f914c628fc6958f6d192a111c4f04a6389fe29e2472ca1311ca298c19784f7167129e636a90a30dd129a6105825b167928fe48a8b6d14f213d459748898ade22224f2c0370415247648e8e8a92b3284c19789bc836706cc46c41af858e06bc46c45d1942a407c4ac407d80fa1f2c84580f10ba11dbe50a876f142126f65a58ad5151a0bdc3ad476f8ce6134217cc9bd0ede0be454449bd95862ac417b8a828edf2a3c1798ade8eb72d2c56a876f169911e623c89f88a7f27a423e89dc836735ac5e280090eb60ae429f857b0365240e4d8899905e6258a2afc5670abd1bde37b89ac91e3175c2ed896291df16644aa48ed8d3a237a474c0091d71202e405873c91bb38c432b8d6a8ba30b1c568419d8ba23ea40ce46298c520c5a167c2cf059a01c2460c2f705f2260a356c66b0d5922e660f850d17c1226e29086d104ce41cc6a948258da223ba3adc75b05b709ac1658e3f0d3a446a11dc2db04750806100802689ff13fc4124859835e0a8a412cce50a1a350227fc4ff0a06338a402c5ef1bc915162dd85c30c61028e05184c909962bba051cb11098e2d6a040c917014640ac04083e28a6b2b841d583a5176105b66538c5902da3312249c37f06f618ca012c0370049105e5c3833116010b6635d8a3e804b00942e38a911f7909767018e76804b0c24012425784ae0974038428f93c6254c0d4898884770b6403840258d3608ec0b28481092600942a282d705fa0a3c20b85350d36002435f856713c609ac4024545806e151411d82f1060a105c2f78afd10b114d601b89ea882f009420b84c92005105e01b8a15006e0722192c9a112de16644a9402584761a6c2a28417004a002416b86bf0bda059401b8324804b00dc24a82f1060a209401286ff0cfe14d242cc9891342279444d896e8a6b26244d089e312de177434240258bda2bf44568589004a23a446e88ed11e2182c27085dd0ce214d2412c5ed15fa22b401b8b4b157e2b6458c8b5704ce138434988b9154916466af8e66882f08ec34d885900120b5c35f8589082e19cc2f68afd115a15140b2849505e220942c84859882e08ec2f68afd115a151442c82d10d361afc05584c9131e24ec50789d112ea1a4c7278d5f2209216601b8305082e19cc11d85ed15fa22b42a2849505e2162401288259086218443288590c1613842ee8534882f08ec2f68afd115a151434d8037092a124c178882505fa21c40128633082e227435f89d9015628544cc8a2712fe138413386931173399c6af9146904b08ec34d8037060a002416b86bf0bda0594192c325092a2a7c412459190ae0c9620b8324851f059433f85e9051e3e4c2c843258c621a6c2408325067d063600e818c804b17bc2c48857082e026c82d8ed30b8a009411a423b8476279c11d88b90992284245cc037047628b22a2c037152d0a3e109867f0a8a0a3c7074825904a215a06ac04101a91ede2eb85a884770c2411d455794260cbc575434b86360d6c1a544238a12062220ec1f3045a0a3a1cdc4b7073622e21c8c7250e7a061a0eac0ed03a908ee30b823b072228f42cd8ae1065a2c1452584bd16f63aac4de439184762b84196861706f610741c88a6507b2155a1c8c61717c243b45698503184d08ee1c8890308460dfc11d44d98f6e2302211c9030722108c30b8fb52062427c0a28db91f7a35648178bb71a9a29a226bc4d909ad299606c8ae68abf157c3e747b78f6e4582481c42307223ed45738b0f1726082a211c39106f612940a781450c2e108c6ac816116ee240a52ccd59097927fe75e87190e4a0482205c03707710e461858037083a1a6c24989ff14ca1b5421a8481150a1adc770900d081629641c88b3a881735b41268ed908152a161838037083a1a6c24982f10d7e2cdc54b86670cfe403419e8b67089627844f584e509a127fe01b8a8489b3136450b84f113fd136626c84e51415298e509832f14c5167e05f859e907b033441e44d18bfe1342467c4ef1c751a2e2ed88ce83ab04b434541cb83aa072a18ec4ef06392b260958ed494ef03f43e5412182560482521c14715c51d5e32a87568f73180c3dc421586f60852445c68f111528ee33a8a3a85a719bc16941ab83be06aa1c8c6d514860e4485644d79272251c26b893a883b185c20e8a6494e726844d384c9136129c66e0893a94cb00dc7de4a6194c229dc53884c314c529865398a61097e299252ccebf0f95102e25b8ac9137905ee52c840b02f5243603888b311e5240e49a8939097624ea20ecd59205e10722c8c67f0b221afa412c82511d2243426189029727140c2a54b679a6e2d9c68848e180f22382550c0cb03c62a82161c50f05852d7e8578b5f0969152e69f8d451a35139e84a853687ef139c1fb854b139d2dce6e28dc916c91d660688759122d03960728b72970b3b9430f4b7796ee3324658817519c92e0e06b8dac96ef2ddc0b3816b197d1ff616b83168f6f05c40b78c52841f083c3fe87b69703193c15c4b7f9396))))) (q (q (q (ReplayFast.packedGroup 6 0x2b8419681c9160a02341bd806d001a3e14059800d15c238942528293028a2f245e8844b0b5e308a0e4c06d06220034294852b16320724263828d04410c46046806d001a192c2398fb51c4a0a4c5ef8311182a107c2128d591e1212f2188c00d15c20e9428785568527003452d428d8a5214ac7b84221801a27a20e4cacf001a2712046c06d001a14ac294808d11722c62046c08d00da00345ef8b2f04150236036800d15c20cb4294852b0a5a165c046839d160a10444168b0d14da23dc1a988b912020724509832f168e2c5c608831b051a0d1c059878317b902360368a4b11721ba2036ca4b00da14640468413082d0236570832d0b8e16dc295852d052637d45758653001a2b8432f808d08962f2c0a5822120510a4e2e3865f09620034149406d80da16fc2db862b15c20cb4582800d06220a4e14990ec862314640368ae1065a2c1400685c716f62a4456382291d5630b429a8ace80db003428c85bf0a5216dc2958a5f00d90a4e00685290a56161c7ab885d099a130c57c40a395c2028c046c00d011908a68ba8a3084432f1423a41c9966e2fbc0f18bf0814326ac4ae82f7144d02367ab90ec80db18c42cb400d80da24140368057002a003418982d7171a20c408880a080db023400681c90a2601b42db857307710726046800d0ca6192c35e86250d8106fe0f1846a8147111460f406d801a01b40a78025011a144c56b408d8b6e455c570832d160a105a036ca53001b0b44482806d0ca6192c16886bf161a08841bf8a39001a028c0df8e91011a052c12f408d95c20cb45828b55011a24845df8b2517b506fe330829f053a052c0df40a380da194c32582d10d7e08841bf8a390932097a050cc0517960a0c5f5408d95c214a455c8ac1156d01b6524800d118e0882006c22115c20cb432985c70cb216dc03681c90296003458283d91e6a2c3411482931611003600685b722ae07240518220801b0724329864b152608840e4814b0ca6192c036849701aa02847ca85c90b8e023400686bb1499072603682210ca6192c0e48b07161a0c4220bc5c70cbe0b6625888b0839301b411080250ca616dc325915705b21e5420b86bf02a208540e4441785b216dc8ab806d161a072659586f9039214d44db42d9844201b424b8499082e097c16c441795c214a442042d995c214a42958b61185a188c5e540a1892e1264329864b0452058c00980a080db0884036837b0b360094329864b05b2178435f42d9844200942cd806d06f612740a282d881473e5454a406d8b6e16fc036862f15c20cb4582859b22ae28f40518417169101b62cd8221004a16fc2db837f0c6201b424e49218a1e30622cdc221151216dc8ab859b1f2a2dec295852d004a458c4904a8995c20cb458282210b363e545bd8b328b370884295852d004a458c2e3865f0b6e455c2cd84b1124314ac4588b31169e100c1fb8b1b16fd188e2258f568b3716dc8ab82210a5614b4012916315c20cb42df85c90cc218c45828b39147a248435d859b03da07cc4798b2d0c463aac5444b3995c214a44f38a1b0662270a012c48f0049105e5708529082d188e5708be118322fac5e58bd71802077c3118f9e966f07640eb8bf6965f143460e4b2b95c214a487989e0908321844258331108124064808b2b17b92a4e54986be965307cc14e4901827a04ec5ec42218ca6192c480419d8442067258cca13065e2ca23e3c01500ae043a2c7c2c711b105b67368ac882d3163c3e3416782da059c62f81731959059e0b48167189d2c56696850b1a512c4e86586dc962300740de4b0f8c221672580c06700d63dca57dc0f10f952bbe35182b895d736541a94adf9f6a2b9a3e8c68d0fa21aba47cc1db115511c634d8a7508e116f62de88f895b30a0468541a18342437236fc5c70dbd2b561e0833f0eb241f2569c6470c9a11ba561c12d16851aa635490d2810b14ac04245858b0a2c5255fc3670e0117860a8849c843706a42f0821a957b1a5c58941139eda044c21e8d6c84bb09748a3491985023242273c5d509cd0206309891712320202558c5230c12232a1eec40707b92abe20985ed07792a961228567216508662ed824703f60862117c56f045d2a3e0ff8e9c8b0f2abc5cf434d869a161486841cd8d32161c0e648d791ae20521a0c32306812a3633486aa91c71b44133867b11c52a2611a8304950b1a3487446fb80e2097c37d4a83868e30823f7c2670fdd29f634e8e61090235523fec09b157914960048e371b9e1ff424c8254885f149421787f094f318548324a698ade394a531cd2d1972115c69742ef84ce0bba46bc56711ad26f62b6892292b310a476045498cea1522472c24716e51b0e34c867f0d8523865a9895a8b2316443f0488f9cce219e6af88a68edf43a46af82ea8eb7036c1128a7c8e6f116c69341cd839a3eaa2e1c5bb0b8618aa2e5c5c10b960f8a386c64d0caa1afa36fc6d50b76170c1c790768b1f07640f18d008b17096c84141f183e206f22bdc58d0b1601c227fc37520290246447870d0121025606781e301290e8e34e88e885f31a745c086c0847b098c00f8fe88463343463a823d1a09081613f8afa8367238439b8fa280c3018432585b70dbe3ef4030807d8b6e16fc2e385c910cd018627f89e509fe01847de9017096901867de815509fe01843ad88e505ae01f451f83950962) (q (ReplayFast.packedGroup 6 0x53410982ab196a2c8441a845b0e36344c39f8047031202ec0e1823b1551084e0048bfb089e2c8465a846508d209ac27441839a3214340a681830a3224ea0faced918dd04360b882ab021a32d20e1c0cd017e34542ac8c6e821b05c413a810d192605345858c930266053439387250e361cf475e82c31646345468d81f5112a31bc61d80831fc905c60c1814d02e20c5c1788155125e063413382e91c06204440f81c3128a2cfc551893d12822bc449f8de1128d070e13a8db90952070c49e88db125105c60a68183062e24b4497892b128e0bf417f860d125201b44a2414d829a32d40b78d1a829b346c0b8816b18de333407b808302b904ee15a8168825b2fec09d8139025a04cc68c8d0b196a324c0a4c0ef055a0ac4154814908ca13a2084c14d1a16050465a814f1a32051c649806b01b231bc68d844702f2115c0b684d505021c9c676871b1592042413a8d0f1b1e08b458841f983f2227a0fac5030b3d054e09e854281b707ec12387b88137064c0c8807080cb106c725405b891e1a6c02d87430c9a2b6c3628065091e016c36281f50d361d0c3268adb05be22dc3ce40658c66106420d889c80b7123c04d805b0b2616542bf89091c6a147c20d88b7113a048c032409b88121452032c47102a641b41a9405b8032123c3c58b631161006600c805b0b120e3200cc065042601943c480450032010c34e805b0b12159c20984251e3e123c7ec8be7057210041328add10e2214443288611096210c33884d080cb016c78f841304ae1654452851f091e3f6403281650d3a155c35b80db013616242f0831705422e3c20e82b884af2424187914f00b6162420980191fba0cfa109c2d10086011417c405b882617b489485c3155e0edc109805b00320cf412b867f1fe1084e484821284af015c02c805b0eb5084e89484130b862abc2f683b70a3e126424b825700b200645f3875b0425095e89484130a3e126424b82570b862abc2f683b701b6228c0f79025067a007c79d479d8d8a0c5428f4775888e121a231c15909de0e1c2314143828617820b6c16d09a9085e2f286ed200a085a3a7c04315ed0f3e1e7879323051cee0128e608c1f0bcc00845a18a4245fa20fc5fd1379093e13382f30cde17fc34a856f03521d3c43f8887050e08bc27381e3049e107a2cec6690d1a3c2a219c68d11123d3218ec4e505ea2dbc4138807102e356a0c0c4ef070e183c0568e5b03fe05642d0831d0ee61dd43ff80cb1b621e4c39d84330486233c711818103ae0d7456143799826104c8a78683071a0cfc31986111fba0de400f859d00ce36323cac2f3221d02762f586d318262ef48a78683013a0e32318c8b704be18c23abcdb914311346291869712b21fca23fc5210ade1f6a1d6c11912ea0eb47928972875b09444bf83ad22a225aa1d6c11912ea131c4b742519e22046649588cd12e2260427b89690f3a3bfc08c897b22ce134440d82f705ea1eb44a489670012223478781a512ee41542b3856f0dfe25f208cc969130223344b886950f3a20a423f81550eae25b43058bb910361f6408c825b0bde0eb44be8a3b12ce0b1c17e8e1d0ca625dc0c88250823323344b889690c161a543ce8eff023225223abcf15215e25ca23fcf1512e61b543ce847f12da25bc1c5875688ff25a446689710d2a1e74414860b1772206c40b87d91aba1bd43ee894904b617bc1d6897d0fea28ec178896705260b1c70e865312ee051c128c47f04a225e21d6c8cd12e224ac5dc84f705a22bf44b783ad12f11d5e266896a8e8f09ac6bd46f985ae194a376c5e50db11ba63008dd8892b0adc4fe869114651046004869b05ae38c435f849510ad0806101820087931044481434981860f241a446bd826203a426a84471f2119e6246849104bd0a8618b82a1060919967e08d268cc3408418b44d989b22dda1f3c3e70571025e45f819f012e08d231dc133031d18de89a863b1b8909a61348ed0872718547088f1b069e18dc21c83928cbf17642f3895e8cb33d4c3f144d99b5a1362329c25b149d188657284f914a110c621a840908321a8c78e846f06a6048c218440d83c61034162400d801a1882325c00d14f90a460068290874700341d1462f801a2162315c00d1009189600688e8833b00340ce4623801a44322f0c00d1f8517260069076843b003410e45c7801a41ea2dfc00d1d6516de00690ac8b5f00343ab459b801a1d1a2c3c00d153d12060068480813b003404e4511801a1442151c00d0545022600680888ae700345b44563801a2f0a1eac00d07a90a5e0068296854f00341534557801a3eb229ac00d1db514b60068edc8a5700347354529801a3b82287c00d1dbd13fe0068da289d3003433244bd8bae44fa218c087116d10962f68f2c82fb096c17e817c883f10c47c744178dce37fc34a89f48627175c2f189c286230c4c4a38311126e13a449c44119182253417a894a87b3268c17a898a875b10a45414313862227f42758a0a862313c427b89ee856f1a343764293858e2c0a146c00d056d097627c84f7139908862ff860b13a907262018ad48373183454741af8c1a0972059c6791135028e17e81ae811b0eb427f407d80d606e2036c5e50ac50036036800d14960ee2036c06d001a2b841968b050a26104c051406d9496105a006cbe1001a01b4046864b00fa3ef47848f5e811b) (ReplayFast.packedGroup 6 0x3454285893a813f01cc66d8001011a34640258cb5013e343c49d80b104fe0c3468540b1820624b459088dd08fa250a04fc0730616336a046c08d00e6336c0a78001181634542808d1a811b000449d4073825a02340aa80731a320534000893b0976131c26489391262251425c8f1f08e502360a6893480f7052c15680ef17162f4c232862480e70534000850d1275013e03d8262809705040258d150002302a026c69b0d822dd43f4404b809e05040008ae3187606540698c6f00961c2c7fa404b8ff2324c3b3809f026a0aec13f813b0581000602680011a3204dc0258c92800301340008cb5056602341568072811b01340008cb517f611a423284e900122e2c039cc93026a013e1558d0a809b013c66d812d00e613f40278cdb029a346c02680b118de12ac0aa808c816302fc48e859e809b013468c80731a3612ac0aa804f19b605340008cb509fa023463780790b3e0f3439e8d130e623b5c073815a811b035c5af893880e7146c027c04d1a32144c68a8d1b000232d402784671a260f1c1ae803f091a010c27e80730956333481d80b11926404c0158c6f16fa02341fe906b0f32074c3848fdf1fea30ea039c04d1a32144c68a8d1b000232d402784671a260f1c1ae803f09fa01cc666903b192600ac058901316fa0aac15a8169011a41aa058c62707bd01ce0268d190a26345468d8001196a013c2338d13078e0d74246844f028a05545db80b11fda295c3df83e10efa3fbc03940b1800232d40268d19009e119c689844f1a36144c68a84fd02ee31bc6e38ed91875013e0268d190a26013c68a404d800232d40268bc51925024e1be8912809b013400082ab196901362238d0b009a024c085827f013f0c2c687408d873a0ea4046409388ee1462026c4770a32342c0498c3b088e13f439187b10916347438f8749000232d40a080d9009a08341be88b51226074c0f98d0119da00f414081ad17ca39f42988d11040e0ecc816404d9a16024c61d8001196a111c27e87230f621eec38c8731009a1dd42278af5199a03ac27e8d1b0956133c1ce80d1114231ba049c44709fa1c8c3d8848b0e361cfc390876b041a024c02680bd0eea31bc227823d1a36115468940939a3a000465a84fd013e024c66d409f829a0622049c37d116a07cc5538cec8113079c45540739fa60ce4688404f800232d457a8ccd1a363c8400d80fb00e631bc1e58177009e24ca039c0d3016a013e74983108097070c000c0010219001e40581888003001c0008514800b007c193809e8003001464981470002333407680071a2a13f468d81750956024c61d80d900e6344c027804b089e02c404480d0816333342558c6f16fa06ca044c3711b321a1c03d8089013d013e68a83cb03e9012e0ba80ed1fda1efc3e087290f1a1c5c08f804f00963e8c1fe8c6f073a0342039c17501da0d741e3845b1fda1efc3e087290f1a0d2408f8c6f00963f9c0684005800233340038d151a3605d40028d13078e116c7f68e8109a900160008ccd01da001c68a8005088e346468d81750956024c61d80d9029e040c591812b0d0e022422784d522861cd43978c6f00e61dec7f683c30169022619083771e820d540e68ddc800b04ac0008ccd01da041c39187bb000e345427e8d1b1d76133c22d839d074a344c7e88d108003001c68a80011a2200143138c6f16fa022481d8c93025603a40c5818318763f5c68d86811a261d345bf8db91e7d0226044903b192502261e180071a2a189c5be8c6f000a0004688803b09fa2fec015812b01d2060c61d80d920163f5c08483af076a0e741f18d1b103a17140bc836d064223ec29581d3089e41ac0b68f3f06d206dc68e8ced03f22b62002c6272076324c68d80071a2a31bc5be86811a260004688903b1926111c68c8377000e0c84002844f1ff63f02002c0011a223cfc6dc903b1926346c6378179000e34541e584fd09aa1cbc3bd84fb09862512000c32d20762c8c81d8c93000e345427e818b000a3b640008c3a800b001c68a818b01120d8c27e8c6f16fa0ff43cd87970f021c441998005016205e468d418b8786404c63783cb1a35060e7588ff481130e741d3808c800f13f42898d1b1a3204c422b80891a2211141b288bb199a07543d480070f060e741d5808d9fae30ea044cd1b0a26346422b84fd17f6023419081831926111c75d818b199a0dac68e83b107ae022435e817904c631ba0c1c08d0642144c68c8d1b01c213f40a388fb042640ec5938fe9199a060c45d836b1e7e15f468e42139a36144c68c8457026231bc81d8ccd0956450a046cd1b0a26346427e8d1306be062c649903b1a36144c68c811708da115c66684ab011a12d44f741d582f205d463786271999062e22b844701d21eaa086ccdb029a146c0868ccd01da336c68d84ab031630ec44a8077163d062e6668d1b19b6062c0ea8f3308060fda0eac4fd19b633347cc8cdb017e0344637418b89fa113c0ea87250315024e303807707521c1c0494183889e34642228d1103062f1465a8d1b0a321454236903b201e333461d84ab00ee1ce20c1c18303872f1465a4183829a336c81d8171999a05d468d412d999a043608685031a3504360b88183021a05345fd892d001204b464985af054d04b60b8810d055632d40a6812d125a20d438d873f0586345468d813303060dec0b88151021a))) (q (q (ReplayFast.packedGroup 6 0x28ac51289af069240bc503842b06d2123c5188a2b0bae148c4d78a330d26152419f899686d31b4451285231dfa304c5198db90952265c3338693143a1f3c4b0826717c50d262478287135e1b445158a250bfa148c17389c50bb20d242608db90952281c50e87cf12c210d425888d503fa0e042d94349891e08a219fc48f14620b9c144c5870986281a143c2e705120a1c5168327a24a40bc8604287851226b43688a230d1e148c173866d050e40bc77e8a051b7212a44ca842b1436257c1338d68850f0a2417389ad14461a3c4e191151b7212a44ca8a1b12be1bdc133856b050e0cc422180b285130b9c23b8289064e0cfc5138a290d1a0d244e086db0ead0d26514868d0da20b9c2478477205e3bf45018db9132610ac50c87cf0a421fba19fc2e705120c9c33684770a461a3c2b6833f0d561fec092902f146a3bf4505890b13350cfe2b6868f05ce0a24193866d08ee1aac40087c5067e27242ec909913b604646ac81ff1562282a19fc56d05ce19b423b8124864f11dc05589b113561a3c609899d0db61ed2144c2e705121b5c1738327166240bc26689c0864f0b9c33684770d1e15b454684cd0ff61bd48038327024a4322193d02f0b0e2612173c9ed091e27a43468477064e27ac334833f12a60b9c35585670692279c242859c85cf1fec6ae86f505ce26821a4c491091a06b4193834913d50cfe24789e9064e27ac334868d0922123423b81c5067e279c2f78aff1396182c6e188190f861aac2b383498c66035c2098fa4867f19a417081250b3a278c2b38e2f20210c9e19384a912a50c9e23b848f13d20cfc19383ac867f390c72089e705c2278a193c48f13d212442468989008a2684346833f19c213e44f389cb054706b48994085869e0212131c28f081503fe0a282628163159c34583ac808b251c1d68045125202c44a28599125d01161d6892f054602c44a280ff100e10846a4880f128e393c49680451282175c31b90e90c7e1a544538937095a161c49c4045928e02c44a280ff100e35244978a8512861a742108e4f125a0bf40228292854702c44a280ff100e35244a38e4d075902c64a382a3127602c449984e1075a4454496803712861a341938929125e0cfe1798590864f0c0449a8947054624ec0588933006e250c5a0881b0f8a131c4988c0d1e521a0c4a0909b127902c61d682a3127644544968947064e24bc13380b1125200dc18089430d1a223c0aa8935097624e437284c7126102c688a892d125e099c0588327854624ec4a384d709ba356449b42a3806e251c4a1868d054625042f586e305e224bc88a892d128e00441d642a392860a8c6dc893c8547251c2ff868d222a24b433784a9125215bc0d4822f0c5a139a07fca71168a24d407f89410daa0a8c49e85e9021624cc266893108263ccc3a68d9b041d0a8e07f8941126a14c42668931201a104c2008be70a2903fe2eb89350ce6133436c8931126a130c49c8f331c2e03fc32a8663201a1b54193893d125e0bc417a82f7125a24a40dd82a2864f24d42618939071e14c449787cb05ee42242fd8928825b05747184013802604b206bc01301ad026e009809a860f004c20842018026080204bc013012d0ba6009843085b7004c31842cf80260e6a161c0130b090b0600986fa856b004c29242b3802615ea11dc0130475018600980608553004c16740e580260392153c01312190a860098ad082c7004c0b1428f80262422141c0130af1098e009889684bf004c42342158026085212bc01315e50956009863484a3004c45f423d802621b2119c0131179088e00984148427004c45b41f980260f6a0fac013115d075600988a8839b004c6f941c5802609520e1c013114906f600988a2836f004c3ef41b380261fda0d7c013100506b6009825e804f004c0134071802601c20c5c0131139060e2ed80da82e323f43f3415d89020a7a021c5ff170901066a087551a75005e47a8f4c802b1a34241401382e2208400a801302ba01040218017197e05cc66a4171904221e427884f709f2214c4288d59108505b62f285a904a105a63009140829b439c69741258d1a3c4c7a640859caa377c0f6869f0c2a43147388125010a10e424883dc824739546ef81ed0e9e048c203839282771324105412d801222cc27440a7814e11e2090c67b1c5904463069164821b13e430580ad079d042e05486130ae62bfa084c77310363a3206bc679044e2a4205ac1e303ce1872058c2f3128e24bc0d783ac80b3050c16d40578ad2011671881650901005e02b8015008a04446248831002e31dc1418c691186361443882f51071005e00b830718e5011600b82c718e5005e0228c6b0086314c09781d90162005c3e38c4904660482023c12f1f39005e02b8015002e016413a80b518d206f4023822d18ee09fc7a3404780b209d400b80b518d206f40588045008631ac0ec8c53025e011c63d855d185e00a406b8c49024209fc3958c770446000406387cd11560d6c6408b8918f102d613a80b481af09d483040b580ae00547a440b1808e31ec0218c5308b631fa04fc367027a1bf2046c7d3155a282c27789da80e73ed40128d76809700f46d2400180e6336c0258cb5011a05c40398cdb2076324c0008e21077236e401b911509522b7c0e28d1919da111c147408d800201cc66d809f1926023468c81471816) (ReplayFast.packedGroup 6 0x27d430584e10d261b9c40b86f5033a0f6459f903713e5067600c83b90df105fe142817113ee0a0c2f689fb134627e415b8669075a2a1440d8819102e1eb4413898b1e1e0bf4135888d13e6069429085dd111623f429d913513ea159c19683810c2205fc1df82550daa0672142c955134627ec0b6c2f702d90a0e4fd89b9075a178c0b889f713461664342895513160a0c4fc86f9051e132c4f842838bc6268c342898b0b32255414189f30ce22a14446881b034a1eb489c83a10a750a0e2f1817113ee268c1d685990d0a255470e898a82e305c44c589a3075a0a0c4fd828505e200dc5de89f91b0a26e44ee90eb13e50a160088037056d0a0e0b883ad1346175c1ec85a882e30eb44d1911502e223bc4fd427b8cde15bc0d484e684ab27bc4f884bb13b905c612a89f9092a0bf41358f0f13e6175413d856f02e1095617e800905ae095413580a30526048c34e89f1178a0ae40e88dcf01360ad213dd11513f6175c13a85ff109a213c4fc84950ade223425e861d034a033c117886906ce06fa12ac2551372131c4ee42558506095440d804504f60eb46d885a70d4225540c18e5d0c2a2732141c9fb0992277213dc5ff09ca105c40c87c313ea00dc4fc8aab13b9095602284e50ae200dc4fc42139366266c4f682550426259212ac2f3094e2a7410442319cf22d6428f42298d9e0e1c37442138426169c2538892842f15bc491421393da13044e4420983fa099c3af82ed0ee61eb42258d52830b17fc346856f11a206142788a41146e21f443d81a910d2139c117813d057a0fd20c2c8d10ade175429085ff0ae206143648e8f10360d9409e87ad0f8a232c24385370c362d9405a87af07f208244488be4837319b4337866b157506c64338e4c835b262425d898c834f10a429186970f49029e10580a70a7d068e335856f0baa1a3440d88190f5a1f143e188251dde14dc89f8b651e321ab42168365034e0a120c0c26b00120ab47ea85e082470b240da88d882331a8c31241018f4e2af2072c0ad0c1213dc1a387f307a20f4c2b383e90b6238ac319406380c61844160806705b5018e308841900c5036e0d9851a81330bdc0fe8216810b0d3c042812308d9022e86b8a3480cb28a45788a20806b123c01a8065023212a40458a33136628bc4b291151b72266c510856f072d022e03284a9091e022c08c869f0da61204042803505ce44546dc8677013240bc21a8d4709621b840aa85bb07020bc436e80ab0ede06e46b9868d0cbe188204cc6cd05ce123c23b808d02c2393440c88170f8635742c1868d0d5e1aac0f38c9f184a335422180eb0fe209ec768406580ca00d4247808b010a0b9c23b81190132088406d8a2d146226c44ec866d0d1a07fc6e287d105c2206440b8a1f1aba3c3c73c8999002209fc60d82f102aa0404072902f086a12dc0d8823c81cb099c50484ed178e17e206dc119006a123c17380db145626bc2eb8fb90512265a06dc2e7006a022c04280990442019423b80db0d1a19cc26187d1134a281415d8a3b05c216744c68a0105e21d1a06dc09900ca046401a82e7091a11dc227902f0b0e0c4c8068339099a430c33982e10b3a04947b385671e8a02ac342914c81330b9c51a8893205e435a032c2e700ca02644e48a35205e432204cc08b010a00d42478119013228b4518896313b23d3440d8db11cba011204cc119006a02644d6859912bd0266045808500ca0b9c08c869f11e2026417883c90b0e0a4c0468481098639342e0895701b6206a04cc5a9098629ec4ce406585ce133401a848f011602145168a31146a258c4ec81190cb216aa01ac08b010e0464248848d035a022c308914f00e2084c03280350132035e4e4899d129e16644e3409985ce124424681ad01162bc4308807100ca084c01a86330ace0b6c2e9809b023213344d88a35143e258c36881ff0c1a148446a8a810f9226646ec80990b0e0e1474a89ce8117022c1148287092212340d682e7089e046406b825507d210242898413083603945018a0b139e26ec3478383008a023437740e582320aa4022831705e2039206bc04501ae0bc42b3811901160b9c114866d050e124424681ad08ee113c18580e514163a543b689ce81cb03944d98873030213044ed88ad13910396346860d09821ddc055899d1826130c4d840d781160a1c248848d035a035c45682a31161035e2468287092206b408c808b011a035c18b85130326026c7398f29122607cc11888d923020f2206bc56701160b9c114866d091a123c23b82bb05323614449868d0dd639fc358408b850e124424681ad01ae40bc21a808b0bd20a0c2c682b30136084c2de8545096e03940d142358f96247a072c4351b3603942c086a308ea40341a941a3a0ba247a045c2870346035c246848f1ede0a6403381f3086a40bc06b8491091a06b45db900d09623e5475585bb0b9e022c2a28235054e144c1828628834710d406b8491091a06b424791331c86351c7848db90952403425886470c9e3dbc78083530b9e022c0f68475034603dc0134229850e124424681ad091e28944d78a330a46181419f89c5069208a48998e430dc2351c4eb89971b7212a417881550706099c50e89610bbe2ad2114c48f067e08a21a4c48f067e271417384c1140d0cfe2478491091a06b4173902f140e130c51884a906f10a1e173848f050e)) (q (ReplayFast.packedGroup 6 0x4cc09b906b00a20e743c78134826f000c66e8107192e04cc05f851d08ce349c24681451a5213f42278d2f03a604dc87385f100020aac0f18d1e826f0d74069800319ba34bc13284d30e7a0e743c381359fde3f2c69283192125041e05f80030a3a11a46038480817f000c69780bf008a2e0c87340bf800633746978cd1176e05ac2558938809b032c06280bf009a343c61f8c770806087a069c0d30006146408340d3826e04d41e18d2f08ce349c1e680d2826f04d408380031a5e34a428e83c708ce349a09ac107000614640018cdd1a5e2ba41428cd0820f041c1e18d2f026a138c0224135947e34ba083c00319ba34bc0838d2d0a0e24ec873816b19a20aac3304107878634bc2338d27078e0f3469480d3981e31da026c0c5017e30fc7508c7680071fe4001402184de347a001cd2f02be33440018c3f1db231dc0bb80448007008409a844f1a5a000c69483671a5e141464b815f19a203ac3d58449026e00ac06481071f9a0e747e88d27007e0f1c069879b07fe0aac30b8d1f009a0a2410e86a919e63adc69841078e16034e0108d2d000634a41b38135089e34bc2828c97026e249c244815f19a21c7485b80eb0f5611240158141008a05dc63b82ab01a62cd487b81070399057e01080031a5a325c09b802b1a520d9c6978505026a113c0a080f71b9a057c61f80c90c4e15740bd870b124e136c1558487043a11220bdc0031a5203240108d2d026e00ac1b38d2f0a0a04d4227855d18ee01d47f98fcf073a3494155821d1ffa437c87b41079a3e34b40f481ef03e6341c0008d3121ee00f4063836b1805000e00180e10329000e09a844f004234b40a0810719a240ec07b8dcd192e057c0158137088e30fc00189b7075634941ba87a2800713f41ce82230806103c0e990130aba31dc7f980bd0e16000c3808d2506d60d7c0cd833d1a62349c2be8352820f04d469780211a5a0a840aa8bb7020d04d60108d2d1a5e2bd46688f21055a03ec64b84b3020f111c12a40219a5e008457a8cd10956050479082ad004603e407d8c970966301c4ef844b1a4a0ddc5f388ed0941008601a8a65004103be35c85be804330fc01084671a4e113c69780ef1ab240bc7d98d290a02371a077c0450042119c6978141032a302c0bd80d307bd00867908af519a205046978c0701de325c53281810042014e0698ae6804330fc0118c7702ee00847e283c3079a1992010cc3f18ee02f42ae80210e2a1c4c08387091a3e3e1c18a820703e2014a083c02b057604d408384db06b21272083cd1f03b2078c0f381df043a341c6878d3119e6041c69242a1978a325a0afc0d902bd0a6e1b886bb0d6a0abc2df83291fed087668f81df043a33ca148ccf305222e2a115c129025e01c41668d1e843f39a4603821f04560a6a14ecc07019a032c05f8d291a1e31dc06889170bf6087c14dc3d51d41087668f8c0703b2078c0f38d071a1e34c47f0821c8513325c01681a51a3e2cd414d81df1f3e20bc70f41f986e215442338cb9089e053c1448d2f180e07e43438c3f01c2034c6948c771cf60f2c7e287150e5213542408c9684df0abc683422584de0a720cdc35f06ca349c1908d24820f066c08383151a3d066e2a081ef180e03d477c410784be34b409e82bb06ca039c00d802303360cb40f78c970542112479e81c1044a14c461f83ab066a1e14391810685670c6c1ad833285530ecc06842a786f6144c2a842a38d321a7c25042879f420f9414342898f661272143c45906950a160b5804484cb033421142558956277a0aec3ad050a284450b85ff13ca269c12a85d70b520bc42e8893b050e27c48b2869502ba0b8c1cc86d510320a2412a82851422175c3658f0f04d62834290867111121fc450984270745057650b8285142217fc49d89a7050e27c48b2881b0f5a13dc34a82550bae27942d485d105e20a240d882650b1e3c3c16381a5141a222482a8a130ace1a743f2815d11322f52144c9a704aa0a1450885d713ca29541d685a9142d0a1650b820b050a0a1c4f84285850a24ea143c289050d0a660aa8bb68513441c12a428793ca3ef2142c69509ee059412a89e108520b4481b8a0d0a420a145078dff18420d1c4e8838b20010a164d389e50afe29ac1d6898f14aa238a13dd1050089083601a8518821300cc0848a35099a27b2084c045050a0834084410d89f213d44fe4109870604341d64033806600dc08489e909821b84503410980660a141068d85222a358c25480ab04f61d94084427b8da20e0c30085d9212e11fc0fe895280670bc401b828507061804106830105fe36e40198109129a260c13d89a882130e0c30085d9050e011430084f91dc616944708108850f1b444b2899b144207f429085b314d100ce4d78961132e287436881fd0066091c1d64285850a2764143828513b208344ed828912a23b8c6dd89d28513276c144820d0bb20eb400bc247002d0a262ff89da841b0fb414283ed13b20834143c03713ad08361f689d907da0e744e583eb13b61a341f48db913a6083436d4285899a272a141c7d5075909564f28a14833b1afc36081f30932026c0e2831682ff27f40b8c9a302e227dc0bf819d12aa095415b8e431316099c1798e990759009e21e802684ab00dc0bf419d82e227dc71e817f82e227dc4fd82830bda0a1412d817f00321e4457e89f1139a) (ReplayFast.packedGroup 6 0x66413e874503b9000e0038d2d0016325c00d8447000632e400589ff192d006e003800314c5001e010801b003e337402684fd000632e40058c970256001a010c021003f000c65c8d2f008a39ec0ba862719a1006e697801b1a52000c65c801f19ba05bc284893a803f014c697801b1a52000c65c800b192e31dc73d80c30d0224ec693850919ba38840fc401b803e334400d8cdd000632e403d828a80370dec00f8cd1029e038400d84a5031600aa00dc003003632e2015cd1f06f603840a78071000632e40058c9701d212943528e6f166a3f1c0f98d30803f00b4015801f005e00e48178a608073000c3138e7a805f29647d9402d803e113c0058c97000632e466e8021102600b40178c3f0766039a017c0031972002c64b80e902560e4408f402d803e113c0018cb90016325c074812b0042047c392873d19ba00ac1bd802d030e30fa016ca591ea900ae6b2801f089e36141bd800b192e000c65c84a51c4a053c0a8802116422cd413a82a5033e2bba010ccdd000632e40b78d2e803f34bc1538cdd0a060572005c021007a000c65c800b003705d4697400b800632e40768021003634a4070800b003e0dec115811c803f000c65c8d2d14c608e2005c72d0ed6002c6968021003634a4070814706f601c40e98003197208ac01684a30d4a062c1628d1e80171c9c399800b18ee00ac69284450efe1ccc00d8d29003e30fc068804f073a0acc693401f800632e4076801e8057000c65c80ed003634a41548c3f003f01dc0ad84ab1a5d002e0018cb901da008400d8d2901c2051c03c802b009202f40608c3f1a1e07d40058d2506ea0ecc7f280711cea2c0400f8e2f0675002e00d8d290042051c0fa8d310e5a1dac39380031972002c683802f1a4e0dbc0db8fbf1a3d00be2a782868017008400d8d2901c2051c0018cb900762a2c0f5836f1a4e0c6c143800b0a9a00e2015c079000632e4098872b0e4e03b4010801b1a5203840a3803b0056343c0fa8d3103c233cc0f7807106ea0dbc6928d27005e0c6c14388f9001615346838039832e0742015c003197204c438b8021003634a40708147007602bc68380931a620dac0f281e117ca00e46798d2500aa30fa00dc03f19a2006c69784ab0b5e12cc0168021028e000c65c8c070de62d6424089df00464444015873705a9006e0258d2d06ce30fc06483a907d22c5401f8cd11f9a1c3c3cf83fd07863344010800319721bcc022801b02e643ec63b404b804214cc521403fa076008201ed03b19a100b60108c070de603d408c8b58804333746038d2f004213f428485071a5234b41bd859a8043000c65c8cdd1a5e05bc49d8021000632e466e804d005a113c7ca891b19a100b666e804d004234bc0a5800319723374603810f1f2a12040118cd100561b1c693402b86e20a8c8b140218a320572001c0210006146405f815c80430514016802b094204d405f800319ba301c1ac837706e20dec1bf8d251a4e34a4698802f007e03340108107031d00ae05f804b0056125c4f0402b826a02fc016800319ba301c03a82af0d76062c35c82cb1a0e34c405d829b171600f40ed8d27192e0d84015863a80eb1a743528135017e012c016800319ba347c09c8aa11a1e01d40048b8b13c2325c0268d7f01d603fa03ac14500063374697821501aa058c6948c77187e01d441e40bf800633742818d2e8097000c66e8d2f0a0600b40018cdd018a34b40a28135017e082c6bb890f093a1d4c1ac837b06fe349c69480cd009502fe0628d2d026a051401680d30006337405f83711e861a9434e80e31fb23aa435b80dd1a3e3494694813915420d8c2698d0f074e058c61f40e3818a34b40018cdd009a02fc7a1813514d62e2c64b813303121cfc38d80e31dad039e2258d2481c7000c66e8c97026629ac34e8371005a301c01180e701f203ec7fb810511be03bc1528b34817f03146968d2701c634a4693835d007e000c66e804d026a05140168c07017e128481f837f1a4a34c40178021031e04e40998d1f192e0ac42b1402183ce076c01040bf800633740268135028a00b435284970d3a012c7ec86b71a3e04e455081891a1e1cf40fb81630e2202fc61f404b800633745358b8b192e04cc0c4804b0e81038e0018cdd009a03146968135028a00b481480dd1a620d840718133192e29ac5c540dd828a00b481486a5026a000c06e8cdc826b00b40018cdd1a5e05ac07fcae919a1038e0628d2d000633740c48741028a00b481486a50006337402580dd9fb207d468f8aa10001012e6988a6b1716325c01580dd00960082026c0cd009a34a2062c00308ee146423b820b018a111c64b40cb9bba1bc45ba8ea90ab629e2062ce61171502fe069800318ee05347e2402d9a5e000c66e802d1a5a141c05f815c80f7031414e8c3e805b301c23280bf028a000c66e8d2f026a032c2848d2906f612940778d1f00f61a94234802d08ce349c01f8119026e1adc698836103ce359c5508d0f01fe038c5458f3903de341c59a854f148904de603828c826b000c66e8c07020f04e40998d1f0292325a065c0bf08ce349c2348465005a27841978a13007e000c66e8d2f180e24ec873816b19a214a481082ab1a62000468f83610196300a016cc07005600b41488c96817f113c069800319ba13f405f8d290a3a03342338d27007e0d740838c970056)))) (q (q (ReplayFast.packedGroup 6 0x14ba037c0ab00e60024012868300ea278c4ef8849108a068a024c58702fd00de6dc803700923c24019839d00de13044f3404980ea00dc01980731cb21b74784895f0b76275450d89ad03fa2a44290887502e2206c2798768806f445403a80370092082c0398079098e3c244f34079898e44c44f140499cb21b74039802500ea1a342f580491436279c4af833100b6355c21380b3135901262da8037009201cc012839d00ea01e46ac834100f602144d4894d0ade0cc40d48d371e0233e2042c5d304ce43ac4ad8a0103fa0e1421580851106286203dcd5900e601d427e80370092278c0c289de80f300dc0248073004a01d40b880791092278c4a9824f134101e6012868d08f61b6c4d4876504ce190a03ac9ed1b72288403a89b3222a0094254870512c901d603c8075124901e603a9117144101d64d980751392390c10985eb004a282c1338f29071e0bc41808b1312ca05540fe82ed0ee61eb43a88d5304360cb40478b5080eb2724517807514163bf4109407580ea169c4b24075871e3bf436880730cd6148401b802504ce29a403a87c902aa12dc25c8427092a1c0a03ac26714d207f41798d1680e701cc2fb86e300ea01cc01b8efd132e0bc418089af140e01e40ac804480f326bc4b089e918261a0c1048a1c80eb01cc01b8efd132e17dc5de8c13071e0bc4180864d0d0635b40aa80ab12c228740fe826705da1dcc3d687511aa63bd410d407380e600dc254896080e7445401b89e900e6081c4cb8db9143a29743e484210b0501ce01b89c480df26ec0848a0480d731c4623828118cd019e037806711e601c412b8b2880bb052c030405b8982281202cd02f072a17cc6fa8403077a0cdc76c8ffa80af327c65f8d21118a3422029c7cf1ed628aa021c27f004900e60788afb046d00964c48043131a10ac4c1899b004a261c27683870c161b3426190e113323c7c4cb868d0ed219b440d88171bae12bc17285a7129636e42d08990804b260c0128043035900960128985008a266c021898d0c7a0bc45de805b133100960ae8025133200e44ca85d9008626341c2899b0bfe1b3401b84a91b72265c4a5899103fa234423f898b07d200d428a40398c26014c4c2805902ba102401c405380a61b4c4cc8043131a015c25f815c80af10143098039a0b6184c204803900ae266202dc4c31311015e4c480430986263201ccf090bd62d8c04e8683007233dc33e898480a7010c4c6838b130a13044c4404380ae0574029804280af016c021c99b00ae1a3402189991aae3564326898b13123c2423d899522a236e44c286db1321015e4cb8057006e266202bc6d700ae016e0218d59072a26242668985080607241f0836d1ff63b6480d4059898e2622021c043133201644c28109132a261c4cd8f090d0626244c8833100b60c8c69a84f90089016e02c89850086266408489950bd635f202cc04322a22662021c043131640bc0128984808701644c3804313121b5c8a6899b09e600644cb876908f620643d38abd2226264a021c99b130e182c41589950212175c4c2902f13161a542798bb910321e843d387c300b6265c3348e9b1312044c214881508f638cc12090691c160174226883501d21c7c04483f3040a010a02ec44b193d016e4cd8995130e04244c2902f13162ee440c87a710361f146d884f30d2a175c305882b105e2624089842913060eb402d834500ba117c64f812b106a1c7c0358b651b7e187c1f988f880d709241258dee80bb13cc2238c9e80b710a422e8477088e111464d80cb19310166029815c80af26240ae84c91331014e26489888097271c0848a2c807340ac83880a521ea18cc0348067161d00ae08884f710321fb43d3817308bd003602b803905a200dc0068305062e0a3c1dc400d801a0eb200ec3050055003603a830b00ae01d403580390bde2bf410382d1206e1a740b286170d4a01e4006805b00322bfc0258481036606f48718ac50b7a151431980bb00a6025c294850f07e20ae421e81d1046a007405c804502ce103402e404b8a320032012c4cd1311003602b807500d600e403c82d10bde2bf481b800d14ea4034259818d0382074417c858101ee0804885400d80ea009402b806b007201e4249849d028a01cc2f78afd05a240dc34e8165201a01ec02582b903a2068436f862b02ca0b4402b807500d600e403c85ef15fa0094249849d028a1a7481b900d00f6012c15c81d1031a12cc386807303421b7c0068427032e0a941aa81290902081c17886170d4a02dc1268093122a291c02c8a7f14de2acc533869711c5024e4888d210ec6103448c81aa8097067c0258a77221501ee6cb820304a20ae203cc06b006e3ef406d851880d70b4401c803700de019c035859503aa089c3868025093a006416c407585a200e4131831680af059416b80570d3a01d202bc0090dfe1cec2bf82d70012059434e826b00ae050c1f3407584d604b202bc69d00ad016601b8a7300b200644ce4059806e26c402ac4cd1341014e21d832a809f1b54085404d9132188a025c663059d01260dc88ea807f22642db403d85fa0ad201cc26104b60c2401c8037005500e681b869d02ca00241838058805f4524519402d84be07d428a402b8792000a010c953099a253a002c3210009002e004800b0231007e0a5903e8037194432d846e8017195414b400783b2) (q (ReplayFast.packedGroup 6 0x40bc04ac9a5011b130c4d0408b80de038c08280e904ce185c7a686a11032205c02283ad1aba1fac077808b0096239c30a80eb09ee381c073408b84ce3d3440b8d5d008a1fac077881901ce1104066808b01be239c30a805901d602e4703408b84ce3d3440b8d5d0fd603bc453815501ce055c0ff88190f861e9c40d8db10d1a17fc36880f50cde13e47148249049612e4075842f010a205471985270aea046a037c54d00de0144082406f85ea20dc41985d70d961a3c2b685fd0cde04147a6864516e6023c431812500de20640eb850b019e0afc13b8451157d01be365856d0cde3d344318125103210fc13b8e4480db01bc4d2405181c601b402880e880db19b407340518ada148c06a80f50d1a17fc366806d16e637142e68863011e04940f1881b1032205c1af80cf027a357423580511e06099c3c7875d1c8a114489a831f078a3f2a036c56d0d1a17fc36685a30baa044408c80cd1e1e009413380451b8a206440b84511aba05c460d902f01f1001e34686170bae19a4003806d1e161a9417882f501420094787826b00a623f450c4007800e01b640c8f4c800f15b42eb85ff0d1a19a43de87d70f86154c8558555151a42d40ec835f027a0aec045859d00da023c17882f5000e033c012905508d609ac4118d7b10b5022e2b685d70d1a2dca03ec3ad13421664073407b93da26cc103812701a619a437685db0c06091c40787c50c3e1d4410c880d0f861e9c6d889230aee15d42b3841f1452026443b81fb011601ec0bf807d20d204bc29e874b039608fa03dc9b3040e049c06986690dda203c3e282470132069430189230ace107c51482171442176c72a810913b6035c0b485f302ba01ec2a3408b840e049c301824701a6248c2b3841f145226cc08b807d008a43e431c407d82fe1254214847b1c6611841a183c721a2276a038c0db145e16644d6406981da257c4b287b71299011e413881705ea3a347008d5a8067022c4f6402f83b2011a016c3ad146603c42cc89ae804f19fc05740238992254a00fc531005e28cc17e827501a61774338887710e6180c446826b034a23f4117886909ce1f9c09e836704a5003e06890bb136d001600280d901c201a40a38d77094216bc34e903b096602fc2dc80f6800b051c09f8005092e007c08a8acd0de6003c11d82fd0449007e09f80050de6008c2898497037a051c6cf8b5901e6009c2d783c10b7201f42878ff0800b04fc289801f061e0ab40228005078219f400080dd1372271441f86690d2200b418989c3061a27240468d210bfe34d469f8c45197e3c9c1b18211025e0252016c01f027e144c002867d078216bc1878147005a124c31985bd096201c40f98311110a442c4a74005827e011415685af003e144c81d8005096600cc750820f139a273c275812b99aa32fc0b98c7e800b0dc4002835506a207243ac85cb110218542e440338eb20f7a013c5af028e3ad425980f680271b540138012803b00cc00e408b8066022a093c033150d012e019804a81af00cc06b411f80660f22050c033014104760198a9a823300cc5bc4111806623c2087c03314e5042e0198b7e820f00cc24f410580662a6207fc033152d03f60198fbc81f700cc44940f98066423207bc033116103d6019886a81e300cc51840ef80662822076c03312c503ae01989fa81d300cc4d840e7806627aa071c033144d037e01989d881bb00cc4e340db806628b206ac03310dd034e0198a3481a300cc56540cd8066287a065c0330d1103260638aec818b097408689da81870bf414980c30b8a0bf414a8653028e290c06f910081870bf40da829302fa051c82d80730b1501760a3805c81831364022407f8b7a01fc1c440bf84621bcc00484fe817b26d408489d48177145c80682e8817300cc05c8b9109be2dc205cc03309ca13dc5b540b780660ee2026c395009902ce29a8126808f00ec02340af8d862f3a052c26d0c5d013625a84b1087a013204ec30b0005025e0fd8751073e0862049c9e7021226da047c5ff0cb2186a016c51b0a2a15142e1814f005901d65db807500dd021634a8429010902364e484f7137102267668357083218ca042c67b1b6501e60ac82ee80eb198c13880fd046501ce1be80e100e101be351851080b7177450d4037855a0a4a019c033006e3bf40124037875a01cc03a868d00b60bc400880370065016e5de8033875a00cc03980750d1a016c72180250952253c307899c80b700cc03989c300b615bc4df806f1b76253a037c033138601cc02d856f137e01d44ce8ce11c82261202dc07300ea00cc4e183ad0d1a016c4a782470bb62dca02dc07300ea00cc4e1868d06023d3440c83031b0a1f0c0018025137e26dc3568277088100de0558c12806701cc03a8037006601bc0558f2905e2016c2f58009004a1a0c3468d7d070201e41d6407b806a2b4a03cc7e10ee6380c89c881f04f6274a037c0331e5201cc03a80370156016c00480250d1a0bc404685910759016e02d80330bd62bfc204830f0a35016e01985eb206a00dc055807300ea0024012805b02ba131c4a9405b8f2a0eb2019c05b006e1a0c0198a1b13ce0cc42ef85210012009432680750d9a355c11089d509520e0c4af8d530f9237640fe80aa80b700cc02d89e6806701cc03a868d1b8a01cc01b8009004a01d4019864d0d0601e46ab806f04f2) (ReplayFast.packedGroup 6 0x3b40078f4d19c21f4417081251032205c01280cd0aee357400485f304d235c200fc0170032036c01180ed0d2a007600e800902221bfc1d6856711c9006601183250046003c0b6801f001e008c00b84c30032007436a83ad00d20bc4325401f801e008c00b802f12be25841d6801f00d100be007816d004500660b68956802f008c00b800f001a006401783ad00620c942cc84c312ad00c61d6869521d220643e1841301e2039c46b805a805f03dc00cc00d0046003c3688019005e03b407880e701ba07f42f3803101be13cc5dc838310362064854911301c500c600c802f002e0374204803101023f4433e402f8046003c0b6802080331b5400b80230d2a003c00c841321b6013420083ad00fe016c2e38599064a1844874896112a211ec4ae881909e60402011c017001e034c4b281270bca07f40118a2f001a28cc33486ed101e20343a887c313da00cc40a90c90826436c2b38d6f0c65008e4b280d3001e008c74189ec8047008c00e800912ca203c3e280b10dfd008e4b28a3300f60eb200bc0ff0046003c0b6815d09ba0164030801d04ea008c07a80f101b615c42ff8111103620646d887c50f4e1f0c1d6807d0d161f5400b8e3320d215d41fd802e80c3057403680d300b2036c011800f22be205c6ae88190f4e206c6d884dd0d2a3c0c0128075022e018203ac26b0d3a0b4415c81c7050501b6007802302da03fa030c49b01cd008e0ae802301d90166227800d02ba11cc03682f100b20182036c0ff00da0c94073406d81fe00342278495001e01140ae84dd089e029c23986eb1032205c02c813b0f4e3574076849b2316045c0aa8b1c80b70eb406f80f109e62ee440c88170f4e375c6ae805b01de1b5486d840101ce01fc2e3847b157a1844071405b88c60112009c5fb0daa385c85784030caa419c052801280b313f405b40578992279a02ac5d700b500e626489e2801f26cc02c869d00aa003c4ce8109007226b2007c08f02ba016402a899f00ae05fc27986950c1603a400780ab003226b42eb915d10361f144d0867309863c9c4d282f1071e01b435f8aa5062d01b616e82df05ae088c08f87fd0385015e07480ab00ea0252007c0451366015402c808f02ba0a3c4d68109001e064c0c8899f015613e4186806d00b2023c0ae8057092e103c28a406d8d320b0c35f405780aa267c02c89ab1bfe20643d380570d3620240bf405780aa267c02c808f02ba02ac36089a108ee123c55e817e80ab0154047815d0a36023c0ae8059136601b40bf805501d2023402284f7134219cc24b869501560014147830f061a026c4d6854b03da175c2ff86b300023c9c61480b300ad023602c80ab22b50156047815d01d2100c02a405980b2267c047815d01d200e44d689af0cd2001c2b088071a9202340bf8bb9136502360748039135a01640848099001d016602c817f00db35644d2808d01d1016601c89ad136617fc4d7868d01d2175c0228669011e05748b384f71e4e0bc4045806f004a09ac44489a913420164890403981d2023c0ae8039134a1314036800e8073023c0ae803900aa03a2047c4fd021d01b60748095007326cc026899f205e05fc86d838f0daa03a400c89af0cd202ac0248bb91032205c3d387c30dea00e43768b3f129a26a44d0847b102a2af42b389ab0c223a9a01cd02f02fe26840748019135e19a434a82f1098611ec21489a508020cb4026899f177220643d087c3089a00e402186ae809b17b4309804c809313dc022403984d603a43348401065a268423d9069085210dc226400780de009413585d700120bc41498103000e049c346801f133e01244448039135101265dc90fd00da05fa01cc08b00de009440c80950be600242c3817f1ae2268200fc68d00de00941788293020609ac2eb808b00120bdc7a6895310322224261895b12ae17cc6b88048800f01bc012826b0bae0bc4787800713b610cc4e9400780de0094787820705e2163c0d2826b0cd2175c3008007106620dc4d989a905f61a342b784e70ef208bc43488fd07e6027c3f380b4800f01bc0128f0f003e28840038f4d103620641d68db10f8607fc01c8e29008900e603780251e1e216c42f808f0aee15d41d6860105e2048c14986690bae022c122824b0c3200e43e88f9d0252088c0498a01182e2152049c6a100121b5414b4039804a3c3c42f885b0bf60a4c23589e3098641a401c8a01097205fa047c68d0cd2175c047886316e604941f983ef037d007e300808b0bf601bc01282f10b1e069414985d70d4a14842b790550f921ef46a487e71e9a187412283ad03fe007c01c8229092a12e4505408b823201bc01282f10c2e022c025826b0b1e034c34680510c2a1a841d68f4d103622240c180cd037603b2045c06f004a0bc430b86690116042405e8093001e20ec41f860105ee253c2c78f0f034a26fc2b789c909ce1a341f983ef10d22d740df822e8117022c0bf869100aa0bdc037802505e20284266847b129e163c78781a5045e26fa050c0f700aa022c0bf869105ee0464037802505e2254c8068d57210e198c4f1888913da459c022408b9ab203da037c08b05ea01bc02ac055133901be13a811f01160bd403789ab0142267c4d086150bf6130c02689a4814309d408f85fb01160bd408280ab013205fc5dc84f310320b4c3e189a9134241a413f8d708133))) (q (q (ReplayFast.packedGroup 5 0xeb400280d300be003a008c00501fe001400e80170022047404e401d801a001400e89db089e146400f810d0089007e0028a2f003a04244e480170022034c4f680fb02260e3c806800f004a099c33982d10bf6276c3688477092e12640d381c514520eb418b88d3008a4224056822d1d4201aa00ec00513da034c6c090d68033148429180cd11a6038a008c69d05a2002417e888d1cc2125c0ce40058092113c002800f0022011c012801705fa00640e3812301461a5402283ad03a21fb4056888d05fa002434e82d1003a03f4085834d0339007617e82d11606002434e86d5012614b401e805c80230014168800d0d2a005c00786d101b617fc00e802504ce011427b91651032205c6ae8011038e039c2148121010a209407185ad019a073c60d85f5004e0eb423b802a8023003c00e8017000a0eb400680db0bfe01148b28819004a01e407784f704ce1a7416886950022223c1788155003e0ae4331827304e208f425b401f8f4e099c368811701ce10a4090882508be038c06684770d8500760028017111a069478780cd0012003406d85ff008a459440d87ad119217543b080e6803309ac34e82d1006e0ae2002c01f002e0bf42278037000a0c3c12c80c0800b005c00e801f089e0bf401b804509ee008444681a50526048c1638f0f0146003c18b81910136001475a8003008a13dc227803705260b1c1358695075a18346e1881b0f5a206400c86a101260ae40e387ed015a00b407880cd01b61754011402d90361eb402a8023145628744eb90550c2a241c2af4023808a008c0ac8cd4804728144448a0080331a54368801900a6165c82a8cc11a46350c66b8c2b143a1a9c229856480430bf414982c7089e17bc89b86530322001403180890081007e00e8695001e0eb43068dc3102e357440d87d90f2636c40ff8017089e00940088e4f1836041c037815501b617bc12d913701be011407c80ad01ca090c07181c70c221a8429c81ae803b0574022801d003e23fc078401f89ba1a5400783ad0c1a370c40c87c3002e007c012831d0b2201bc06d401f9e1e007c02b80da803f0eec01c80cc803b1a5400783ad0c1a370c40b8017003a209c01280c311190076022815d09ba1a5400783ad0c1a370c40b8d5d10321f0c3d3801701e211f400e80e7085235d488988150056153c071401d83fe0bac60d82f1004a030c2c7401981b6014407840178032008400f801700461a54017801d01b5007e00c801700461a5400786d1075a1834874881b102e357400f80210b3200b412380dd0116190404b4021804203b200fc07112bd006600b801901b6039c00f80f1075a11ec33680230bfe) (ReplayFast.packedGroup 4 0x9400c82f5008a130c31e89ec8033001c00b800d001e0094133804501f203bc07880d309e21a3444783ac800f003c0128017000e00640028045003e057418e80fe8033001400c801f806a00aa00cc15d001e099c002804501a613941d682990361001e00b800d000a02dc80686a3061e00d40c981911e3a008c003801f113e0dcc0108352802f00bc0028017205e35640134017804a003c0228017005e03bc078806f0c7a034a00bc00f004a00b40778045000a003c0128017016e1a6c008819303220c3406986c10d8a00642ff84f101ce199c161842b01c61a4c6d94017802e03f401780d3004a00146ac8045001e0574272800504ce00c40aa81b1075900c625c8026805f0094007802d80be0eb200ec5870009001e003801c805702ec00e400d801a0072013c6170095008e174801c8043021c00e401f8c6600764f38005064e036a00bc20d0009004e0338072802300d400240078152013c6a786a3010617a4065803e800b05fc00280ff000a034c0038a0b098627b2003c01f003a001400f8a2f002228cc069801705fa000c04580071c2e10ec009401f808a005c12d801f226e113c0628023004a0bf401b802080470eb40078005002e096c2278011092a034c1338e4f0ee227b421490cf104a019200fc00501fd00760028a2f004a)) (q (ReplayFast.packedGroup 3 0x140058c86802300445e280150032001a008c0150616000c022812b002a0c346908015061e0004008813d002a192400481e3002600a403b821101920d9c1af8e731b5634fa009ced91889004600780111a81002600a830b061a0c3c0078191002213f402280090cae334c667800119aa145400d8bc5195200ec0bc845718b63b6461a80070052031c009815319ad006e0018ccf053e010c6444009800e005400c8009002e14b400a401986160a4a00bc015001e0014003865d061a0044185829f178a006a00ac005041a003e07e800d803a001e007802504ce005c0068007003219d417a801f140e0054505401f801e) (ReplayFast.packedGroup 1 0x340b08015000e00045e2801880030054185830d000e0c3c0078191008a0024008817502ee005c6298001196e000c76c8c330122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24727 : (runProg 6 (evenMask 217) (s24727,get4 s24727 0) p24727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h64 h78 h91 h95 h96 h106 h111 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s24727 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3862,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u117 Z1056 117),(R (R Z4877 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2056,(R (R Z6530 u64 64) u128 128),Z2056,Z2056⟩,(R u53 Z2809 53)⟩,⟨⟨(R u65 Z208 65),(R Z4114 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1302,(R Z5052 u79 79),Z1302,Z1302⟩,⟨Z2256,(R (R Z7036 u64 64) u128 128),Z2256,Z2256⟩,(R u121 Z2976 121)⟩,⟨⟨Z436,Z4616,Z436,Z436⟩,⟨(R u96 Z1541 96),Z5689,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u46 Z2456 46),(R (R Z7577 u64 64) u128 128),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3355⟩,⟨⟨(R Z731 u31 31),(R (R (R (R Z4783 u14 14) u78 78) u87 87) u127 127),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨Z1871,Z5833,Z1871,Z1871⟩,Z2698,Z3635⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R (R (R Z4893 u14 14) u78 78) u127 127),Z1108,Z1108⟩,⟨Z2080,(R (R Z6688 u64 64) u128 128),Z2080,Z2080⟩,Z2891⟩,⟨⟨Z277,(R Z4206 u87 87),Z277,Z277⟩,⟨Z1338,(R (R Z5269 u87 87) u106 106),Z1338,Z1338⟩,⟨(R Z2292 u106 106),(R (R Z7172 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R Z517 u27 27),Z4713,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u65 Z1689 65),Z5723,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7731 u64 64) u111 111) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3418⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z4816 u14 14) u78 78) u93 93) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u46 Z1929 46),Z5954,(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u53 Z2721 53),Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4004 u14 14) u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u31 31),(R (R Z4942 u79 79) u106 106),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2138,(R (R Z6862 u64 64) u128 128),Z2138,Z2138⟩,(R u57 Z2927 57)⟩,⟨⟨(R u4 Z340 4),Z4306,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5397,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u46 Z2353 46),(R (R Z7292 u64 64) u128 128),(R u46 Z2353 46),(R u46 Z2353 46)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4747 u14 14) u78 78) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1764 u106 106),(R Z5763 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2601,(R (R (R Z7847 u64 64) u111 111) u128 128),Z2601,Z2601⟩,Z3471⟩,⟨⟨Z914,(R (R Z4844 u14 14) u78 78),Z914,Z914⟩,⟨(R Z1976 u110 110),Z6114,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2743 117),Z3754⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4028 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1228 96),(R (R Z5013 u79 79) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2213,Z6940,Z2213,Z2213⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z378 68),Z4532,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1452,(R Z5582 u93 93),Z1452,Z1452⟩,⟨Z2409,(R Z7480 u111 111),Z2409,Z2409⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u93 93),(R (R Z4765 u14 14) u78 78),(R (R (R Z648 u78 78) u79 79) u93 93),(R (R (R Z648 u78 78) u79 79) u93 93)⟩,⟨(R u4 Z1828 4),Z5789,(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2661,Z3568⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4861 u14 14) u78 78) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2026,(R (R Z6346 u64 64) u128 128),Z2026,Z2026⟩,(R u53 Z2760 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3874,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1077,(R (R Z4881 u14 14) u78 78),Z1077,Z1077⟩,⟨Z2064,(R (R Z6626 u64 64) u128 128),Z2064,Z2064⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z218 65),Z4126,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1314,(R Z5108 u93 93),Z1314,Z1314⟩,⟨Z2267,(R (R Z7067 u64 64) u128 128),Z2267,Z2267⟩,(R Z2998 u106 106)⟩,⟨⟨Z464,Z4642,Z464,Z464⟩,⟨(R u96 (R u95 Z1634 95) 96),Z5698,(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2463,(R (R (R Z7631 u64 64) u111 111) u128 128),Z2463,Z2463⟩,Z3373⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4789 u14 14) u78 78) u106 106),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1893,Z5841,Z1893,Z1893⟩,Z2703,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z3984 u14 14) u78 78) u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1116,(R (R (R Z4897 u14 14) u78 78) u127 127),Z1116,Z1116⟩,⟨(R u57 Z2086 57),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2904⟩,⟨⟨Z289,(R Z4222 u87 87),Z289,Z289⟩,⟨(R u91 Z1370 91),(R Z5287 u87 87),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u46 Z2297 46),(R (R Z7187 u64 64) u128 128),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3072⟩,⟨⟨Z546,(R (R (R Z4733 u14 14) u78 78) u79 79),Z546,Z546⟩,⟨(R u65 Z1700 65),Z5728,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7758 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3425⟩,⟨⟨Z882,(R (R (R Z4820 u14 14) u78 78) u93 93),Z882,Z882⟩,⟨(R u46 Z1939 46),Z5974,(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u53 Z2729 53),Z3725⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1189,(R (R (R Z4969 u79 79) u93 93) u106 106),Z1189,Z1189⟩,⟨Z2151,(R (R Z6900 u64 64) u128 128),Z2151,Z2151⟩,(R u121 Z2931 121)⟩,⟨⟨(R u4 Z347 4),(R Z4390 u93 93),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1422 91),(R (R Z5522 u93 93) u106 106),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2360 46),(R (R Z7306 u64 64) u128 128),(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3105⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1787,(R Z5770 u106 106),Z1787,Z1787⟩,Z2609,Z3493⟩,⟨⟨Z924,(R (R (R Z4848 u14 14) u78 78) u127 127),Z924,Z924⟩,⟨Z1984,Z6162,Z1984,Z1984⟩,(R u117 Z2748 117),Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4038 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1254 57),(R Z5021 u79 79),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2225,(R (R Z6958 u64 64) u128 128),Z2225,Z2225⟩,(R u57 Z2947 57)⟩,⟨⟨(R u1 Z389 1),(R Z4564 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u31 31),(R Z5664 u106 106),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2413,(R (R Z7500 u64 64) u128 128),Z2413,Z2413⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨Z707,(R (R (R (R Z4770 u14 14) u78 78) u87 87) u93 93),Z707,Z707⟩,⟨(R u4 Z1837 4),(R Z5795 u127 127),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2667,Z3585⟩,⟨⟨(R u68 Z999 68),(R (R (R Z4865 u14 14) u78 78) u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2030,Z6371,Z2030,Z2030⟩,(R u117 Z2780 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R (R Z4885 u14 14) u78 78),Z1090,Z1090⟩,⟨Z2068,(R (R Z6650 u64 64) u128 128),Z2068,Z2068⟩,(R u117 Z2833 117)⟩,⟨⟨(R Z249 u14 14),(R Z4151 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1322,Z5181,Z1322,Z1322⟩,⟨Z2275,(R Z7115 u111 111),Z2275,Z2275⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z490 u106 106),Z4676,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u96 Z1643 96),Z5703,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2472,(R (R Z7666 u64 64) u128 128),Z2472,Z2472⟩,Z3382⟩,⟨⟨(R u96 Z803 96),(R (R Z4793 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u117 Z1907 117),(R Z5852 u127 127),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2707,Z3661⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3988 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1123,(R (R Z4901 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u57 Z2099 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2909 u128 128)⟩,⟨⟨Z303,(R (R Z4250 u87 87) u127 127),Z303,Z303⟩,⟨(R u91 Z1377 91),(R Z5333 u93 93),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7201 u64 64) u128 128),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3076⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4739 u14 14) u78 78) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1729,Z5745,Z1729,Z1729⟩,⟨Z2560,(R (R Z7768 u64 64) u128 128),Z2560,Z2560⟩,Z3441⟩,⟨⟨Z897,(R (R (R Z4824 u14 14) u78 78) u93 93),Z897,Z897⟩,⟨Z1962,Z6006,Z1962,Z1962⟩,(R u53 Z2735 53),Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4016 u14 14) u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1203 u32 32),(R Z4999 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,(R Z6914 u111 111),Z2191,Z2191⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z361 68),(R (R Z4418 u93 93) u127 127),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R (R Z5542 u93 93) u106 106),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u46 (R Z2372 u14 14) 46),(R (R Z7361 u64 64) u128 128),(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4757 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1813,(R Z5777 u106 106),Z1813,Z1813⟩,Z2634,Z3531⟩,⟨⟨(R Z966 u87 87),(R (R Z4852 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z2002,Z6226,Z2002,Z2002⟩,(R u117 Z2752 117),Z3782⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4044 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5029 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2239,(R Z6989 u111 111),Z2239,Z2239⟩,(R u57 Z2951 57)⟩,⟨⟨(R u65 Z418 65),(R Z4572 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1500,(R Z5670 u106 106),Z1500,Z1500⟩,⟨Z2417,(R Z7519 u111 111),Z2417,Z2417⟩,Z3317⟩,⟨⟨Z714,(R (R (R Z4775 u14 14) u78 78) u87 87),Z714,Z714⟩,⟨(R u68 Z1853 68),(R Z5816 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,Z2680,Z3593⟩,⟨⟨(R u68 Z1010 68),(R (R Z4869 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2038,Z6406,Z2038,Z2038⟩,(R u117 Z2784 117),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1100,(R (R Z4889 u14 14) u78 78),Z1100,Z1100⟩,⟨Z2073,(R (R Z6670 u64 64) u128 128),Z2073,Z2073⟩,Z2878⟩,⟨⟨Z264,Z4182,Z264,Z264⟩,⟨Z1330,(R (R Z5258 u87 87) u106 106),Z1330,Z1330⟩,⟨Z2287,(R (R Z7151 u64 64) u128 128),Z2287,Z2287⟩,(R u121 Z3027 121)⟩,⟨⟨Z500,(R Z4690 u127 127),Z500,Z500⟩,⟨Z1659,(R Z5715 u106 106),Z1659,Z1659⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R Z7681 u64 64) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3412⟩,⟨⟨(R u1 Z814 1),(R (R Z4797 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),Z5860,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2714,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z3996 u14 14) u78 78) u93 93),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,(R Z4919 u79 79),Z1127,Z1127⟩,⟨(R u121 Z2125 121),(R (R Z6805 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4290,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R u91 Z1391 91),(R Z5375 u106 106),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2347 u111 111),(R (R Z7256 u64 64) u128 128),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3094⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4743 u14 14) u78 78) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1760 u106 106),(R Z5754 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2584,(R (R Z7822 u64 64) u128 128),Z2584,Z2584⟩,Z3462⟩,⟨⟨Z905,(R (R Z4840 u14 14) u78 78),Z905,Z905⟩,⟨(R Z1972 u110 110),(R Z6092 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u117 Z2739 117),Z3741⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4024 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1222 96),(R Z5005 u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2198,Z6921,Z2198,Z2198⟩,(R u121 Z2939 121)⟩,⟨⟨(R u68 Z371 68),Z4506,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1435,(R (R Z5549 u93 93) u106 106),Z1435,Z1435⟩,⟨Z2405,Z7428,Z2405,Z2405⟩,(R Z3180 u64 64)⟩,⟨⟨Z615,(R (R Z4761 u14 14) u78 78),Z615,Z615⟩,⟨Z1818,(R Z5783 u106 106),Z1818,Z1818⟩,Z2646,Z3547⟩,⟨⟨(R u4 Z978 4),(R (R Z4857 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2010,Z6306,Z2010,Z2010⟩,(R u53 Z2756 53),Z3789⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1290,(R (R Z5041 u79 79) u127 127),Z1290,Z1290⟩,⟨Z2243,(R (R Z7015 u64 64) u128 128),Z2243,Z2243⟩,(R u57 Z2955 57)⟩,⟨⟨(R u65 Z427 65),(R Z4582 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1518,Z5681,Z1518,Z1518⟩,⟨Z2421,(R (R Z7545 u64 64) u128 128),Z2421,Z2421⟩,Z3341⟩,⟨⟨Z723,(R (R (R Z4779 u14 14) u78 78) u87 87),Z723,Z723⟩,⟨(R u68 Z1860 68),Z5826,(R u68 Z1860 68),(R u68 Z1860 68)⟩,Z2693,Z3603⟩,⟨⟨(R u68 Z1016 68),(R (R Z4873 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2046,(R (R Z6490 u64 64) u128 128),Z2046,Z2046⟩,(R u117 Z2788 117),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3866,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u117 Z1059 117),(R (R Z4878 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2058,(R (R Z6532 u64 64) u128 128),Z2058,Z2058⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z212 65),(R Z4115 u79 79),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1305,Z5081,Z1305,Z1305⟩,⟨Z2258,Z7038,Z2258,Z2258⟩,(R u121 Z2977 121)⟩,⟨⟨Z440,Z4624,Z440,Z440⟩,⟨Z1544,Z5691,Z1544,Z1544⟩,⟨(R u46 Z2458 46),(R (R Z7587 u64 64) u128 128),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3357⟩,⟨⟨Z758,(R (R (R Z4785 u14 14) u78 78) u93 93),Z758,Z758⟩,⟨(R u53 Z1874 53),(R Z5837 u127 127),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z2699,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3977 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1113,(R (R Z4894 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2081,(R Z6702 u111 111),Z2081,Z2081⟩,Z2895⟩,⟨⟨(R Z279 u78 78),(R Z4210 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1339,(R (R Z5273 u87 87) u106 106),Z1339,Z1339⟩,⟨Z2293,Z7173,Z2293,Z2293⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z529 91),Z4715,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u65 Z1692 65),(R Z5724 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7732 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3420⟩,⟨⟨Z859,(R (R (R Z4817 u14 14) u78 78) u93 93),Z859,Z859⟩,⟨Z1931,Z5958,Z1931,Z1931⟩,(R u53 Z2725 53),Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4008 u14 14) u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1155 u31 31),(R Z4946 u79 79),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u46 Z2143 46),(R (R Z6873 u64 64) u128 128),(R u46 Z2143 46),(R u46 Z2143 46)⟩,(R u57 Z2928 57)⟩,⟨⟨(R u4 Z341 4),(R Z4310 u127 127),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1418 u27 27),Z5401,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2354 46),Z7295,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3102⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4748 u14 14) u78 78) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1765,(R Z5766 u106 106),Z1765,Z1765⟩,⟨Z2602,(R (R Z7848 u64 64) u128 128),Z2602,Z2602⟩,Z3475⟩,⟨⟨Z915,(R (R Z4845 u14 14) u78 78),Z915,Z915⟩,⟨Z1977,Z6126,Z1977,Z1977⟩,(R u117 Z2744 117),Z3756⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4030 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R Z1231 u87 87),(R (R Z5014 u79 79) u106 106),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2214,(R Z6943 u111 111),Z2214,Z2214⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z379 68),Z4548,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1453,Z5655,Z1453,Z1453⟩,⟨Z2410,(R (R Z7482 u64 64) u128 128),Z2410,Z2410⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u93 93),(R (R Z4766 u14 14) u78 78),(R (R (R Z649 u78 78) u79 79) u93 93),(R (R (R Z649 u78 78) u79 79) u93 93)⟩,⟨(R u4 Z1831 4),Z5790,(R u4 Z1831 4),(R u4 Z1831 4)⟩,Z2663,Z3570⟩,⟨⟨(R u4 Z987 4),(R (R (R Z4862 u14 14) u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2027 u111 111),(R (R Z6348 u64 64) u128 128),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u53 Z2761 53),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3875,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R (R Z4882 u14 14) u78 78) u127 127),Z1079,Z1079⟩,⟨Z2065,(R (R Z6628 u64 64) u128 128),Z2065,Z2065⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z219 65),(R Z4134 u93 93),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1316,(R Z5109 u93 93),Z1316,Z1316⟩,⟨Z2268,Z7071,Z2268,Z2268⟩,Z2999⟩,⟨⟨(R Z466 u14 14),Z4644,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z5699,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨(R u46 Z2465 46),(R (R Z7642 u64 64) u128 128),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3375⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z4790 u14 14) u78 78),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u117 Z1900 117),(R Z5842 u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2704,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3985 u14 14) u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1118,(R (R Z4898 u14 14) u78 78),Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R (R Z6709 u64 64) u128 128),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z2906 u128 128)⟩,⟨⟨Z295,(R Z4224 u87 87),Z295,Z295⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5290 u87 87),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨(R u46 Z2299 46),Z7190,(R u46 Z2299 46),(R u46 Z2299 46)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4734 u14 14) u78 78) u79 79) u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1706,Z5730,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7760 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3427⟩,⟨⟨Z885,(R (R (R Z4821 u14 14) u78 78) u93 93),Z885,Z885⟩,⟨(R u46 Z1942 46),Z5978,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u53 Z2731 53),Z3726⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1192,(R (R Z4977 u79 79) u93 93),Z1192,Z1192⟩,⟨(R u46 Z2154 46),Z6902,(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u4 Z351 4),(R Z4398 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1424 91),(R Z5530 u93 93),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2362 46),(R Z7317 u111 111),(R u46 Z2362 46),(R u46 Z2362 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4752 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1789,(R Z5772 u106 106),Z1789,Z1789⟩,Z2611,Z3498⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4849 u14 14) u78 78) u106 106),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1986,(R (R Z6166 u64 64) u128 128),Z1986,Z1986⟩,(R u117 Z2749 117),Z3776⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4041 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5022 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2236 u111 111),(R (R Z6970 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u1 Z392 1),(R Z4566 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u31 31),(R Z5665 u106 106),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2414,Z7504,Z2414,Z2414⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨Z709,(R (R (R Z4772 u14 14) u78 78) u87 87),Z709,Z709⟩,⟨(R u4 Z1838 4),Z5800,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z2668,Z3586⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z4866 u14 14) u78 78) u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2032,(R (R Z6398 u64 64) u128 128),Z2032,Z2032⟩,(R u117 Z2781 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1092,(R (R Z4886 u14 14) u78 78),Z1092,Z1092⟩,⟨Z2070,(R (R Z6652 u64 64) u128 128),Z2070,Z2070⟩,(R u117 Z2835 117)⟩,⟨⟨(R Z250 u14 14),Z4166,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1326,(R (R Z5224 u87 87) u93 93),Z1326,Z1326⟩,⟨Z2276,(R (R Z7117 u64 64) u128 128),Z2276,Z2276⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4682,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1644 96),(R Z5707 u127 127),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2498,(R (R Z7672 u64 64) u128 128),Z2498,Z2498⟩,Z3384⟩,⟨⟨(R u96 Z804 96),(R (R Z4794 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1909 117),Z5855,(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z2709,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z3993 u14 14) u78 78) u93 93),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1124,(R (R (R Z4902 u14 14) u78 78) u127 127),Z1124,Z1124⟩,⟨(R u57 Z2102 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R Z2910 u128 128)⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4258 u93 93),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5334 u93 93),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7212 u111 111),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3086⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4740 u14 14) u78 78) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1734,Z5748,Z1734,Z1734⟩,⟨Z2576,(R (R Z7807 u64 64) u128 128),Z2576,Z2576⟩,Z3443⟩,⟨⟨Z899,(R (R (R (R Z4825 u14 14) u78 78) u93 93) u127 127),Z899,Z899⟩,⟨Z1963,(R Z6018 u111 111),Z1963,Z1963⟩,(R u53 Z2736 53),Z3735⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4020 u14 14) u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1208 u32 32),(R Z5000 u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2193,(R (R Z6916 u64 64) u128 128),Z2193,Z2193⟩,(R u121 Z2936 121)⟩,⟨⟨(R u68 Z365 68),(R Z4474 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1431 96),(R (R Z5543 u93 93) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2402,(R (R Z7391 u64 64) u128 128),Z2402,Z2402⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z595,(R (R (R Z4758 u14 14) u78 78) u106 106),Z595,Z595⟩,⟨Z1814,(R Z5779 u106 106),Z1814,Z1814⟩,Z2635,Z3534⟩,⟨⟨Z970,(R (R Z4853 u14 14) u78 78),Z970,Z970⟩,⟨Z2003,(R (R Z6232 u64 64) u128 128),Z2003,Z2003⟩,Z2753,Z3783⟩⟩,⟨⟨⟨Z175,(R (R (R Z4045 u14 14) u78 78) u127 127),Z175,Z175⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5034 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2240 u111 111),(R (R Z6991 u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z421 65),(R Z4574 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1505,Z5672,Z1505,Z1505⟩,⟨Z2418,(R (R Z7530 u64 64) u128 128),Z2418,Z2418⟩,Z3319⟩,⟨⟨Z716,(R (R (R Z4776 u14 14) u78 78) u87 87),Z716,Z716⟩,⟨(R u68 Z1854 68),Z5817,(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z2681,Z3594⟩,⟨⟨(R u68 Z1012 68),(R (R Z4870 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2040,Z6422,Z2040,Z2040⟩,(R u117 Z2785 117),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z4890 u14 14) u78 78),Z1101,Z1101⟩,⟨Z2076,(R (R Z6672 u64 64) u128 128),Z2076,Z2076⟩,(R Z2880 u64 64)⟩,⟨⟨Z270,(R Z4186 u127 127),Z270,Z270⟩,⟨Z1335,(R Z5260 u87 87),Z1335,Z1335⟩,⟨(R Z2289 u106 106),(R (R Z7157 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u121 Z3028 121)⟩,⟨⟨Z506,(R Z4692 u127 127),Z506,Z506⟩,⟨(R u1 Z1663 1),Z5717,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z7686 u64 64) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3413⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4798 u14 14) u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1917 117),Z5864,(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2715,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4001 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,(R (R (R Z4927 u79 79) u87 87) u106 106),Z1128,Z1128⟩,⟨(R u121 Z2126 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2920 57)⟩,⟨⟨Z334,Z4292,Z334,Z334⟩,⟨Z1394,(R Z5376 u106 106),Z1394,Z1394⟩,⟨(R u46 Z2349 46),(R (R Z7282 u64 64) u128 128),(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3098⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4744 u14 14) u78 78) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1761,(R Z5759 u106 106),Z1761,Z1761⟩,⟨Z2585,(R (R (R Z7831 u64 64) u111 111) u128 128),Z2585,Z2585⟩,Z3465⟩,⟨⟨Z908,(R (R Z4841 u14 14) u78 78),Z908,Z908⟩,⟨Z1973,(R (R Z6098 u64 64) u128 128),Z1973,Z1973⟩,(R u117 Z2740 117),Z3743⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4025 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1223 96),(R Z5010 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2207,(R (R Z6931 u64 64) u128 128),Z2207,Z2207⟩,(R u121 Z2940 121)⟩,⟨⟨(R u68 Z372 68),(R Z4510 u127 127),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1436,(R Z5557 u93 93),Z1436,Z1436⟩,⟨Z2406,(R (R Z7433 u64 64) u128 128),Z2406,Z2406⟩,Z3202⟩,⟨⟨(R Z621 u14 14),(R (R Z4762 u14 14) u78 78),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u4 Z1822 4),(R Z5784 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2649,Z3548⟩,⟨⟨(R u4 Z980 4),(R (R (R Z4858 u14 14) u78 78) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2013,Z6326,Z2013,Z2013⟩,(R u53 Z2757 53),Z3801⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4081 u79 79) u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1291,(R Z5042 u79 79),Z1291,Z1291⟩,⟨Z2245,(R (R Z7021 u64 64) u128 128),Z2245,Z2245⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z428 65),(R Z4583 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1521 u14 14) u32 32),Z5682,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2423,(R Z7549 u111 111),Z2423,Z2423⟩,Z3351⟩,⟨⟨(R Z728 u31 31),(R (R (R Z4780 u14 14) u78 78) u87 87),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u68 Z1862 68),(R Z5827 u127 127),(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2694,Z3613⟩,⟨⟨(R u53 Z1027 53),(R (R Z4874 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2050,(R (R Z6492 u64 64) u128 128),Z2050,Z2050⟩,(R u117 Z2789 117),Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3868,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4879 u14 14) u78 78),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2059,(R (R Z6566 u64 64) u128 128),Z2059,Z2059⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z213 65),(R Z4116 u79 79),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1310,Z5082,Z1310,Z1310⟩,⟨Z2259,Z7042,Z2259,Z2259⟩,(R u121 Z2979 121)⟩,⟨⟨(R Z461 u14 14),Z4626,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1551 u78 78) u93 93),Z5696,(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨Z2459,(R Z7594 u111 111),Z2459,Z2459⟩,Z3359⟩,⟨⟨Z767,(R (R Z4787 u14 14) u78 78),Z767,Z767⟩,⟨(R u53 Z1879 53),Z5838,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2700,Z3641⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3978 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z4895 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2082,(R (R (R Z6705 u64 64) u111 111) u128 128),Z2082,Z2082⟩,Z2897⟩,⟨⟨(R Z280 u78 78),(R (R Z4214 u87 87) u106 106),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1340,(R (R Z5275 u87 87) u106 106),Z1340,Z1340⟩,⟨(R Z2294 u106 106),Z7176,(R Z2294 u106 106),(R Z2294 u106 106)⟩,Z3052⟩,⟨⟨(R u91 Z535 91),Z4722,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u65 Z1694 65),Z5725,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7747 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3422⟩,⟨⟨Z864,(R (R (R Z4818 u14 14) u78 78) u93 93),Z864,Z864⟩,⟨(R u46 Z1935 46),Z5962,(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u53 Z2726 53),Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1182,(R Z4947 u79 79),Z1182,Z1182⟩,⟨(R u46 Z2147 46),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u46 Z2147 46),(R u46 Z2147 46)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u4 Z345 4),(R Z4374 u93 93),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5405,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u46 Z2356 46),Z7296,(R u46 Z2356 46),(R u46 Z2356 46)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1770,(R Z5768 u106 106),Z1770,Z1770⟩,⟨Z2607,(R (R (R Z7852 u64 64) u111 111) u128 128),Z2607,Z2607⟩,Z3489⟩,⟨⟨Z916,(R (R Z4846 u14 14) u78 78),Z916,Z916⟩,⟨Z1978,Z6130,Z1978,Z1978⟩,(R u117 Z2745 117),Z3757⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4032 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1235,(R (R Z5019 u79 79) u106 106),Z1235,Z1235⟩,⟨Z2219,(R (R Z6945 u64 64) u128 128),Z2219,Z2219⟩,(R u121 Z2945 121)⟩,⟨⟨Z384,(R Z4558 u106 106),Z384,Z384⟩,⟨Z1464,Z5660,Z1464,Z1464⟩,⟨Z2411,(R (R (R Z7487 u64 64) u111 111) u128 128),Z2411,Z2411⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4767 u14 14) u78 78) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u4 Z1833 4),Z5792,(R u4 Z1833 4),(R u4 Z1833 4)⟩,Z2665,Z3582⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4863 u14 14) u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2028 u111 111),Z6358,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u53 Z2762 53),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R (R Z4883 u14 14) u78 78),Z1087,Z1087⟩,⟨Z2066,(R Z6642 u111 111),Z2066,Z2066⟩,(R u53 Z2821 53)⟩,⟨⟨Z225,Z4142,Z225,Z225⟩,⟨Z1317,(R Z5150 u106 106),Z1317,Z1317⟩,⟨Z2273,(R Z7092 u111 111),Z2273,Z2273⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z487 u78 78),Z4668,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z5700,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u46 Z2467 46),(R Z7649 u111 111),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3376⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z4791 u14 14) u78 78),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u117 Z1903 117),Z5843,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2705,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3986 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1119,(R (R Z4899 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2907 u128 128)⟩,⟨⟨Z301,(R Z4230 u87 87),Z301,Z301⟩,⟨(R u95 (R u91 Z1374 91) 95),(R Z5296 u87 87),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨Z2310,Z7191,Z2310,Z2310⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4735 u14 14) u78 78) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1712,(R Z5731 u127 127),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3428⟩,⟨⟨Z888,(R (R (R Z4822 u14 14) u78 78) u93 93),Z888,Z888⟩,⟨Z1951,Z5986,Z1951,Z1951⟩,(R u53 Z2732 53),Z3727⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4013 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1195,(R Z4991 u79 79),Z1195,Z1195⟩,⟨Z2160,Z6905,Z2160,Z2160⟩,(R u121 Z2933 121)⟩,⟨⟨(R u4 Z352 4),(R Z4400 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z5532 u93 93) u106 106),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R u46 Z2365 46),(R (R Z7342 u64 64) u128 128),(R u46 Z2365 46),(R u46 Z2365 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4754 u14 14) u78 78) u93 93),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1797,(R (R Z5773 u106 106) u127 127),Z1797,Z1797⟩,Z2613,Z3527⟩,⟨⟨(R u91 Z952 91),(R (R Z4850 u14 14) u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1995,(R (R Z6168 u64 64) u128 128),Z1995,Z1995⟩,(R u117 Z2750 117),Z3778⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4042 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1270 121),(R Z5027 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2237 u111 111),Z6976,(R Z2237 u111 111),(R Z2237 u111 111)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u1 Z398 1),(R Z4568 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1472,(R Z5666 u106 106),Z1472,Z1472⟩,⟨Z2415,(R (R Z7511 u64 64) u128 128),Z2415,Z2415⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨Z710,(R (R (R Z4773 u14 14) u78 78) u87 87),Z710,Z710⟩,⟨(R u68 Z1848 68),(R Z5801 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,Z2671,Z3589⟩,⟨⟨(R u68 Z1006 68),(R (R (R (R Z4867 u14 14) u78 78) u106 106) u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2033,(R (R Z6400 u64 64) u128 128),Z2033,Z2033⟩,(R u117 Z2782 117),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1093,(R (R Z4887 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2071,Z6666,Z2071,Z2071⟩,(R u117 Z2844 117)⟩,⟨⟨(R Z254 u14 14),Z4170,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1328,(R (R (R Z5225 u87 87) u93 93) u106 106),Z1328,Z1328⟩,⟨Z2278,(R Z7134 u111 111),Z2278,Z2278⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4686,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1649 96),(R Z5709 u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R Z7677 u64 64) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3385⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4795 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1911 117),(R Z5856 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2710,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z3994 u14 14) u78 78) u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,(R (R (R Z4903 u14 14) u78 78) u127 127),Z1125,Z1125⟩,⟨(R u121 Z2121 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z329 u79 79),Z4266,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5353 u106 106),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z7237 u64 64) u128 128),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3088⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z4741 u14 14) u78 78) u79 79) u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1738,(R Z5752 u127 127),Z1738,Z1738⟩,⟨Z2581,(R (R (R Z7816 u64 64) u111 111) u128 128),Z2581,Z2581⟩,Z3445⟩,⟨⟨Z901,(R (R Z4838 u14 14) u78 78),Z901,Z901⟩,⟨Z1969,Z6022,Z1969,Z1969⟩,(R u117 Z2737 117),Z3737⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4021 u14 14) u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u96 Z1219 96),(R Z5003 u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2194,Z6917,Z2194,Z2194⟩,(R u121 Z2937 121)⟩,⟨⟨(R u68 Z366 68),Z4482,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1432 96),(R (R Z5544 u93 93) u106 106),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2403,(R (R (R Z7396 u64 64) u111 111) u128 128),Z2403,Z2403⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z599,(R (R Z4759 u14 14) u78 78),Z599,Z599⟩,⟨Z1815,(R Z5780 u106 106),Z1815,Z1815⟩,Z2639,Z3540⟩,⟨⟨(R u4 Z973 4),(R (R Z4855 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2007,(R Z6284 u111 111),Z2007,Z2007⟩,(R u53 Z2754 53),Z3784⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1288,(R (R Z5035 u79 79) u127 127),Z1288,Z1288⟩,⟨(R Z2241 u111 111),(R Z6998 u111 111),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z422 65),(R Z4578 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1507,Z5678,Z1507,Z1507⟩,⟨Z2419,Z7540,Z2419,Z2419⟩,Z3331⟩,⟨⟨Z718,(R (R (R Z4777 u14 14) u78 78) u87 87),Z718,Z718⟩,⟨(R u68 Z1857 68),Z5821,(R u68 Z1857 68),(R u68 Z1857 68)⟩,Z2683,Z3595⟩,⟨⟨(R u68 Z1013 68),(R (R Z4871 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2042,(R (R Z6448 u64 64) u128 128),Z2042,Z2042⟩,(R u117 Z2786 117),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,(R (R Z4891 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2077,Z6682,Z2077,Z2077⟩,(R Z2881 u64 64)⟩,⟨⟨(R Z275 u78 78),(R Z4190 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1336,(R Z5266 u87 87),Z1336,Z1336⟩,⟨(R Z2290 u106 106),(R (R Z7162 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z514 u27 27),Z4704,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u1 Z1666 1),Z5718,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7687 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3415⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4814 u14 14) u78 78) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z5866,Z1924,Z1924⟩,Z2716,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4002 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R (R Z4929 u79 79) u87 87),Z1135,Z1135⟩,⟨(R u121 Z2128 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u4 Z335 4),Z4298,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1409,(R Z5379 u106 106),Z1409,Z1409⟩,⟨(R u46 Z2350 46),(R (R Z7286 u64 64) u128 128),(R u46 Z2350 46),(R u46 Z2350 46)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4745 u14 14) u78 78) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1762 u106 106),(R Z5761 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2598,(R Z7840 u111 111),Z2598,Z2598⟩,Z3469⟩,⟨⟨Z911,(R (R Z4842 u14 14) u78 78),Z911,Z911⟩,⟨(R Z1974 u110 110),(R (R Z6100 u64 64) u128 128),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u117 Z2741 117),Z3749⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4026 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1224,(R (R Z5011 u79 79) u127 127),Z1224,Z1224⟩,⟨Z2210,Z6934,Z2210,Z2210⟩,(R u121 Z2941 121)⟩,⟨⟨(R u68 Z373 68),(R Z4516 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1438 96),(R Z5564 u93 93),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2407,(R (R Z7452 u64 64) u128 128),Z2407,Z2407⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z4763 u14 14) u78 78),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u4 Z1825 4),(R Z5786 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2659,Z3550⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4859 u14 14) u78 78) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2024 u111 111),Z6330,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u53 Z2758 53),Z3805⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4083 u79 79) u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1299,(R Z5049 u79 79),Z1299,Z1299⟩,⟨Z2248,(R (R Z7026 u64 64) u128 128),Z2248,Z2248⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z430 65),(R Z4584 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1537 96),Z5685,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2454,(R Z7554 u111 111),Z2454,Z2454⟩,Z3352⟩,⟨⟨(R Z729 u31 31),(R (R (R Z4781 u14 14) u78 78) u87 87),(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u68 Z1863 68),Z5828,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2696,Z3620⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4875 u14 14) u78 78) u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2052,Z6494,Z2052,Z2052⟩,(R u53 Z2807 53),Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3873,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R Z4880 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2061,(R (R Z6568 u64 64) u128 128),Z2061,Z2061⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z214 65),(R Z4122 u87 87),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1313,(R (R Z5105 u93 93) u106 106),Z1313,Z1313⟩,⟨Z2264,(R (R Z7052 u64 64) u128 128),Z2264,Z2264⟩,(R u121 Z2981 121)⟩,⟨⟨(R Z462 u14 14),Z4628,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5697 u127 127),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2461,(R (R Z7596 u64 64) u128 128),Z2461,Z2461⟩,Z3372⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z4788 u14 14) u78 78),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u53 Z1885 53),Z5839,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2701,Z3642⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R Z4896 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2083,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2083,Z2083⟩,Z2901⟩,⟨⟨Z281,(R Z4220 u87 87),Z281,Z281⟩,⟨(R u95 (R u91 Z1368 91) 95),(R Z5277 u87 87),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z2295,Z7177,Z2295,Z2295⟩,Z3068⟩,⟨⟨(R Z541 u79 79),(R Z4732 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1698 65),Z5727,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7753 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3424⟩,⟨⟨Z879,(R (R (R Z4819 u14 14) u78 78) u93 93),Z879,Z879⟩,⟨Z1937,Z5966,Z1937,Z1937⟩,(R u53 Z2728 53),Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1186,(R (R Z4951 u79 79) u127 127),Z1186,Z1186⟩,⟨(R u46 Z2149 46),(R Z6898 u111 111),(R u46 Z2149 46),(R u46 Z2149 46)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u4 Z346 4),(R (R Z4382 u93 93) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5406,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u46 Z2359 46),(R Z7304 u111 111),(R u46 Z2359 46),(R u46 Z2359 46)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u68 Z583 68),(R (R (R (R Z4750 u14 14) u78 78) u79 79) u127 127),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1782,(R Z5769 u106 106),Z1782,Z1782⟩,Z2608,Z3491⟩,⟨⟨Z917,(R (R Z4847 u14 14) u78 78),Z917,Z917⟩,⟨Z1982,(R Z6157 u111 111),Z1982,Z1982⟩,(R u117 Z2747 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4034 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z5020 u79 79) u106 106) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,(R Z6956 u111 111),Z2224,Z2224⟩,Z2946⟩,⟨⟨Z387,(R Z4560 u106 106),Z387,Z387⟩,⟨(R Z1469 u31 31),Z5661,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2412,(R (R Z7488 u64 64) u128 128),Z2412,Z2412⟩,(R Z3232 u64 64)⟩,⟨⟨Z706,(R (R (R Z4768 u14 14) u78 78) u87 87),Z706,Z706⟩,⟨(R u4 Z1836 4),Z5794,(R u4 Z1836 4),(R u4 Z1836 4)⟩,Z2666,Z3583⟩,⟨⟨(R u4 Z990 4),(R (R (R Z4864 u14 14) u78 78) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2029 u111 111),Z6362,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u53 Z2763 53),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z4884 u14 14) u78 78),Z1088,Z1088⟩,⟨Z2067,(R Z6644 u111 111),Z2067,Z2067⟩,(R u53 Z2822 53)⟩,⟨⟨Z228,(R Z4150 u106 106),Z228,Z228⟩,⟨Z1319,Z5176,Z1319,Z1319⟩,⟨Z2274,Z7093,Z2274,Z2274⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4674,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5702,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u46 Z2469 46),(R (R Z7651 u64 64) u128 128),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3380⟩,⟨⟨(R Z783 u32 32),(R (R Z4792 u14 14) u78 78),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u117 Z1905 117),Z5845,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2706,Z3651⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3987 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1121,(R (R (R Z4900 u14 14) u78 78) u127 127),Z1121,Z1121⟩,⟨(R u57 Z2097 57),(R (R Z6730 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z2908⟩,⟨⟨Z302,(R Z4242 u87 87),Z302,Z302⟩,⟨(R u91 Z1375 91),(R Z5308 u87 87),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2321,(R Z7199 u111 111),Z2321,Z2321⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z4737 u14 14) u78 78) u79 79) u93 93),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1726,(R Z5737 u127 127),Z1726,Z1726⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3430⟩,⟨⟨Z895,(R (R (R Z4823 u14 14) u78 78) u93 93),Z895,Z895⟩,⟨Z1957,Z6002,Z1957,Z1957⟩,(R u53 Z2734 53),Z3729⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4015 u14 14) u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1198,(R Z4993 u79 79),Z1198,Z1198⟩,⟨Z2189,Z6906,Z2189,Z2189⟩,(R u121 Z2934 121)⟩,⟨⟨(R u4 Z353 4),(R Z4414 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z5540 u93 93),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u46 (R Z2370 u14 14) 46),(R (R Z7352 u64 64) u128 128),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z590 68),(R (R Z4756 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1808,(R Z5776 u106 106),Z1808,Z1808⟩,Z2623,Z3530⟩,⟨⟨(R u91 Z958 91),(R (R Z4851 u14 14) u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2001,(R Z6224 u111 111),Z2001,Z2001⟩,(R u117 Z2751 117),Z3780⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4043 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1271 121),(R (R Z5028 u79 79) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2238 u111 111),(R (R Z6981 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z415 65),(R Z4570 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1473 u31 31),(R Z5668 u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2416,Z7514,Z2416,Z2416⟩,(R Z3237 u31 31)⟩,⟨⟨Z712,(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),Z712,Z712⟩,⟨(R u68 Z1851 68),Z5812,(R u68 Z1851 68),(R u68 Z1851 68)⟩,Z2677,Z3591⟩,⟨⟨(R u68 Z1008 68),(R (R Z4868 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2036,Z6402,Z2036,Z2036⟩,(R u117 Z2783 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1098,(R (R (R Z4888 u14 14) u78 78) u127 127),Z1098,Z1098⟩,⟨Z2072,(R (R Z6669 u64 64) u128 128),Z2072,Z2072⟩,Z2859⟩,⟨⟨Z257,Z4178,Z257,Z257⟩,⟨Z1329,(R (R Z5233 u87 87) u93 93),Z1329,Z1329⟩,⟨Z2285,(R (R Z7136 u64 64) u128 128),Z2285,Z2285⟩,(R u57 Z3013 57)⟩,⟨⟨Z493,Z4688,Z493,Z493⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5710 u106 106),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7679 u111 111),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3386⟩,⟨⟨Z811,(R (R Z4796 u14 14) u78 78),Z811,Z811⟩,⟨(R u117 Z1913 117),Z5858,(R u117 Z1913 117),(R u117 Z1913 117)⟩,Z2713,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z3995 u14 14) u78 78) u93 93),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,(R (R Z4911 u79 79) u106 106),Z1126,Z1126⟩,⟨(R u121 Z2123 121),Z6798,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4274 u106 106),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R u95 (R u91 Z1386 91) 95),Z5356,(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨(R Z2346 u110 110),(R (R Z7247 u64 64) u128 128),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3092⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4742 u14 14) u78 78) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1750,(R Z5753 u106 106),Z1750,Z1750⟩,⟨Z2582,(R (R Z7817 u64 64) u128 128),Z2582,Z2582⟩,Z3446⟩,⟨⟨Z903,(R (R (R Z4839 u14 14) u78 78) u106 106),Z903,Z903⟩,⟨(R Z1971 u110 110),(R (R Z6028 u64 64) u128 128),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u117 Z2738 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4023 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1221,(R Z5004 u79 79),Z1221,Z1221⟩,⟨Z2196,Z6920,Z2196,Z2196⟩,(R u121 Z2938 121)⟩,⟨⟨(R u68 Z367 68),Z4490,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1433 96),(R (R Z5547 u93 93) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2404,(R (R Z7397 u64 64) u128 128),Z2404,Z2404⟩,Z3158⟩,⟨⟨Z613,(R (R Z4760 u14 14) u78 78),Z613,Z613⟩,⟨Z1816,(R Z5781 u106 106),Z1816,Z1816⟩,Z2645,Z3545⟩,⟨⟨(R u4 Z976 4),(R (R Z4856 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2009,(R (R Z6290 u64 64) u128 128),Z2009,Z2009⟩,(R u53 Z2755 53),Z3787⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1289,(R Z5040 u79 79),Z1289,Z1289⟩,⟨Z2242,(R (R Z7000 u64 64) u128 128),Z2242,Z2242⟩,(R u57 Z2954 57)⟩,⟨⟨(R u65 Z424 65),(R Z4581 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1509,Z5680,Z1509,Z1509⟩,⟨Z2420,Z7541,Z2420,Z2420⟩,Z3337⟩,⟨⟨Z720,(R (R (R Z4778 u14 14) u78 78) u87 87),Z720,Z720⟩,⟨(R u68 Z1859 68),(R Z5822 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,Z2684,Z3596⟩,⟨⟨(R u68 Z1015 68),(R (R Z4872 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2044,Z6450,Z2044,Z2044⟩,(R u117 Z2787 117),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,(R (R Z4892 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2078,(R (R Z6686 u64 64) u128 128),Z2078,Z2078⟩,(R Z2883 u64 64)⟩,⟨⟨(R Z276 u78 78),(R (R Z4198 u87 87) u93 93),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1337,(R (R Z5268 u87 87) u106 106),Z1337,Z1337⟩,⟨(R Z2291 u106 106),(R (R (R Z7171 u64 64) u111 111) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 Z3039 121)⟩,⟨⟨Z515,(R Z4706 u127 127),Z515,Z515⟩,⟨(R u1 Z1674 1),Z5719,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R Z7696 u64 64) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3417⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4815 u14 14) u78 78) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1928,Z5869,Z1928,Z1928⟩,Z2718,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4003 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z4935 u79 79) u87 87),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u46 Z2137 46),(R (R Z6847 u64 64) u128 128),(R u46 Z2137 46),(R u46 Z2137 46)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u4 Z339 4),Z4302,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1410,(R Z5380 u106 106),Z1410,Z1410⟩,⟨(R u46 Z2351 46),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u46 Z2351 46),(R u46 Z2351 46)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4746 u14 14) u78 78) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1763 u106 106),(R Z5762 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2599,(R (R (R Z7841 u64 64) u111 111) u128 128),Z2599,Z2599⟩,Z3470⟩,⟨⟨Z913,(R (R Z4843 u14 14) u78 78),Z913,Z913⟩,⟨(R Z1975 u110 110),Z6110,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 Z2742 117),Z3753⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4027 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1226 96),(R (R Z5012 u79 79) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2212,Z6935,Z2212,Z2212⟩,(R u121 Z2942 121)⟩,⟨⟨(R u68 Z377 68),Z4520,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1439 96),(R Z5570 u93 93),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2408,(R (R Z7478 u64 64) u128 128),Z2408,Z2408⟩,(R Z3206 u128 128)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4764 u14 14) u78 78),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u4 Z1827 4),(R (R Z5788 u106 106) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,Z2660,Z3563⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4860 u14 14) u78 78) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2025 u111 111),Z6342,(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u53 Z2759 53),Z3806⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4113 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1300,(R (R Z5050 u79 79) u127 127),Z1300,Z1300⟩,⟨Z2254,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2254,Z2254⟩,(R u121 Z2974 121)⟩,⟨⟨(R u65 Z431 65),Z4600,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1539 96),Z5687,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u46 Z2455 46),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3353⟩,⟨⟨(R Z730 u31 31),(R (R (R Z4782 u14 14) u78 78) u87 87),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u68 Z1864 68),Z5830,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2697,Z3633⟩,⟨⟨(R u53 Z1038 53),(R (R Z4876 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2055,Z6514,Z2055,Z2055⟩,(R u53 Z2808 53),Z3861⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24727 ok24727)
