import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s17093 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16107044954) (lf 155653) (lf 155653)) (node (lf 131403519221903) (lf 140749837647928) (lf 131403519221903) (lf 131403519221903)) (lf 69825364451407) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 140750105829436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015911211163) (lf 8560081975002093977638) (lf 105015911211163) (lf 105015911211163)) (lf 1080992018976014504) (lf 983047)) (node (node (lf 1777817) (lf 8191029986742780477454) (lf 1777817) (lf 1777817)) (lf 5436416069) (lf 132507057660081) (lf 704542)) (node (node (lf 3825541159) (lf 6936696430122569564182) (lf 3825541159) (lf 3825541159)) (lf 122609439662223) (lf 3227927) (lf 11677925422))) (node (node (node (lf 1597587) (lf 16912449656) (lf 1597587) (lf 1597587)) (node (lf 11216124826914660876304) (lf 140751448260688) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14966988961) (lf 3285391)) (node (node (lf 927837190414786694) (lf 855768600991481868) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11658617006051033448476) (lf 8191291218610912624696) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 130857723052202) (lf 12482723868)) (node (node (lf 34636831121423) (lf 6789122473134578204686) (lf 34636831121423) (lf 34636831121423)) (lf 5302231115) (lf 8121131109) (lf 1135020364117164062)) (node (node (lf 15637881001) (lf 7305739397988488773654) (lf 15637881001) (lf 15637881001)) (lf 12396716465226405969936) (lf 3309863) (lf 131953475846196))) (node (node (node (lf 139269) (lf 1135019264740130892) (lf 139269) (lf 139269)) (node (lf 31339638579237) (lf 6936804522011184791584) (lf 31339638579237) (lf 31339638579237)) (lf 1153043564894748832) (lf 3473789)) (node (node (lf 14026940559) (lf 1153011673955860492) (lf 14026940559) (lf 14026940559)) (node (lf 12819316910) (lf 7674737355146901635140) (lf 12819316910) (lf 12819316910)) (lf 15906676909) (lf 1135020364117164060)) (node (node (lf 2617548835) (lf 6936804512115580141582) (lf 2617548835) (lf 2617548835)) (lf 59929625468941) (lf 14020088513050138345532) (lf 1135039055815114782)) (node (node (lf 26941055131685) (lf 1153035863883120662) (lf 26941055131685) (lf 26941055131685)) (lf 1810629) (lf 3195197) (lf 12483231802))) (node (node (node (lf 1646761) (lf 846754801915494414) (lf 1646761) (lf 1646761)) (node (lf 104465954029718) (lf 8560262115688654241824) (lf 104465954029718) (lf 104465954029718)) (lf 13208364209916567371846) (lf 918828887084204039)) (node (node (lf 10256524826167014998022) (lf 8191291194421656813580) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1630279) (lf 8191345269503022563398) (lf 1630279) (lf 1630279)) (lf 16040714415) (lf 95663283355678)) (node (node (lf 99517413531813) (lf 1153049057485979662) (lf 99517413531813) (lf 99517413531813)) (lf 1695823) (lf 3416479) (lf 11543756844)) (node (node (lf 130303739076749) (lf 936836693758705696) (lf 130303739076749) (lf 130303739076749)) (lf 12765696389844770185290) (lf 3178833) (lf 13825130574)))) (node (node (node (node (lf 155659) (lf 15301656676) (lf 155659) (lf 155659)) (node (lf 131403384938639) (lf 140750106083388) (lf 131403384938639) (lf 131403384938639)) (lf 52232641437727) (lf 3424613)) (node (node (lf 112159850864778) (lf 7010402336126691033100) (lf 112159850864778) (lf 112159850864778)) (node (lf 104466155389082) (lf 1153025970023153712) (lf 104466155389082) (lf 104466155389082)) (lf 909387) (lf 1026932871938015239)) (node (node (lf 10403070090) (lf 747682210068611086) (lf 10403070090) (lf 10403070090)) (lf 7047094345) (lf 8892402629997261095088) (lf 983070)) (node (node (lf 7046766629) (lf 8117288050842128351254) (lf 7046766629) (lf 7046766629)) (lf 8191291231262545068174) (lf 3178785) (lf 927837186790375470))) (node (node (node (lf 303109) (lf 927853679464792140) (lf 303109) (lf 303109)) (node (lf 797232803100295312) (lf 140751985131608) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832836769) (lf 3482023)) (node (node (lf 2214731791) (lf 1044919785341386764) (lf 2214731791) (lf 2214731791)) (node (lf 139100905971885) (lf 1153029269363392572) (lf 139100905971885) (lf 139100905971885)) (lf 7584194605) (lf 737308)) (node (node (lf 52228882882575) (lf 7674566188674247294990) (lf 52228882882575) (lf 52228882882575)) (lf 6107521035) (lf 7852564533) (lf 138546787303454)) (node (node (lf 3020251147) (lf 8117414151631694954518) (lf 3020251147) (lf 3020251147)) (lf 132505178595473) (lf 3211569) (lf 927840487741177908))) (node (node (node (lf 598033) (lf 113258154115150) (lf 598033) (lf 598033)) (node (lf 12416622757) (lf 7969840204539308245024) (lf 12416622757) (lf 12416622757)) (lf 811075) (lf 3408255)) (node (node (lf 11879587985) (lf 1153018271025725452) (lf 11879587985) (lf 11879587985)) (node (lf 13624729795) (lf 8560226106682844512324) (lf 13624729795) (lf 13624729795)) (lf 1957999) (lf 8053800988)) (node (node (lf 93469629776035) (lf 8191201123528620867598) (lf 93469629776035) (lf 93469629776035)) (lf 114912724082829) (lf 140754468831452) (lf 95669054717996)) (node (node (lf 33538124849165) (lf 1153042460952985622) (lf 33538124849165) (lf 33538124849165)) (lf 48934106488855) (lf 3178821) (lf 8855355991966666555450))) (node (node (node (lf 10403029131) (lf 846766896543399972) (lf 10403029131) (lf 10403029131)) (node (lf 1405154423310975000) (lf 8560289137286418513952) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 62129454243941) (lf 1080958476085460999)) (node (node (lf 83573018345606) (lf 1153042460281896972) (lf 83573018345606) (lf 83573018345606)) (node (lf 98531217785703672605851654) (lf 8191345275000580702288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 13577312605488510992464) (lf 12080021534)) (node (node (lf 1026915284316102818) (lf 792718206879268886) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 52232104501263) (lf 3211529) (lf 1135001672419590188)) (node (node (lf 8707655931444491223180) (lf 140748227035168) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 68725718605901) (lf 3178841) (lf 13825409102)))) (node (node (node (node (lf 548883) (lf 15301853284) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 1044939577490210878) (lf 1450033) (lf 1450033)) (lf 14967087321) (lf 3359079)) (node (node (lf 1171471) (lf 5903633720499123699724) (lf 1171471) (lf 1171471)) (node (lf 68723570860085) (lf 1153040263674527792) (lf 68723570860085) (lf 68723570860085)) (lf 614443) (lf 245788)) (node (node (lf 102264984453258) (lf 855768601125699598) (lf 102264984453258) (lf 102264984453258)) (lf 14564270279) (lf 958563) (lf 112156226453534)) (node (node (lf 11342766245) (lf 7010501420816051503126) (lf 11342766245) (lf 11342766245)) (lf 1712209) (lf 3178789) (lf 1135002771931217966))) (node (node (node (lf 319495) (lf 112158642454604) (lf 319495) (lf 319495)) (node (lf 1080961229026295952) (lf 1044957169676255326) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 17248755921) (lf 3424633)) (node (node (lf 3288473613) (lf 7305631306099873546252) (lf 3288473613) (lf 3288473613)) (node (lf 138551150149804) (lf 1153040264479834172) (lf 138551150149804) (lf 138551150149804)) (lf 8389500973) (lf 983068)) (node (node (lf 10551960982613777367054) (lf 8560009904213916385294) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 13893198019) (lf 1693419988130136120) (lf 8053800990)) (node (node (lf 12550774955) (lf 7969849206241004863510) (lf 12550774955) (lf 12550774955)) (lf 16174948553) (lf 3178809) (lf 98964503199796))) (node (node (node (lf 1187975) (lf 8456454230) (lf 1187975) (lf 1187975)) (node (lf 1564857) (lf 8117423164328507850784) (lf 1564857) (lf 1564857)) (lf 107598678076773038304280612) (lf 3539327)) (node (node (lf 1237139) (lf 8191201122429109239820) (lf 1237139) (lf 1237139)) (node (lf 55530505183301) (lf 1153042464039993412) (lf 55530505183301) (lf 55530505183301)) (lf 7584210991) (lf 8456699932)) (node (node (lf 55528894341157) (lf 1153025967741452302) (lf 55528894341157) (lf 55528894341157)) (lf 114912724033677) (lf 1720444884832075870) (lf 102266124582956)) (node (node (lf 90673421238057828838834188) (lf 738678310154043424) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 66526426882073) (lf 3342661) (lf 13690912844))) (node (node (node (lf 11476787339) (lf 882808887701962812) (lf 11476787339) (lf 11476787339)) (node (lf 101716906541208) (lf 1153012775078117412) (lf 101716906541208) (lf 101716906541208)) (lf 62129454227529) (lf 13690830853)) (node (node (lf 3825475609) (lf 5903633721598635327502) (lf 3825475609) (lf 3825475609)) (node (lf 109964519030918) (lf 1153043564893814872) (lf 109964519030918) (lf 109964519030918)) (lf 141303419363537) (lf 98964099989534)) (node (node (lf 10846892702916925472774) (lf 882790199426842646) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 114912858300559) (lf 3326217) (lf 102266258800686)) (node (node (lf 1433647) (lf 140748629688358) (lf 1433647) (lf 1433647)) (lf 1810637) (lf 3293529) (lf 15301640278)))) (node (node (node (node (lf 1204363) (lf 1032294) (lf 1204363) (lf 1204363)) (node (lf 62125695672337) (lf 999907979262935110) (lf 62125695672337) (lf 62125695672337)) (lf 14967054545) (lf 3391851)) (node (node (lf 113811198713999) (lf 720660612170121228) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538661785629) (lf 1153025970560024632) (lf 33538661785629) (lf 33538661785629)) (lf 1941675) (lf 11543085084)) (node (node (lf 51131384569869) (lf 990876589947060238) (lf 51131384569869) (lf 51131384569869)) (lf 14564335817) (lf 811059) (lf 112158642372638)) (node (node (lf 12416524453) (lf 8191147084731138834454) (lf 12416524453) (lf 12416524453)) (lf 12396716465226540220488) (lf 3162407) (lf 112162266251316))) (node (node (node (lf 1368199) (lf 112158642487372) (lf 1368199) (lf 1368199)) (node (lf 3557187603) (lf 7010555469509138186272) (lf 3557187603) (lf 3557187603)) (lf 1153043565163249872) (lf 3219847)) (node (node (lf 5436219409) (lf 1153009474932572172) (lf 5436219409) (lf 5436219409)) (node (lf 69823216705567) (lf 1153035866567475262) (lf 69823216705567) (lf 69823216705567)) (lf 16175177933) (lf 112158239719452)) (node (node (lf 10625473221738958618640) (lf 7010555459613533536270) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 51132727140421) (lf 1007675) (lf 1080989262411497502)) (node (node (lf 11745452171) (lf 8191237156723686408214) (lf 11745452171) (lf 11745452171)) (lf 6107586627) (lf 3309881) (lf 12482953274))) (node (node (node (lf 1384593) (lf 138546921832538) (lf 1384593) (lf 1384593)) (node (lf 12819161239) (lf 8560181050895361425440) (lf 12819161239) (lf 12819161239)) (lf 128108474179749) (lf 5771591685)) (node (node (lf 1482899) (lf 8191237151226128269324) (lf 1482899) (lf 1482899)) (node (lf 13758963909) (lf 1153035867104346182) (lf 13758963909) (lf 13758963909)) (lf 8523735087) (lf 94566053412894)) (node (node (lf 99517145063587) (lf 8191345238716696985614) (lf 99517145063587) (lf 99517145063587)) (lf 8707854109071898132676) (lf 14093884496544365527102) (lf 125355869110316)) (node (node (lf 103915728511141) (lf 846764701211131936) (lf 103915728511141) (lf 103915728511141)) (lf 1777865) (lf 3457357) (lf 131955086458956))) (node (node (node (lf 1155085) (lf 990895278759051324) (lf 1155085) (lf 1155085)) (node (lf 11585104751533025091626) (lf 7969849213937586257956) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 131957033566376) (lf 737287)) (node (node (lf 10805780631) (lf 7010438366023221690382) (lf 10805780631) (lf 10805780631)) (lf 4899528773) (lf 132507057856721) (lf 102260353220638)) (node (node (lf 783718705347707014) (lf 999883789738688534) (lf 783718705347707014) (lf 783718705347707014)) (lf 131405666967695) (lf 3211535) (lf 11677679662)) (node (node (lf 105015240155303) (lf 140749300777008) (lf 105015240155303) (lf 105015240155303)) (lf 1826911) (lf 3440987) (lf 16912449622))))) (node (node (node (node (node (lf 548869) (lf 983130) (lf 548869) (lf 548869)) (node (lf 96218744414351) (lf 855787293628678204) (lf 96218744414351) (lf 96218744414351)) (lf 52232909873183) (lf 3514795)) (node (node (lf 112711552835723) (lf 693632417335984140) (lf 112711552835723) (lf 112711552835723)) (node (lf 104466222637226) (lf 8560118003799113007142) (lf 104466222637226) (lf 104466222637226)) (lf 909421) (lf 16912539772)) (node (node (lf 12416458905) (lf 8559964868217642598414) (lf 12416458905) (lf 12416458905)) (lf 5973286981) (lf 141303419314385) (lf 737310)) (node (node (lf 7046766631) (lf 7010483406417541988374) (lf 7046766631) (lf 7046766631)) (lf 131405532684431) (lf 3277079) (lf 138550143057966))) (node (node (node (lf 1597603) (lf 1032312) (lf 1597603) (lf 1597603)) (node (lf 132503030849709) (lf 990910675612827736) (lf 132503030849709) (lf 132503030849709)) (lf 17248805025) (lf 3408241)) (node (node (lf 927837190347636870) (lf 972862191303327756) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103916399665325) (lf 8191327247407931654200) (lf 103916399665325) (lf 103916399665325)) (lf 1941613) (lf 13690830876)) (node (node (lf 52229017165839) (lf 6936696425724523053070) (lf 52229017165839) (lf 52229017165839)) (lf 6107537483) (lf 8121131061) (lf 113258154016798)) (node (node (lf 1400875) (lf 7969822184643240591382) (lf 1400875) (lf 1400875)) (lf 14027448525) (lf 3440941) (lf 12080578612))) (node (node (node (lf 335877) (lf 1135020364117229646) (lf 335877) (lf 335877)) (node (lf 11363716799950764785700) (lf 7969822190140798730272) (lf 11363716799950764785700) (lf 11363716799950764785700)) (lf 1153042465383121056) (lf 3506557)) (node (node (lf 10805715085) (lf 7674638245168773726220) (lf 10805715085) (lf 10805715085)) (node (lf 4765294659) (lf 8117459212916736180292) (lf 4765294659) (lf 4765294659)) (lf 16980484301) (lf 113258154016796)) (node (node (lf 11208532131) (lf 8191183109130111352846) (lf 11208532131) (lf 11208532131)) (lf 100344827939109294114947140) (lf 114852565098911132447113276) (lf 131949851967518)) (node (node (lf 33538393350181) (lf 8117540252421261557782) (lf 33538393350181) (lf 33538393350181)) (lf 14765719748) (lf 3309887) (lf 138550948364346))) (node (node (node (lf 900812294652559494) (lf 846759199962005526) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 1515577) (lf 1153040262600785952) (lf 1515577) (lf 1515577)) (lf 13208364209916567371814) (lf 94563771711493)) (node (node (lf 84023517438318590189256710) (lf 1153035863212032012) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 56630687883331) (lf 1153043563685855302) (lf 56630687883331) (lf 56630687883331)) (lf 1974385) (lf 95663551791134)) (node (node (lf 125905692598437) (lf 720660612841209878) (lf 125905692598437) (lf 125905692598437)) (lf 52232238784583) (lf 3514795) (lf 8855355984270085161004)) (node (node (lf 130304812884109) (lf 972865490777735200) (lf 130304812884109) (lf 130304812884109)) (lf 12765696388745191374922) (lf 3244369) (lf 13825163342)))) (node (node (node (node (lf 286731) (lf 131956697071716) (lf 286731) (lf 286731)) (node (lf 131404458745999) (lf 936853186433122366) (lf 131404458745999) (lf 131404458745999)) (lf 69825364418591) (lf 3457381)) (node (node (lf 918828891648401546) (lf 7674485122781442850828) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1548349) (lf 1153029268558086192) (lf 1548349) (lf 1548349)) (lf 909355) (lf 1080976068271767559)) (node (node (lf 12483518610) (lf 792718206342397966) (lf 12483518610) (lf 12483518610)) (lf 7047159881) (lf 9445818464107209818288) (lf 16912449566)) (node (node (lf 3825606697) (lf 8191075027137100775446) (lf 3825606697) (lf 3825606697)) (lf 8781587041621250719886) (lf 3211553) (lf 95663552118830))) (node (node (node (lf 565253) (lf 9298086866831360507980) (lf 565253) (lf 565253)) (node (lf 1080961229026328744) (lf 999920073890840668) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 17248788689) (lf 3424627)) (node (node (lf 3288473615) (lf 140747824267276) (lf 3288473615) (lf 3288473615)) (node (lf 103916332548268) (lf 1153030368875036732) (lf 103916332548268) (lf 103916332548268)) (lf 8389501029) (lf 15301640220)) (node (node (lf 52231030431767) (lf 7969714093854136991758) (lf 52231030431767) (lf 52231030431767)) (lf 13893214411) (lf 66527500640313) (lf 8456421406)) (node (node (lf 3959808043) (lf 8191201127926667378710) (lf 3959808043) (lf 3959808043)) (lf 14027432137) (lf 3244337) (lf 98964502921268))) (node (node (node (lf 335897) (lf 113258154360910) (lf 335897) (lf 335897)) (node (lf 12685058213) (lf 8117414157129253093408) (lf 12685058213) (lf 12685058213)) (lf 811043) (lf 3441023)) (node (node (lf 14027071633) (lf 8191183108030599725068) (lf 14027071633) (lf 14027071633)) (node (lf 111063963566275) (lf 1153035866970128452) (lf 111063963566275) (lf 111063963566275)) (lf 7584211047) (lf 138546787336220)) (node (node (lf 1351717) (lf 1153024868229808142) (lf 1351717) (lf 1351717)) (lf 112713566560397) (lf 140754468831420) (lf 783720899202629676)) (node (node (lf 90671650296583557193433100) (lf 8560289131788860375062) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 52232641372183) (lf 3195205) (lf 918836586618650682))) (node (node (node (lf 11476770955) (lf 846767996055027750) (lf 11476770955) (lf 11476770955)) (node (lf 11511308765289616048152) (lf 1153043561135718432) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 66527500755045) (lf 94566456066055)) (node (node (lf 2214797335) (lf 1153043559793541132) (lf 2214797335) (lf 2214797335)) (node (lf 98531217821732469624815622) (lf 1153042464845299792) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13577312605488510992432) (lf 918833285130780702)) (node (node (lf 1026919682362613922) (lf 828747003898298390) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 100949364644900102929465414) (lf 3227913) (lf 1135001672554086444)) (node (node (lf 8707709976289488486540) (lf 990882088310505508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 51133398229021) (lf 3211609) (lf 138552290541646)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941189365801) (lf 140750240301118) (lf 26941189365801) (lf 26941189365801)) (lf 14967087313) (lf 3408231)) (node (node (lf 43433863667727) (lf 7010438364923710062604) (lf 43433863667727) (lf 43433863667727)) (node (lf 33539064438813) (lf 8191345257408394657840) (lf 33539064438813) (lf 33539064438813)) (lf 109412288176133264657432618) (lf 113254932398108)) (node (node (lf 33537319477261) (lf 882790198889971726) (lf 33537319477261) (lf 33537319477261)) (lf 15638012103) (lf 958547) (lf 1080976068271767582)) (node (node (lf 11879653543) (lf 8191093041535610290198) (lf 11879653543) (lf 11879653543)) (lf 62127843434573) (lf 3195173) (lf 1080959575597563950))) (node (node (node (lf 581639) (lf 1080976068271882316) (lf 581639) (lf 581639)) (node (lf 1080961228892078224) (lf 140752387784798) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 14564335777) (lf 3449251)) (node (node (lf 5435957261) (lf 7674566187574735667212) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 8191345264005464424508) (lf 1564735) (lf 1564735)) (lf 7315497005) (lf 16912449564)) (node (node (lf 1318945) (lf 1153009475066789902) (lf 1318945) (lf 1318945)) (lf 13893197963) (lf 1024123) (lf 138546787336222)) (node (node (lf 11611234443) (lf 8117423158830949711894) (lf 11611234443) (lf 11611234443)) (lf 16174948497) (lf 3211577) (lf 1135006070600597556))) (node (node (node (lf 1253511) (lf 138546921832534) (lf 1253511) (lf 1253511)) (node (lf 12416508055) (lf 8191210140623480274976) (lf 12416508055) (lf 12416508055)) (lf 107598678076771388835266596) (lf 229381)) (node (node (lf 1269907) (lf 1153024868095590412) (lf 1269907) (lf 1269907)) (node (lf 11953832472922519257092) (lf 7969930297422576746566) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 8523735143) (lf 11543085086)) (node (node (lf 88253503491431971867082756) (lf 1153030365788028942) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 130306155323533) (lf 1720444884832075838) (lf 112161729380396)) (node (node (lf 90673421238059478307602444) (lf 747685509408800800) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 1549287205854838808) (lf 3162439) (lf 13690945612))) (node (node (node (lf 13624270987) (lf 891816086956720188) (lf 13624270987) (lf 13624270987)) (node (lf 1531963) (lf 8560081973902582349860) (lf 1531963) (lf 1531963)) (lf 132506789388489) (lf 13690830855)) (node (node (lf 5972959257) (lf 6493929531958414721038) (lf 5972959257) (lf 5972959257)) (node (lf 113263121064070) (lf 8560289170271767347292) (lf 113263121064070) (lf 113263121064070)) (lf 141303419363505) (lf 98964502642718)) (node (node (lf 10847144904496058220550) (lf 891797398681600022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 122609573945543) (lf 3195149) (lf 112161863598126)) (node (node (lf 26941189316623) (lf 846773497304154160) (lf 26941189316623) (lf 26941189316623)) (lf 2072797) (lf 3342681) (lf 835670)))) (node (node (node (node (lf 1335435) (lf 16107110512) (lf 1335435) (lf 1335435)) (node (lf 11215841098488869093392) (lf 140750777172038) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 17248805081) (lf 3457387)) (node (node (lf 783705509597364358) (lf 792718206208180236) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 68723570810925) (lf 8191237175415384080440) (lf 68723570810925) (lf 68723570810925)) (lf 1958091) (lf 11677319196)) (node (node (lf 18144022421519) (lf 999883789201817614) (lf 18144022421519) (lf 18144022421519)) (lf 15638077641) (lf 679987) (lf 113255469662238)) (node (node (lf 15637749925) (lf 1153018271696814102) (lf 15637749925) (lf 15637749925)) (lf 12396576851988690042896) (lf 3211559) (lf 113261777895476))) (node (node (node (lf 1630343) (lf 1026932873683042380) (lf 1630343) (lf 1630343)) (node (lf 3959840803) (lf 7674638256163890004000) (lf 3959840803) (lf 3959840803)) (lf 999920078052524192) (lf 3375485)) (node (node (lf 9731956877) (lf 6936714439023520940044) (lf 9731956877) (lf 9731956877)) (node (lf 69823216607263) (lf 1153040264614051902) (lf 69823216607263) (lf 69823216607263)) (lf 16175177901) (lf 1135019264605519900)) (node (node (lf 1297054836638023696) (lf 7674638246268285353998) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 44535388872717) (lf 14020088513050675347548) (lf 125352379449374)) (node (node (lf 12550758563) (lf 8117459187627968741398) (lf 12550758563) (lf 12550758563)) (lf 6107586579) (lf 3359035) (lf 12482986042))) (node (node (node (lf 1646737) (lf 125352782266468) (lf 1646737) (lf 1646737)) (node (lf 1564839) (lf 1153030366995988512) (lf 1564839) (lf 1564839)) (lf 129757943210180) (lf 131948911755271)) (node (node (lf 1482905) (lf 1153029266142167052) (lf 1482905) (lf 1482905)) (node (lf 15369576645) (lf 8117540278809540624454) (lf 15369576645) (lf 15369576645)) (lf 7449731119) (lf 1135001672419213342)) (node (node (lf 99517413499043) (lf 1153042460416114702) (lf 99517413499043) (lf 99517413499043)) (lf 8117504253868195217548) (lf 17249050865) (lf 131952938975276)) (node (node (lf 97318390243469) (lf 855771900465889312) (lf 97318390243469) (lf 97318390243469)) (lf 1777817) (lf 3490125) (lf 13691191372))) (node (node (node (lf 42334217805837) (lf 999902478013808700) (lf 42334217805837) (lf 42334217805837)) (node (lf 11585104750433446281258) (lf 1153043561404153892) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1080992018976014504) (lf 16107044869)) (node (node (lf 14563877015) (lf 7305586271203111387150) (lf 14563877015) (lf 14563877015)) (lf 5436416071) (lf 132507057856689) (lf 102263037575198)) (node (node (lf 1384489) (lf 140747824349206) (lf 1384489) (lf 1384489)) (lf 122609439695047) (lf 3244303) (lf 125356003328046)) (node (node (lf 97318524477583) (lf 846777895350665272) (lf 97318524477583) (lf 97318524477583)) (lf 52232909938767) (lf 3473755) (lf 1032278))))) (node (node (node (node (node (lf 90119) (lf 16912449626) (lf 90119) (lf 90119)) (node (lf 105015105904783) (lf 990895282450038844) (lf 105015105904783) (lf 105015105904783)) (lf 69825364451359) (lf 3375461)) (node (node (lf 112711552868493) (lf 5903597691702104670220) (lf 112711552868493) (lf 112711552868493)) (node (lf 104466222637210) (lf 8560118009296671146032) (lf 104466222637210) (lf 104466222637210)) (lf 893003) (lf 1032197)) (node (node (lf 14563942553) (lf 1153003977508569102) (lf 14563942553) (lf 14563942553)) (lf 7047028805) (lf 141303419117745) (lf 15301640222)) (node (node (lf 3288670245) (lf 7305631311597431685142) (lf 3288670245) (lf 3288670245)) (lf 131406606491791) (lf 3293463) (lf 11677974574))) (node (node (node (lf 873787397950750854) (lf 16912466044) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 132503030833321) (lf 999917874867585112) (lf 132503030833321) (lf 132503030833321)) (lf 14832836817) (lf 3441009)) (node (node (lf 1187857) (lf 990876589812842508) (lf 1187857) (lf 1187857)) (node (lf 139100906021045) (lf 1153049060304551992) (lf 139100906021045) (lf 139100906021045)) (lf 7584194661) (lf 13825064988)) (node (node (lf 52231030448159) (lf 7010483402019495477262) (lf 52231030448159) (lf 52231030448159)) (lf 6107553867) (lf 8389566565) (lf 6040502302)) (node (node (lf 3154485291) (lf 8191183113528157863958) (lf 3154485291) (lf 3154485291)) (lf 132505178595533) (lf 3457325) (lf 138550545711156))) (node (node (node (lf 598021) (lf 113258154082382) (lf 598021) (lf 598021)) (node (lf 11363716799950966136868) (lf 8191183119025716002848) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 827491) (lf 3359103)) (node (node (lf 11879456909) (lf 8117360102938608271372) (lf 11879456909) (lf 11879456909)) (node (lf 13356277955) (lf 7969930296323065118788) (lf 13356277955) (lf 13356277955)) (lf 16980484269) (lf 138546787303452)) (node (node (lf 11476967587) (lf 7969840194643703595022) (lf 11476967587) (lf 11476967587)) (lf 100344827885064449117683724) (lf 141304224653501) (lf 8456699934)) (node (node (lf 26941055082509) (lf 8191327228716233981974) (lf 26941055082509) (lf 26941055082509)) (lf 52232775721031) (lf 3350935) (lf 12483280954))) (node (node (node (lf 1006739467) (lf 103364428587068) (lf 1006739467) (lf 1006739467)) (node (lf 66524279119913) (lf 8191345248612301635616) (lf 66524279119913) (lf 66524279119913)) (lf 13208364209366475784230) (lf 1026915279751708679)) (node (node (lf 10256777027746147745798) (lf 8191327223218675843084) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 56630687948871) (lf 8191327260602071187536) (lf 56630687948871) (lf 56630687948871)) (lf 62129856716849) (lf 95664357097502)) (node (node (lf 125906229502117) (lf 738675011350724630) (lf 125906229502117) (lf 125906229502117)) (lf 44535523106831) (lf 3383707) (lf 918828890037256236)) (node (node (lf 6936768500368374268044) (lf 990879889287249952) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 12765696389844703002698) (lf 3260753) (lf 125358150811726)))) (node (node (node (node (lf 548875) (lf 15301804132) (lf 548875) (lf 548875)) (node (lf 8781442908838841073806) (lf 990896381961666622) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 69825364353055) (lf 3506533)) (node (node (lf 112161729912970) (lf 8117206980551277395980) (lf 112161729912970) (lf 112161729912970)) (node (lf 33539064504365) (lf 1153030368069730352) (lf 33539064504365) (lf 33539064504365)) (lf 811083) (lf 138546787303429)) (node (node (lf 12483518602) (lf 828747003361427470) (lf 12483518602) (lf 12483518602)) (lf 13490512069) (lf 9445818464106941382832) (lf 1032222)) (node (node (lf 7046832169) (lf 8560009908611962896406) (lf 7046832169) (lf 7046832169)) (lf 8781650092566125297806) (lf 3244321) (lf 1026916379263713326))) (node (node (node (lf 122887) (lf 1080976068271849548) (lf 122887) (lf 122887)) (node (lf 8855234388183685070992) (lf 1044956070164627548) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14832771233) (lf 3252619)) (node (node (lf 5435957263) (lf 6051252709085342334988) (lf 5435957263) (lf 5435957263)) (node (lf 138551150198964) (lf 8117504244514963456060) (lf 138551150198964) (lf 138551150198964)) (lf 7315693613) (lf 835612)) (node (node (lf 52231030431759) (lf 8117288046444081840142) (lf 52231030431759) (lf 52231030431759)) (lf 13758980291) (lf 1693419988130267224) (lf 125351037190174)) (node (node (lf 11745468587) (lf 1153024868766679062) (lf 11745468587) (lf 11745468587)) (lf 16174948557) (lf 3309873) (lf 98964100300852))) (node (node (node (lf 598057) (lf 1135020364251758670) (lf 598057) (lf 598057)) (node (lf 103366442524836) (lf 8191201133424225517600) (lf 103366442524836) (lf 103366442524836)) (lf 57731139018789) (lf 3473791)) (node (node (lf 14027202705) (lf 7231970430594467725324) (lf 14027202705) (lf 14027202705)) (node (lf 1613893) (lf 8560262135479863541828) (lf 1613893) (lf 1613893)) (lf 8523751535) (lf 8456454172)) (node (node (lf 29140078338083) (lf 8117423154432903200782) (lf 29140078338083) (lf 29140078338083)) (lf 121509793849485) (lf 140754468700348) (lf 98967589650476)) (node (node (lf 90673421238059478307651620) (lf 1153043560464629782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1777753) (lf 3227973) (lf 918836587021303866))) (node (node (node (lf 13624254603) (lf 846773493613166640) (lf 13624254603) (lf 13624254603)) (node (lf 12416622761) (lf 1153049058693939232) (lf 12416622761) (lf 12416622761)) (lf 66528037642343) (lf 11677319173)) (node (node (lf 3825410071) (lf 1153049057351761932) (lf 3825410071) (lf 3825410071)) (node (lf 927851487757353094) (lf 1153043564356943952) (lf 927851487757353094) (lf 927851487757353094)) (lf 141303419363561) (lf 98962086723614)) (node (node (lf 1026919682631049378) (lf 846761402407813142) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 100949364644900102929465358) (lf 3260681) (lf 98967723868206)) (node (node (lf 8707709974640019669132) (lf 990883187822133286) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 68725718605853) (lf 3227993) (lf 13825458254)))) (node (node (node (node (lf 1138823) (lf 983142) (lf 1138823) (lf 1138823)) (node (lf 62125695688749) (lf 990899680496549956) (lf 62125695688749) (lf 62125695688749)) (lf 17248805085) (lf 3424615)) (node (node (lf 81604190059559036492267526) (lf 8117243009348296425484) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 68723570860077) (lf 1153042462697816112) (lf 68723570860077) (lf 68723570860077)) (lf 1958125) (lf 6040043548)) (node (node (lf 51129505521677) (lf 891797398144729102) (lf 51129505521677) (lf 51129505521677)) (lf 14027399365) (lf 958515) (lf 112158239719454)) (node (node (lf 15637749927) (lf 8191102048734865047574) (lf 15637749927) (lf 15637749927)) (lf 62127843434513) (lf 3309861) (lf 1135002772065714222))) (node (node (node (lf 1171591) (lf 112158239834188) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 140753058873448) (lf 3959857203) (lf 3959857203)) (lf 17248755873) (lf 3473785)) (node (node (lf 3288604689) (lf 8117288045344570212364) (lf 3288604689) (lf 3288604689)) (node (lf 34638576082975) (lf 1153042463503122492) (lf 34638576082975) (lf 34638576082975)) (lf 16175177957) (lf 1032220)) (node (node (lf 18144022470681) (lf 7969732108252646506510) (lf 18144022470681) (lf 18144022470681)) (lf 927853687049044106) (lf 1040507) (lf 8456454174)) (node (node (lf 11745452195) (lf 8191210135125922136086) (lf 11745452195) (lf 11745452195)) (lf 8855378520966094717072) (lf 3227961) (lf 112162668904506))) (node (node (node (lf 1384583) (lf 1135032458745249882) (lf 1384583) (lf 1384583)) (node (lf 1515687) (lf 1153025968949411872) (lf 1515687) (lf 1515687)) (lf 130307766132933) (lf 229383)) (node (node (lf 10403111059) (lf 8191210129628363997196) (lf 10403111059) (lf 10403111059)) (node (lf 11953940559313576148996) (lf 8117504250012521594950) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7449927759) (lf 94564040146974)) (node (node (lf 88255274378863047984037892) (lf 1153035863346249742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 130305886822541) (lf 1720444884831944766) (lf 11543429164)) (node (node (lf 97318390292645) (lf 792721505682587680) (lf 97318390292645) (lf 97318390292645)) (lf 12691900403601495359512) (lf 3260743) (lf 125358016593996))) (node (node (node (lf 11476885643) (lf 936852083230507068) (lf 11476885643) (lf 11476885643)) (node (lf 94905178124558541550665770) (lf 1153018272636338212) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506789388457) (lf 13691314252)) (node (node (lf 5973155865) (lf 6789077437138304417806) (lf 5973155865) (lf 5973155865)) (node (lf 113263053914246) (lf 1153049062720471132) (lf 113263053914246) (lf 113263053914246)) (lf 132507191877809) (lf 12482723870)) (node (node (lf 11745435815) (lf 936833394955386902) (lf 11745435815) (lf 11745435815)) (lf 114912858267791) (lf 3244301) (lf 113261375242286)) (node (node (lf 105015240155307) (lf 990888685380272176) (lf 105015240155307) (lf 105015240155307)) (lf 16980353229) (lf 3359067) (lf 16107044950)))) (node (node (node (node (lf 1597579) (lf 138554572243056) (lf 1597579) (lf 1597579)) (node (lf 91882494582086001678942224) (lf 990906277566316624) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14967054497) (lf 3506539)) (node (node (lf 927820697673220230) (lf 828747003227209740) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 68723570810909) (lf 7969885253729721565240) (lf 68723570810909) (lf 68723570810909)) (lf 1958059) (lf 12080021532)) (node (node (lf 34636831121431) (lf 140747824283662) (lf 34636831121431) (lf 34636831121431)) (lf 15638143177) (lf 13651140117477859147826) (lf 113255738097694)) (node (node (lf 12416589993) (lf 6936804516513626652694) (lf 12416589993) (lf 12416589993)) (lf 12396716465226540220432) (lf 3227943) (lf 12080300084))) (node (node (node (lf 139271) (lf 1080976069211586636) (lf 139271) (lf 139271)) (node (lf 3959840787) (lf 8191147090228696973344) (lf 3959840787) (lf 3959840787)) (lf 1153043565163249824) (lf 3391869)) (node (node (lf 10805715087) (lf 7231862344203410636812) (lf 10805715087) (lf 10805715087)) (node (lf 1432179320012783646) (lf 1153043563148984382) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 16980484325) (lf 112158642372636)) (node (node (lf 1297054836503805968) (lf 8191147080333092323342) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 51132727140365) (lf 14020088513050675347516) (lf 1135032458745249822)) (node (node (lf 12550758539) (lf 8191246163922941165590) (lf 12550758539) (lf 12550758539)) (lf 1810649) (lf 3391803) (lf 125356808634426))) (node (node (node (lf 1384601) (lf 138546921832568) (lf 1384601) (lf 1384601)) (node (lf 1564823) (lf 8117504229121800667168) (lf 1564823) (lf 1564823)) (lf 129757943210148) (lf 1105950)) (node (node (lf 12080840850) (lf 8117459182130410602508) (lf 12080840850) (lf 12080840850)) (node (lf 15369609413) (lf 8191327255104513048646) (lf 15369609413) (lf 15369609413)) (lf 16175194319) (lf 94566456066078)) (node (node (lf 125905692565667) (lf 8560289127390813863950) (lf 125905692565667) (lf 125905692565667)) (lf 8707854109071898132620) (lf 17249042672) (lf 11543707692)) (node (node (lf 103915728511117) (lf 882793498230161440) (lf 103915728511117) (lf 103915728511117)) (lf 104576584825608357357961290) (lf 3457359) (lf 138552156323916))) (node (node (node (lf 80999653353768227677749252) (lf 1044938474623098940) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105016045559979) (lf 6789194543922755797030) (lf 105016045559979) (lf 105016045559979)) (lf 128108407095464) (lf 16107044871)) (node (node (lf 1319065) (lf 7969669057857863204878) (lf 1319065) (lf 1319065)) (lf 5973286983) (lf 141303419347153) (lf 13690830878)) (node (node (lf 2751782949) (lf 6493974572352735019030) (lf 2751782949) (lf 2751782949)) (lf 113813078204559) (lf 3326223) (lf 11677777966)) (node (node (lf 105015240155279) (lf 990893083426783288) (lf 105015240155279) (lf 105015240155279)) (lf 69825364451415) (lf 3490139) (lf 15301640282))))) (node (node (node (node (node (lf 548871) (lf 1032282) (lf 548871) (lf 548871)) (node (lf 105015105872015) (lf 999902481704796220) (lf 105015105872015) (lf 105015105872015)) (lf 69825364418639) (lf 3391845)) (node (node (lf 94567664820362) (lf 6493893502061884063756) (lf 94567664820362) (lf 94567664820362)) (node (lf 103366643761306) (lf 1153024870511509552) (lf 103366643761306) (lf 103366643761306)) (lf 892971) (lf 1032199)) (node (node (lf 102264984453258) (lf 720660612304338958) (lf 102264984453258) (lf 102264984453258)) (lf 5973352521) (lf 9445818464107210014928) (lf 16107044894)) (node (node (lf 3825541157) (lf 7969714098252183502870) (lf 3825541157) (lf 3825541157)) (lf 8781650092566125297862) (lf 3490079) (lf 918829987535618094))) (node (node (node (lf 106501) (lf 927853679196356684) (lf 106501) (lf 106501)) (node (lf 132503030833297) (lf 1044953871141371992) (lf 132503030833297) (lf 132503030833297)) (lf 17248788697) (lf 3457393)) (node (node (lf 1140973581) (lf 999883789067599884) (lf 1140973581) (lf 1140973581)) (node (lf 139100906021037) (lf 7674728343549600366652) (lf 139100906021037) (lf 139100906021037)) (lf 8389533805) (lf 704540)) (node (node (lf 34636696838159) (lf 7305631307199385174030) (lf 34636696838159) (lf 34636696838159)) (lf 6107521091) (lf 8389566517) (lf 8053768222)) (node (node (lf 3959791659) (lf 7969840199041750106134) (lf 3959791659) (lf 3959791659)) (lf 16174948559) (lf 3522861) (lf 12080627764))) (node (node (node (lf 335889) (lf 1135020364117262414) (lf 335889) (lf 335889)) (node (lf 12685090997) (lf 7674692299359418548256) (lf 12685090997) (lf 12685090997)) (lf 843875) (lf 3383707)) (node (node (lf 14026940557) (lf 8191147079233580695564) (lf 14026940557) (lf 14026940557)) (node (lf 13624713411) (lf 8191291225207982391364) (lf 13624713411) (lf 13624713411)) (lf 15906480301) (lf 8456421404)) (node (node (lf 11476983971) (lf 8117414147233648443406) (lf 11476983971) (lf 11476983971)) (lf 100344827939109294114947084) (lf 141304224522429) (lf 138546921832478)) (node (node (lf 33538393350157) (lf 8191345243114743496726) (lf 33538393350157) (lf 33538393350157)) (lf 52232775720983) (lf 3547567) (lf 8412634134196832010298))) (node (node (node (lf 9597722763) (lf 846764697520144416) (lf 9597722763) (lf 9597722763)) (node (lf 66524279119897) (lf 1153042461624074272) (lf 66524279119897) (lf 66524279119897)) (lf 1908841) (lf 94564845453319)) (node (node (lf 10256777031044749778950) (lf 8191345237617185357836) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 98530627489893313900199942) (lf 8560262142076933308496) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129454063665) (lf 95665565057054)) (node (node (lf 810742502202319010) (lf 747682210605482006) (lf 810742502202319010) (lf 810742502202319010)) (lf 52232238784527) (lf 3178761) (lf 918828890439909420)) (node (node (lf 8707709976289488486564) (lf 999887088542007328) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1810525) (lf 3342673) (lf 131955220676686)))) (node (node (node (node (lf 286739) (lf 138553766936676) (lf 286739) (lf 286739)) (node (lf 8781505959783715651726) (lf 999903581216423998) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 1827022) (lf 3539301)) (node (node (lf 112161729937549) (lf 693636815382560780) (lf 112161729937549) (lf 112161729937549)) (node (lf 33539064504349) (lf 1153035865627951152) (lf 33539064504349) (lf 33539064504349)) (lf 811051) (lf 1080989262411497479)) (node (node (lf 102264984453258) (lf 846761401870942222) (lf 102264984453258) (lf 102264984453258)) (lf 14027399367) (lf 9445818463007429755056) (lf 112155958018078)) (node (node (lf 7046897705) (lf 1153009475603660822) (lf 7046897705) (lf 7046897705)) (lf 8781650092566125265038) (lf 3277089) (lf 95665565417518))) (node (node (node (lf 188423) (lf 1135019264605601868) (lf 188423) (lf 188423)) (node (lf 1080961229026328720) (lf 140752253567068) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 17248788641) (lf 3408249)) (node (node (lf 2214731789) (lf 6493974566855176880140) (lf 2214731789) (lf 2214731789)) (node (lf 138551150198956) (lf 1153035866433257532) (lf 138551150198956) (lf 138551150198956)) (lf 8389501005) (lf 16107044892)) (node (node (lf 10551960982613844549646) (lf 8191075022739054264334) (lf 10551960982613844549646) (lf 10551960982613844549646)) (lf 13758980235) (lf 1693419988130267192) (lf 131948912263198)) (node (node (lf 11611234467) (lf 7674701301061115166742) (lf 11611234467) (lf 11611234467)) (lf 14027432081) (lf 3522869) (lf 98964503052340))) (node (node (node (lf 79791760605869320014184452) (lf 138546787336278) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12819308711) (lf 1153024869437767712) (lf 12819308711) (lf 12819308711)) (lf 107598678076773038304280644) (lf 3506559)) (node (node (lf 1204243) (lf 7674692288364302270476) (lf 1204243) (lf 1204243)) (node (lf 55530505150531) (lf 8191345268403510935620) (lf 55530505150531) (lf 55530505150531)) (lf 7584211023) (lf 138546787581980)) (node (node (lf 55528357437477) (lf 8191210130727875624974) (lf 55528357437477) (lf 55528357437477)) (lf 130306155323589) (lf 139104060407996) (lf 810742499382820908)) (node (node (lf 90673421238059478307651596) (lf 1153049058022850582) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 66526426882121) (lf 3293509) (lf 113263388508236))) (node (node (node (lf 10403045515) (lf 846777891659677752) (lf 10403045515) (lf 10403045515)) (node (lf 12416622745) (lf 8560036937906308562980) (lf 12416622745) (lf 12416622745)) (lf 66528037642341) (lf 11677319175)) (node (node (lf 5972893719) (lf 693636815516778510) (lf 5972893719) (lf 5972893719)) (node (lf 927851487757353094) (lf 8191345279398627213400) (lf 927851487757353094) (lf 927851487757353094)) (lf 132507192074417) (lf 1080962874132037662)) (node (node (lf 1026919682631073957) (lf 855768601662570518) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 100949364644899552838074382) (lf 3293449) (lf 810743596478529582)) (node (node (lf 8707709976289488437388) (lf 999890387076890662) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 68725718491165) (lf 3277145) (lf 737366)))) (node (node (node (node (lf 1204359) (lf 16912449638) (lf 1204359) (lf 1204359)) (node (lf 62125695672361) (lf 990900780008177734) (lf 62125695672361) (lf 62125695672361)) (lf 14967087265) (lf 3457383)) (node (node (lf 81605370651179753903570950) (lf 8191029985643268849676) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 68723570860061) (lf 1153043562209460272) (lf 68723570860061) (lf 68723570860061)) (lf 1941707) (lf 8455962652)) (node (node (lf 51131384602653) (lf 936833394418515982) (lf 51131384602653) (lf 51131384602653)) (lf 15638012101) (lf 811091) (lf 1135019264605519902)) (node (node (lf 11879653541) (lf 7010555464011580047382) (lf 11879653541) (lf 11879653541)) (lf 62127843418129) (lf 3326245) (lf 102266661453876))) (node (node (node (lf 1237127) (lf 1135019264605634636) (lf 1237127) (lf 1237127)) (node (lf 3557187619) (lf 7305649331493499338784) (lf 3557187619) (lf 3557187619)) (lf 17248690337) (lf 3187075)) (node (node (lf 5436088337) (lf 8191075021639542636556) (lf 5436088337) (lf 5436088337)) (node (lf 69823216705583) (lf 1153043563014766652) (lf 69823216705583) (lf 69823216705583)) (lf 16980517101) (lf 927853678659469340)) (node (node (lf 18144022470673) (lf 1153012773601722382) (lf 18144022470673) (lf 18144022470673)) (lf 1679437) (lf 1007707) (lf 125351171489822)) (node (node (lf 12550791339) (lf 1153025968278323222) (lf 12550791339) (lf 12550791339)) (lf 6107619411) (lf 3277113) (lf 113262180548666))) (node (node (node (lf 1253521) (lf 138546787582042) (lf 1253521) (lf 1253521)) (node (lf 1515671) (lf 7969885240535582031904) (lf 1515671) (lf 1515671)) (lf 130307766132901) (lf 1105948)) (node (node (lf 1253523) (lf 7305793435686459179020) (lf 1253523) (lf 1253523)) (node (lf 13758931139) (lf 8560226107782356140102) (lf 13758931139) (lf 13758931139)) (lf 8523735119) (lf 1080958476085461022)) (node (node (lf 88255274414891845003001860) (lf 8191327224318187470862) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 130306960629901) (lf 14093884496544365527102) (lf 11543461932)) (node (node (lf 97318390292621) (lf 828750302701617184) (lf 97318390292621) (lf 97318390292621)) (lf 1549304248486395928) (lf 3342663) (lf 13691043916))) (node (node (node (lf 13624369291) (lf 972880880249536572) (lf 13624369291) (lf 13624369291)) (node (lf 11585104751533025091634) (lf 1153024869706203172) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 131957033566408) (lf 737285)) (node (node (lf 1253527) (lf 6936651389728249266190) (lf 1253527) (lf 1253527)) (node (lf 1646665) (lf 1153049062854688862) (lf 1646665) (lf 1646665)) (lf 141303419347177) (lf 918836583665713182)) (node (node (lf 11745419427) (lf 990876590483931158) (lf 11745419427) (lf 11745419427)) (lf 122609573945487) (lf 3162383) (lf 11677646894)) (node (node (lf 97318524510351) (lf 999895884635029552) (lf 97318524510351) (lf 97318524510351)) (lf 16980353229) (lf 3391835) (lf 983126)))) (node (node (node (node (lf 1335443) (lf 16107159664) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795094032) (lf 999913476821074000) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 17248805073) (lf 3539307)) (node (node (lf 7600842263877932630150) (lf 846761401736724492) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570745373) (lf 8191246182614638837816) (lf 68723570745373) (lf 68723570745373)) (lf 1663147) (lf 98964502642716)) (node (node (lf 52229017165847) (lf 6493974567954688507918) (lf 52229017165847) (lf 52229017165847)) (lf 1663051) (lf 8389599349) (lf 113257751363614)) (node (node (lf 15637815465) (lf 7010591492808599076886) (lf 15637815465) (lf 15637815465)) (lf 12396716465226540187664) (lf 3260711) (lf 12080332852))) (node (node (node (lf 335879) (lf 1135019264605880396) (lf 335879) (lf 335879)) (node (lf 1482805) (lf 1153018272367902752) (lf 1482805) (lf 1482805)) (lf 1153043565163184288) (lf 3416479)) (node (node (lf 11879456911) (lf 8191093036038052151308) (lf 11879456911) (lf 11879456911)) (node (lf 12819325103) (lf 1153049060707205182) (lf 12819325103) (lf 12819325103)) (lf 15906676941) (lf 113255738097692)) (node (node (lf 10805772432) (lf 1153018271159943182) (lf 10805772432) (lf 10805772432)) (lf 51132458639373) (lf 14020088513050675216444) (lf 8053899294)) (node (node (lf 1417261) (lf 8191291199919214952470) (lf 1417261) (lf 1417261)) (lf 1777861) (lf 3522875) (lf 131953878499386))) (node (node (node (lf 1646745) (lf 846753702403866636) (lf 1646745) (lf 1646745)) (node (lf 1368215) (lf 8191327234213792120864) (lf 1368215) (lf 1368215)) (lf 129757741613220) (lf 9060401182)) (node (node (lf 1237015) (lf 8117504218126684389388) (lf 1237015) (lf 1237015)) (node (lf 1026932878649893058) (lf 8560262136579375169606) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 16175194287) (lf 11677319198)) (node (node (lf 125906229436579) (lf 1153043559927758862) (lf 125906229436579) (lf 125906229436579)) (lf 8707854109071898083468) (lf 3162371) (lf 138550008840236)) (node (node (lf 103915460010125) (lf 891800697484918816) (lf 103915460010125) (lf 103915460010125)) (lf 12765696389844770185298) (lf 3490127) (lf 13691240524))) (node (node (node (lf 81000833945388945089052676) (lf 140750105632828) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105016045559963) (lf 8191147093527231856678) (lf 105016045559963) (lf 105016045559963)) (lf 131957033337000) (lf 983045)) (node (node (lf 1515673) (lf 8117243010447808053262) (lf 1515673) (lf 1515673)) (lf 7047028807) (lf 141303419347121) (lf 13825064990)) (node (node (lf 3288670247) (lf 6789122477532624715798) (lf 3288670247) (lf 3288670247)) (lf 122609439694991) (lf 3162391) (lf 131953073193006)) (node (node (lf 131404458762415) (lf 999900282681540664) (lf 131404458762415) (lf 131404458762415)) (lf 52232909938719) (lf 3539291) (lf 835674))))))
set_option maxRecDepth 524288 in
private def p17093 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14ca58fc0c101412c7626183f70a912c161db83e906460f72328c933023a2412323c32507b918fe2b785ad044118e625585428c6f02fc0504633834a186a1c4c49b071118c616282f08c5b004c2b3462980662eca313c035176118861918b1c8c3f1004589461d8a722c122c7c4470b1d184629a8b368c0f03fc58f444f888a113a230c44708c10556014815482af00a40ab41538052054a169c02b05a50b5601582d48103009c040407d804e01f203fc02700fd039601780e481c700bc07140e7805e039a070c02f01c102560168094812f00b404b4173806205ca0b8c03102e10ba601982e885d700cc17542e780660b9a2aac5350aa9118e22384628c0718fc30345e58c8e18422cfc6210b3d175631085e48b9b18842ea45c78c5a17322cec62d0b39160631685808b5f171c2d745a78b8e169a2edc6030bb5161e30185868c3718a430d46098c52189a300c6330c61174631986088b8b17142e845f38b8a17ca2f3c5c50bcd175e2e285d68b8718042e145ad8c0216b22d0c6010b41165630085948b9718e42e545c18c721702009c6370025166631b85988927187c24945718c3a124a027c571009d15be2b7804e8acf159c02745bf8b7e171c328855684f3101415c82770a3614d413c84910916155c5abc6490bef18fc2fb83e48a7714d45ab42758a7209d213bc53904ed09ee29c827a8a6714cc29d45438a66150a2a0c5330a810f8629b83e087cb14dc1f243dd8a6e0f721efc53707bd0f8e29b83e288a311142284453888a114a164c03b05912e7e01a8baa973b12ec5ce4b6f806a2dba5bdc3a517452d2625c8b9e965f06b45bd4b0b89ae2d2257cc191165d05e601c817885e300ec17842f580760bd2176c03b05d90bce01d82f2918300ec57c409f806a027a051c035014503a601b80e8814300d4050409b806a026a04ec0350139157e2998b0a85df00d417741c78a662e920e1c1c703862302009c55f00252ece17d8b7e9763026c038807380e612825d7c81d0f0608543af4bad8042006419a42ef81820dc45d542c985920bba5d5c07301392ea60db82bf041d2e9e256815103992e9629b853510b12e761138b9c97471374195838c9743005400b8108973f13741d2850a973b13741d4850a8b7714cc2dd4b9b95f61812322c5330c892e6629284ab0a7b14cc29e45a58c5216925cbc4dd074e0e3a29fc5330a7d2c160d58b04972b13741d3850a966f0edc1fe83de8c8b14f459b86448bbb18a42ee4b6187fa15422ddcb610b75168e30486330b452e4e24e850a972307dc0fe82888a0f13741d385068c1718a4305458f89a6118209dc39f02761794310858e8ad718b42b5804e96ff0e7c5bf804e971f1b7c15b86f48ad3013c2b48152971b162409d4b8b8bd215fe31b857e970b04e45c285808b6b2e1c09e458d8b1a04f22d5c5b50b5518ae294851d8c6618ac28e45ed8c5a17b25c4c5890aef18dc2bb4b878bda2e16316858c90872e14421884e970b0ff420388468ae718e42b94b838196018a2b4c5930ad115b6027856d0bdd2dfe5bf856a970317b45bfc62d0bc52df61138062821b0304031410b821a006408548438802210a5bdc22316f3137c1074b77858a0f0a2efc6030bbd2dd60668062963b14e41f58b1c96e7171c2df46178c52185a322c64516812dc6269855096df02fc04e42e585ca11825acc51316b12db61e18b6b85ae00925b4c3a507152d9e195835896cb15b402745b58c5a16d22dcc6010b712d8e25c850696b713345ad4b3d8aca154231ec4cd0aa1186e30d84928ac3158431e456587da14dc32286490aca158431d85f7167a12142a04b458a6e0c8c2578b4496c3159431d853c96bf06dc2504b5d85ba0d625adc5130aa117d632385f496b314dc1f084890aa1155e29a855696af135c2ab45138a66191432485650ac218ec2fb8512966b013c59a826a8a270f841ef84850a2614ea117c0d5021108ae117805904552d5626e84a086670ccc19880248aa714d4269855288cb111c2324b4786562d1a2fec195032211722b1c5630bf92d4e25783e9080214d45a8853b0c7615943228b1296a3100419284d70a6a144c2a88b1507b92d3e31f85f6969b0cbc1968024962b2c542fb4b4b804204220fcc1f90461185630a864a9693101c2a845d98c5217625a3c4c716552d1632485610bee19142b2863b07d214ec28983dc968713345a0c5350aa52cfe59b86448c2b18cc30a4b3d8a6e0fb41ee85130a7d154629a855096770fcc2a44b398bea2cde323863a966b16dc2b6c6210ad92cce0c8814302d52cc607f8062965f050c0b44b2d861a0c3c1ac4b2b83621282594c0d301b92c9e0c58268964b034c591c0ff01b9040e081813e964300ec1898062963f034c12480dc8b2718e42c945d38c6e174a1d5c3ab00c52c7613d851b07c52c6e06280888a9712f42a54b198636018a2acc53505722c445848558962f191c2dd4b158ac21922583c4b3160d2c062228529095a2c02589c53509ae1542588c53505720a4c0d38278961f0594586c2dd08bd2c2e29384b1053614f2584c6490b7b18fc2de4b0780f60742582c23504e92c0e0db8282960305442294aff8a6a17d42fb85650ac218ec324853b0906154257ec5770c6e178230cc4930c9218fc30c4afb8c8e191257cc2c905e911e602b805d046511de23b806108f1) (ReplayFast.packedGroup 6 0x74c05f86268e471024395872307f61cd2204c409108a100c428440988120ffc4244cd18aee15fc04b800901c1333e25e854e999b0a0c665c4990a9d33260ae8148998f190430584529987330c0974cc5817a2ed2661c5870c9d09de14782769983030c600c069010d2b962538c0095bb147c287495792ae2b941b28adc80ff019403f4b0d897e2c3203fc0a700fd03962c180e4997f0c440314cbd86c20bb21ebc52b07ad32ee187837505d932e61a88088996f0ddc060809c83df0dd404e41e583ca12640f74cb586260bc2659c16718e605aa658c0c3011132be059833b00fd32b603280a7012d32ae18882ec827b162c09e4ca986720b4a653c06701760222652c0d101d1328e0698c169943066c59045e18ae6172c650400d8736178c2f085c70aee0b4c006809699430cfc08a82d3001a01fa163c2c705bd327e004807e993b091c592406b80d601b42504c6f88b20b7a34bc19118dd1a561f9854c81f703ec5e646938d261a542008696993702ec0434c998186018a1b8c37106f21282154c2a9188d080625a850683ef0df41c184a083a707dc10084a08397072c24381d2988b0c5c6224b8782722e1c1e94c97806232562b785b98b7209a2649c5a102e532461bf8b9e991f061c1344c8d87020bb22e6c1790036026a173c1a103321172001c5cd16ca000c1734c29861a0e045e84b19819a2c6258dc1e7163607b2007c00f02a516de05d8c2884d72d9429585b704d515a60a08568991702fc0fe8230991300540288088990f019c04f4c85987e0832641c05900ae09c2404c46d1011320607e813e9717038c5c583d298ff11a440a4c7181ee31c263ec01901b931ee18a82de98f319242de827697832f0410d4c77833205aa49bc02f126e24122b6c56d07a52c9e2b785b9164d31d624a8499041d31ce260845a98e3034406e49378062097c49b4c6f8286059a636c0c5010d31ae0dd828298d3117c0cd845a98cf04045944c558a423152632c0bd0c25318e28084f509412f4e1db83e497772c141f48bba8a1f2f4c2a8450d8a1e125428642e5888e0b92630c0f901d116362b5858c98bf13040f54c5d88de14b262dc4c307ee153a5fac2cd089d18be3178450978718bc2964b67896e2cea587c31705bd1e3e2338baa8f1b0e8c5b34749898e2c3a108c4a7042214943a485328edb1934325860b0e971804228852f02962f0a108c2110e960a5c3b8474b894e15043a4c3ed0ef1084625382110516150429e83ed07de149c3b7878d0f0e188e16e84bf0496117a108c4a704220fb4311853d0a3e1e3a311c3ef07da0a7c14e876f0ef61dcc16e84bf17ea1d2a108c4a70a822fcc14f876d0e92129c26681b105060acc5a0864d0c12188c23384eb04221dec628c1650982079a311c62302ca1dea311cc510ef5180e3018622986730cc3254c5988de114462bc62f0a5d3156237844e8c5f180c3174c018a4e0a4429e4bf989822fe22ebc0670176021c0448c3f01360d7e19584e118010046008800906ca025c17385d70af90d6e05e813e86af0d7c24b835a869b0d5c1a684a098a706ec1434c5189821172627c0270166159a2dac04d0096011c2da83d2871f12d423e438987120e3a2d6c033005e26f210ec56f0b5a0872608c05d18213136070800f02e1312e18982f29893125424d835c9803131c6004af789ce2bda623c4c50a9d0d4e1a483530941311622c8480988701a40444c4180ea04222bcc065012e01fc2b98578987f019c05d809c987b2d0461dcb0904e930e65b2804f0b06175c072801105cd30de18380b716fd30d60338086986718042974be387fa2f8a618c0ab015228ea617c0ff048e09c21cec0b7015a247a1ccc39900920e72616c14102e530ae05f81fd0c4d163e2a986150b1d30a6033809a984f0c343184c258c02192a611c2930d393086610828d051e1a62610c75105321a8260fc1fd017e08a260ec29d0d31306e2588540829b08dc0a682429833030c0474c1780d2042260ac06f02112fee5fd88009827147c29f4c1180ae08c2607c2bf036e0a22606cb8b01c90f565b285ef07a9302e257854097f70fcc40e83e707e21f64257832307c2158c3218bfb103530260a8852908a1301e15d8c048c3b0a4430e4c0589b2155a601c1ad03d530060d684a086df0c9426d836e97ff0ccc2504bfd8a662cfc2aa479389b21e4a5fdc51f0a652eee2578bba97f3059422e4bf78a261552319c4db0c652fd60b2845e97e70a74293853e97e3127c0f5436d864a024c26d836c97df119c22e4b3996720f82570c3c915c10b5e16b83c297db09fc08549c5938a046c4ab4beb82ca2fa6260845e97cf0a942a74be589c212825f1c51f17b12f8625585250a6501c603880a297bf01ac0434bdd82b6079a5edc3eb07c12f6657f83dd090a12242998bd7967e15425eac3cd0a592f4e59f853c97a30b141764bcf85be0f0a5e6c0d501d12f2e5a783dc97930b4c2e2804e978f12f42a44bc58a42113a531c6270715296e5318a5b0792263a5e1c2630499184e037809a8bef0c941db85f70c252f062d6856e977f2eec1f045bf857216fc13c4bbd80de028a5ddcb390a852d761d1832b097e0fc45ae4bb9897e2d725dbc4c30a912ed6037809c97670e8c1958386976312bc2994bab897e0b7422d4ba5897a2cea5d1c51f166f12bc1f48b051672)) (q (ReplayFast.packedGroup 6 0x9d429e446b88de11ac4094569806215a2167c2d1059e18b2319c4450c652c5e25d8b169b1b12541c34d8b852e1ad269ac4d91a6936260e880b1039933a66748bca827703cc05b813a8c6712b43194c258c7a309462e4d1b88021c7a39fc1ab1a3511a6234873e9b0f13342ab4d8587fe2c126c1c4fb0941360625c8b5e9aff02f404d448787fa121c3084d73864a35ca619cc330c7935f6401846f0ff935ee0648232822301bc0884d79881a14ea6bbc3ad06ad35d64af811b139935ce26b8bca9ae313345e5464787da191a00fc01b003d31361c6859d866232d22b4c17d0ad116062c0859d189935be03280949adb076434b4d6b86c22dfa6b4c2a7188d359e07e8b289acb02346af808e9ac712e41d68508874b0cac1d283589ac3023467681bd050d357e00c805701b934f6279806a96c70e9426e8b6297cb06dc5f24647876e0fec323481989be06b4111881880032e2c000856c903334f410642e585ca20626adc4b91ab52c2615c8b0899e706ec679401185f60042604c4ad18112c865908063006a0e223b6c5210ed9325e0148c969abb01642404d5b875a142a247c5f90bfe14745b9848f04f5356602f80570769355e408846f103d35560d682230419354e11183d69aa30b1416f4bf589ba0e2a274c4cd09d12f56284835908ce2fd25d5cbab05ba119c5ea83c297ff13745ff4b8b81de2e2a16cc3c305b2354262ec52118b9354606d806299c72d3c1f04b0984f22c24671484f8816213a244c48907c9353e24f820c9a0b0fac6824d4d880e1fba6a5c4d70802155a6a4c1ad0419351e1d6843e98bf06c462f4d45812610344a74d438532069410a81ce86df024c1b74d41836208a269fc4830c8929a62378a688a67129c299401f803e041a69ecca703d133860098ce098a306b46284bc388de2f0c26a446188da118269dc6111a732c545b04d37899a2d82686c293034e12a468645a3894a085460485a3174d32c60348cb09a6b0aec5a04c79857231e45a0424188a209042974d1b864a346a699c49d03d534c625a845a9a5f12ec0f44d2d897607aa232c4d308c933c65818c6b02f12c9e0c58b2688bb059c678845c9a5702f404e4a39832608b24cbcc3f19fe142a49cca39132e046c49c4d21874a34846924b5f89be2d7a694c065014e0202672c4df19c9349e55b894b025226b268ecd1d0511349625c83a51a1d29464a689b302362942673c2a719cd348e05e86269a4330f41c54d1f80d602321eac30b07a934760d882b09a1b343413d4a4b9a3a10542118a4a9a3b29342178ab29a37136c30d4d19893e07a22cfc1710b3e160a1aac4cb06a9345e03081788287050c0bc4463899611b42314b89971204e268ac46d0a5d043e034810e9a27017c02e848094d31354301c60309d117de2fb82e4926329a44988129131934461d18d0f86560d72686c5190c3529966418102839f01ec25981ce948b017402b82289303261c094892a9247248c4c08129149926ae19e83a0928724b44c4812914c9248649089ab024623da490c11f0236252247ac8f5148a25fc094892091eb250c4d2812311e9224645b888502522242685c1b105460a1a684c32507c9341e09188f286ab11b4275434b86960d542504c1198222a8a62cc4a518b1341619183e29a0701ac0444b1b83620a1a0f6cb1b00d207b2680c4a508de135430184ea99ff03140474cfd892a126c1ac4cfb89861e32665cccb050d26a626884ea928f251c525811b13512c0e15f8b02969700745a54cf9809e179c1cd4cf780b6017c09f4cf5818e3002531c49d093e298a551c0c9027d2a7655189a307962a72066c0cd046533ce647828888bb11fc22e4cf18c42018418b816708b933be25481ce8c43117c634816689270c8c249861b16e617ec3104bcb96c20edc1fe8bcb0c9133b6034808c97bb12ec28541b5835e2f720bbc15b036a05dc0a44ceb895614942284b3986460fa459c8be087570ebc1d54ce9894a11bc305860909aa0ce42744c53880a0fb45ac448b991e314a13ac63b091609d2673c1b1050533960d684bb0941338e20285548abf157c59f8c069987136420680931986155a647c01b003e04225dfc32307d22efa45dc07b053222ea13bc23504ed000e017800281cb0bf407245b9830e16e261bc0f3186d17de20185f68af3029c2bc4c2381d6323a2f0c0af0bc1004605680108b7f10142df42d386160b4a428c03710a12fee1fc8bfa851b0a346114c1d85363072666c0c519c532961bb8b1e99370c4c176456b833615aa637c2a5199903de07b8ca4988b066c6224c55862e31ba26ac4a518a90b9626a82e4990f0c741784c31815a30c21cec0b9073930e605d8c3896cf156c5b34c3d80ce326a49bc02d126d300e05d8c8697a30c345e849438236047c4a14b178446300a1b6c40306d909d658b8274890f2c542ab44838906121c61e4ce3832e076c1194ce1860e02e42b34c3f818e023a61cc067187e138404d40e580660f24001cc390006000407241b988b605a2039c1b9041201ca66fc0c106ee2ed266ec4dd0a12336e24b838c99b313841c5456b88b205aa1ebc4bb0a110b4e07a83d6800f00ac2e3856b000e0b4a66bc0c51801335605f86128af30cfc2bc4b19833e2c62669c07700ea128219ac077066932e60638cb89707137419584b90941214607c8b82908b) (ReplayFast.packedGroup 6 0x2e3ec82150ee500260bf85810af60254004800b0b3d12be0538b890d110ade15b8c0487bb0c8c1f583dc8323065c12641438322050a116c4af053e0fbc1168b068cc708544d4432d865a0b2a32cc659053e198a4adc323179523766a78cd891770fcc1544165898206c41518d0b02ca1d240f6489795aa0cec46e448789b2121a1f4c3e90d51220e1f783eb1009215e46981c514ed18e62928638907f0acc5fb483586322dd2328c651024e04844c7481981de0f241b28b308ee30d9c094839b15fa32b209dc307027508a625882288e7f02bc6d64569805215a2367c5370e7d1b2625d88188cc31374330469f85761dc2347c5271b2d07be06081ee87730ee46c9468b87ea33ea344c0a71add001601780048cd712e45ea46698a723432333c185192d199666981088cc30cac690465b8932298a320c2bb1a8918ae2908bc28c3b148462c40e581de03922d6c24b1ad9076e0ed8cd68a83150452a8a6b025a24ca2a0c541157a04844af4541824a048c4a8429b853e0a6c34f43b5876a0a7c14e874c8a1f0a9458144f99602202a275c9c912b6046c53344938c7a2e6c26a447b87de2ec2232c2a5199d11564de8365137d1136090811d120109ee1d18bb3071230e46244229834e0a5413d419f96c62d240cf84b909ba0cac69280c5168e2d7c1144407870a0dfc250423184621b3c42b83eb107d08c611883ef07d21b221dacc1d0d390e0e01380b30add0d3e02d805908fd0c3e2038c24839b12a40d2821503990b2607780e284631ae41f68834845b169432085408437223c08d88828433149c29942098242049c4be420387fe2e8a0e4ca871192072453a41f78a92131415541e3834a054414c8b0683c314dc2494175856e18720a3c4cd09d504462928bba813f0864593408b899a129c2874081896a117a039c4450c55019e0a888ba807f129c2a0403d895e2efa002c031005a16b44ca890100e6001401e889700ce020425c84bf15f200fc4c989cb011626640e286690cca08c422689bf069e26e2045c0bf1471020603985ad010212d404f808b137e00c44ca806700e6020425a8af9132600f444b833b0cc21a240e2844d133213ec4e5408b806226540338073010212d457c8993007a225c2d6830f0a0213e46a88999139626e40e2844d0cc9020601689010b5a02044df80c11b71020604089cb0462022a040c08100ce00f444b800500e600b44808031132a065422a84571372264c19d8661038a266405f822c8117019c01e88970cd21a2c03d865a8103019c01e8897006226542d68af9007e264c4e582310d1e1a2c22681751aa226e2033c03d112e01cc01889950b5a131c25d84c1007e272c033830f02ea26fc118868a80cf01cc26084bb098e00b448085ad1aa226e403389bf01820ed2033c5ad0062265403984bb098200fc4e584c7007a225c118833b0d1500f60028073005a240401889950b5a300c1ba89bf007a131c0f084bb0982264c01f89cb0462051c347403f832a0c4c23d403d805a30f44804005805a24040028897017600f2002c005037e04440168901006226540fd8999038a264c1258696807b00140df802d186a2402002c11100e600b44808005112e02ec03381e303ee022a002c02d120200c44ca81fb133207c4002803d007e086c2d48573010216b40ba802d1202080c4df837505e5080e19e833b138e0f044dc4175861e0c344df833b13710446018899502ea00b4480820719e225e4069811083ef00c40398033098e19ac2328666828f113404fc9b901330c346a84073805a240401889950b5a01cc02d809f0406082404c82c90941027e04f802d120201cc02c805b006226542d681f719b605e204fc07300b200c44ca814702f101ce0168901006226542d68073013e0e0c31342318462139c4cc409f813e007400d8d1705d901ce0168901006226542d6820300e607dc04e423189c600c44ca802d120207ec0c982309b730c3c1dac375076931f602c805d18fa021a6dbc7850ee30ae43b84dab83ae2f7a649c141008e324a2cfc59f01c12e0605f8daa96630c1c1cd8b8107a506860d08b3094d312945344db581fa032c09f4db381de0f242b6482b81863202414cdb310560fb44144db387d60fbc4234db181f22f326d7c3d30bd215fc0734dad822a03ac09c4dab83fa184a081c0bd020536a62d882689b4f1ff40a887569b4b017409f4da3817a32026cecd9d103d331e2558525198e2f826c5c7c51b1620926d0c29f0ec1367e0ca817896830c945a04d9d8f0a08543b04ba9832e05a22d1c1a50b4529ee26f8ba891d727a408a88aa8f9f0c8c19287ce821b0c64086461594f62a5c0e288ea88cb2dc430a84649b371de410a87569a3b34741424cdb80460bb25f1c49519b52b661db8be286d325541b48ad89b332bb4571836512bd2da626e803b006a0cac5b44d97853a363a3c6c4c70f1936560e986269b270c9c1f24cc38576330a6c8c089011e12ec0354cbf807632fa5edc32317b5191614a81a7056e13643224d098a4e2cda61dc3b71a111456205855684f709ec28a853c9683100c1f04231817e08c22ddc5bb04f519163228b410a2a30ea6c7c4a70a7934fe0cd816897df06ec144499d935a046c4a549419282046c4ce448995f617d41db83fd09122d82316c54517de13aa241c3b707fa2f6213ac4831a7e))) (q (q (ReplayFast.packedGroup 6 0x2ff24c5cb0f18f614224b9c32307d635c24b0c4cd1a720f923a6c4cd1a750a36610828d0e991f0e07b88e6876b0ed4359875f05321e9214ac29512c21d4414f87c2852b1a8434c82950d6525164d3811b128906be0d7802492d70c945ab8d4a92b324bc093898a929b12ec5aa4497892e126c2854943987a023461f806d071924e61de8af489e3020c52e435d86ba13c4250490d92d6243408d89d6926724cc4f248ff91fe047408d894c91ff26cc09088fe926725dc08e8a0c92470c7418c850c924308945be461f96a214fc31d8afb0c3d247e5cf81d283ff0efc42b41f583ea07fc250469f92861a7c4e3811b12b12416095812d12092456509891d024e25ea46bc915023625ca259c8d70966047c53144e789ce2552071c5890b1615fc2b98c9f01c50da649983691ae923ce06a8c1691cf248449141f9832607e21b7c40306dd198e254866282fb05f461648d9831628e2000c0ef0001082649c820911e6047448f469f823e048c47f469793522ae215acdb70d3e0ad43e240e181c21a5c51c46c795da2bdc54b460395f229d46c644518c061142361c8d915d2239c19d8ace8d271a4c36386cd07f61b0a57cca7503d212741c34ac78bae2bd246ccac711b20ce44704ac7867a0cfc5634af59456279c08a88a691bf1ad4467c6a907fa1a9a459c8df119e22ca575c4a509521d62538c9e5133b28ac08f8976933326744f446138182184a10dc115043523ae4758a2e86d3048c08f890486c70d8c1b48d9882bb057422f497d815a02e449f493187e210fa257c4af126124ce4c78a6b025224ca0fbc1f70559254e0c3818114e124ee49d897c910f254c443493b9276341c4cc499d92f6047c519496185260a5c3af438b933a293a163c099058e0e2a273c4e712c1254e05a8952939f131c0f549bf939e266c27389c09353139c55f439d873a26fa004c0ab0011245e4f089a9122d291e0fe8636916722cc08c8a4695bf227c4f248a99152045451648ed95be27a2471c8c911da139c4714adf942604744bd4ad586fe3652556caeb152a139c57a491392262772502c1dd19fd26264f4891d023625ea4aec8570d451cde08483330e6d24b64c481271259240e19584c306b912be257895d120500260768008913f2ab444f8a049587046444c4aad822e2b0a467c117022a233a52ecb4d16d629ca46fca5d155a044c46f4ad184fe0aba565c2150d3126560da8332930b00bc4ca495d823e2572019c033005e2612319c63312ed1bd637a82970e15227e08a889e9587044c4524aa1851e0a743e14a8581e22cd2541cb291a3a0ab2540c49717e129f624a8d328ef70c44179462f894a14843178c5c830b06143bd49cb93961d7253bc333071529d624b8d1894e70b2c0124a698a4e363a445c88b14e526560198994901329a4404880c911702d44454a73911602e405888b28dbf1b7c10a86d2947b002c3a9473780de0e32234c4690e7611b439b48af915e28f2234c46f08d129a62378c7e92e31a5c6398b329227244c08d897094c7048c477439d816a0e7251ec9db120e049c4b149bf937e0e7251dc11d023e283a4dfc0b9137d1cfe08f873e9473061c0c78a7291b700bc46d493d8072064c0314929947e24fc08d899a8ca319444a88a55023626da46dc02d11e109ae0c7826a918702cc05b88b8915f236c090811d11dd222e44580af016e230a445c8af016628ea443c887123e029c4574885911624a405980ad110924a645980a71251222e05780b70152222a49dc11b023e24f21d2c0eb074902ee01a80bb00c50e76618839d127525f648f897d025228f2443c0af0152221a4e5c2150f0126fe0558928937b0bec56f49b980760c3403149a9823625d24cac02d11f5254e05580b1110916ce0178db28b631d6410a877a895f048c08d89ca84d70c2c13543a5823612ba0c6c4b90749060e0158bc881c303840c1818d02fe2a0a0c1c0e114fa060c54240e18302063c0c58a80801f061c61185b10b6615fc2c9800f01c1236e4b789db02362442004c1f30011235e48389630252279a44bc39111ae225c56148d7867a0ce446b485790ae254c474833911b5254e19d833d15a1215e56588e3067e2baa1b1cd9906ce0d8c4a941c9830e062c53a41c38392070c42b499394ce046445c4969876e0ffc1ef43e987d21a8a322c4b10c89043601a810c85870b0c654490b8e021c341fe870280eb01bc03a820e82c70d44063831501fa32e461f8c8900c600740b18c7a919703cc5c346699216275408d89688ab3102c2ac463393ca046c48c44e591960cec5504347864218ca0e7c5fb0bfe17642d28b73068e073c2728668832b00e40ca80628d271a4c202840d0d7d22f64fc8a2109ce28d20f0c29303c11e4e266895a8eeb00ac0148027117912ce4bc811b123507860d384b303c11d2e10282ef094119be1528cca8c6b0fb4241462b831a15b22cfc0d30211160629085d10e9515ee1f58a2e8a5f0c0c16a44cf89a613343c94395835e33220e0c19d033207920c2c46f094a1484222866f0cda14bc26787850a6a1de4192861f080219346128c330c16182430d80f5089e11442748147060606140e08395178114be3c2877508de148426687790af61dcc34582cd0c5629a426a8d01017218143058afb0c6a2d8429780f5166115ee3bb8095864613345b08ce90c99) (ReplayFast.packedGroup 6 0x17d44c045438a8618e428f885a8d732fb4308c25104990f861f08611064620ba033c6b90a3e2bfc5ac86d50e5a1c4403386ec8d731b6438a873b00ce1bc214dc7350e320a6c42e803c8403137425a82010c42211465a80d914ed190e16080f7115d0a7e06c8108807f00fc2ae8bfb088100fe01f86b30d52157422083e707f20a7c28f85330c7617d457d863d0c861af214fc6b910321b4201fc03f100a00fc1f3855d08820fe43ee882506462bda01fc03f07ce157422083f91006147c299863b15f618f4403403f87ce00fc2ae851f0a6618ec57d85f508820fe431e829e8d1f25a45a083e10646209a14fc3f9053e1c64321c32307c10a7e1fc896907c20c8c418403f87ce157401f427784ee1f0201fc44107f21f6c1918b3907c2158c321803f0d1e0a7c3d1880d17d61d724f0c4050e9a18f441786490646338a4eec9dd13c20cec44c4a5f880a2d6a4b9c7150e8a25cc39348498e8e133426543938216288441c8393109123b607b88ec94a71d1438c8ba30e5523b632888ed149b034c60a49c5880a1c1a41fc83f14a1260638687fb100e36143ef491f8c6e02fc48f484f880a213a265c7330e52240c38b44618996118247ec9c51302048c08f88fc938b271452f471f8e4e2c2c38f4215842a1d524b6c9d9023e25b251dca5114c628ec526412194a60484092812d120d048609089e694a7294c4ed81231221294e0908a5297271c2c14e86e892c30ff44b041cf8526073a007c0eb001d1dc619e877081c3062c070414583aa051240ccb450c79003e08e800e8ee302cc3b845b3815a2062131c2fd0b65038613180e08deb1bd43484b3585761a42560c19b0499237627088dc869b03141a68d9094df042c6208282915b009c4564a0b97ea32d45054497892e2fd2422c37f09ba0ddc422850a89df13bc6c145ab94420c1c514418f831e06040c38a6e84d30c1c560421f8316087c2d5826894af235c52b406b89da13dc03549fb990605e236fc6df0e0d27ce59a89f2913b22744fd4b89944230dc51449a391d2268a5c3c077021105e60bc82609487006c00a801903662ffa520c63312260ce448b49e389de13ec669494192822902451cb1d1145243e4b6811b121d028e0518d5f014126f65be8a22871f14341c7850a88fb11f4286499386120c1c4de48a3978e2f3a2abc97f1326155c521410f81a6043a089c9e30226228a5b5cb6b14112df6451811513c52dee102840687eb0fd42618d1096eb09fc1554b6b93d2044c4554b3189322e4a56fc4dd17c6142a566cb1d1ac92b264b18113111d2b0e25c832f037a0d724ebc33b166122764eb81131139272e4e5881a800300bc000489f95be227c56189d8958b13142618cec87ab14ac1ea41f9959207e4573830515892b261838ac892ff03cc4bf4aa1860e2a82564c30106122b32560c2fd06062b020fcc30306162b220a4cccd03f20522550c303154d23de017802d11ed0a36610828c8e9f2a843a7428d851a1e5a00fcc6b003d2d8e0d884c514fa2a04250434d818a36ac1a641d182a212b40e84b57854e316a17ac77b05e92d566cd88008f4b240c3dd476b853e2f843ac474f8f2e0a5c3d2429b8ed60a6c14e874e88a312942284afd95fa20924b0c3b712c12d4656787fc967f2cfc5a4c40107fa1f824eac9cb09aa16c244dc9d513ea045444d4b4793fa275c08a889c967f35343f14b3593aa044c44d400b80161d8a599c3f3188d2c9e26e8c3d16f6250a583c02305e12bf614e87a685eb2ddc17a4af98a4e1e8a57bc61f07c11ece11184df1ab51d9660d8c1318161d923d6cc1317e61eb23b5c7b305321daa42ec51f0f62149c42e4931816633e2462c22b1b3a23120e7c4a9034e0d2c1f5832300f6073a3c0c32303c20a4c1f14777830a1dfa10ac2150eed06160c287809183319c475462f896e156c2a4446f88de18ba120c28f048114461db88c106950f8e28883e28a3313746c8451787da0fbc3e9448f874624c21f1c5170a32123c1f14ad387de2ff24ddcb13167e304a30fcb150c7916ee1f6861e842319242b0821084830edc1fd88c1187501ce3008523094a11bc12080728a7b0f1c1e289ba87bf0fb41ef848507c1146e25f8ad287bf14f431d85f507da0f841ef84910a3616ea576c48f07c92ba6293803c95a70b743104acf88de302255ccab1135a0f1c55b48c1846a148c247c539091d0d2e1db8d0480db023c0438353069a0d2c25c806d06b10df61be88c0951306dc6a04a7589be256e1118bdc92070fac4ad43f787ee240a4d1c8d313462ad234bc6971511298e4ed812b12c511ae404880b08d6206a4bac81d198e202a162c2c518a911d638587010e061bf468486e8849325d44f041c183820794124827088e711d42398062828b05145d44a5194a2279a18bc3170329048650781211235294651d8979149b04944b74a0b893212742844975941604744ba494f870a02fc27f8ad4925b2af408e89cc91ff253c4da811b14a523465598a4d022a23421eec3b707b91db6237876c898323fc4968a5082bb13040ae49a3822a293a2acc4cd0ab125fe077897e86a7031c1a98c3e92ff03d44bf499381e203ac4d1435397be0d4a107c4e1041d23a64c98113022e23a252ec0c7188528e602d8d5c930f0bfc569426b81ea09aa2abc0ed130d133e2678556935334f463649a78a3e)) (q (ReplayFast.packedGroup 6 0x5761f883e702d605740a286fd16a61bfa0b5c03d07ce0e9c0ae81450e0e25cc56c870082bb1f7c38687fb0406208a01ec3f10079051620280610a262dc440a406780ce1aca01ec3c10079048626f8d52822721243a040a3828a201c1ff87fa8103213c051407596e2204a01fcced007d00f601e86b3007a0f9c35a80678d621aa456c86a680c3101428f8aff18a500fe653808d011e12cc00c805701d100f601f806100ce02041f3803d05162c6c37a8d8b02d6213a01ec03f007a1054030806701020f9c485811300ea03dc4b684b3049628ec16082070d91044e6858075827601d4051c85307fe2162040c201021606c464784bb01a62ffa033c061007e00f420a83e701020754051806705161bd40f68ca7022303dc25940678226057438580670221044e0898ca7024212cc160825909be3552089c4bb022603dc26f81c6814706c4051828b050d028e68583e701460574112811183461c7c28f89bb15fe044438e40a39a16105407b84b3181e028a0eac4bb02162d2c19a8b2b19ca13b427981d50516328c53e41d582162d2c19a8b2b099207540ae84cb167a1c744dd873083ab2ef46518c73021606c464787c303d22fb4151897118ee32cc02e81b9979a0982040c03f00c212ec01e841509ba075404081b905161d3c37a80d903da329c1a68995071907b658b80f7038f0b0452841b987ce06e40ae870b08ea019e5f580668373137425d84150226329c1a68389071a167466e4113940e03dc15684b314a2092c61582c1040a07a2040c3e70362342c14482870516020415983e701ee15543248b4f0226068c38b872907ba1cca0d1c6490ac215943d64113856615543248561169e07b441f87ac8103209403ac85d0c7214fa030c03d082a018408582af052a281c14a82af021603dc4b6890a80c300fc01e841507ce01d40308201164e020414583b5022603dc143828504a22b240d1824d078e052c3e887f9045a1d52040c1450101053e39483fd0e650516485813b880a102c3f740818276214c42c83ff0e8d018601f803d082a01d40a7808105160ed424580d9050e0a141288499093e06f41268a7305e6312c03081b8810310541f38145038e19242b087650102329c046808f0032015c07484b3044b1c8426b84ca81030f9c0a281c70c9215843b28b4f082a020426b84cb0d1e20120e3c1c7011a06f414482b30aa9071e20a83e7162602020a7c03f007a105403a84e307ce0d8426e8b2701ee25e4040828b076a044c0e3848b047e03640778333050e0a141c68387181e094424c81bd05660b8404d889d1856142405289f308ce087c2c784d90fe61f5c48187fe810303dc00284e3140e0ac4125824701021dd41128825029e09a4402414f8db61cf438b807b116e22fc47288e1029e30da134c00509661b545c889ff13ce287c51289f7031630da112c0f70eca18ec57d813b0aa2155426c82b3051228ec0db86e70dc22b64371407583aa01d4100cb3f0e4504462418c530e3501d608883e701a6042403a828b14de0acc0e385550c922d3c2b0876b03db0f8440241c79b42209203ac1c7028a07b466984ff040201d439087291ae61cca03ac06f0f862fb403a86d5108e19043c842018eca18ec2fa8afb16b2080438e8b0b0e4908060378c070f862fb403a878916161e2a0f6c4c909be07b426586d50aa220dc42388550ed21e441a3864c83db2f5c3b24111896a0444276845a83ab137406981c9991e1cda0a2c825027718e43b24111991e12d43108cd3053d00f601f83e708820fe420784dd007a12ec5ce8bdd12b6141c088810b0276051437a8d8b02d61b54402416b852e1ee43dd8ad90f81051620783f907ce05140ae870b00cf019c381415d8da21d1a0a2c8450c8504ee25d8be902ba11cc0ea80d717fd044620784dd17ba08945ce84bb06c2138c0d88b2b108a340c1bd811102760a1c14481d90eea221449b8a2901ee30bc134898912fe280412d895316fe159c4e08cd112a904ee1fc8c8f170e036406a816b03da2fb43288474822312ec26e8b2b03622fa40ae81d90666034c143403d8882103c1b0803f09c600f408582af052a2dac5278ab1155e03dc653838b0275019e033851f15b22bfc1ef86f880cf1cec38a81110e4d00f6033803d076a0ac4504403d807e019c1008441007a1c2c06c829b081e0d842718145145203dc125824712fe262451085ab0eea2804422838111860e7c2f185ed05a60f4c51a8a5b09f625ec0e4802f171100f601e83f908be0f9c0a2828b0eca18ec57d85550aa22dc415984d9051206dc372445f87f20f9c0a2828b0eca23b431d82b315f6155201ec03d10490a6e653808f00ae03a44c4403d87f2208c28f83e7028a0a2c403803d0a8620ec2568766828b0a1c14282511662051412642018882103c26e84b5132e080431082b10915080625a845f04962daa033c441081e00fc1f38c8f169633b410086b9076a0ac40338aa9155e234c19d87dc80cf323c0b682b107f21af4033829a8d7b0ac41da80f701a630541c546b9807e11042078c8f1696080426e80d9182a29dc35c86bd11da1c2a36ac3e10ac6193c60387828d7b1ae4537828b07f20f9c35e86d10eca18ec2fa8b590e051b4652987348d732d2c3688c8f17521ae235ecb4b0d7a1b4665a850c8d7b323c5d486b911d9150e2a186398c76) (ReplayFast.packedGroup 6 0xa7e3cf84cd0f761c0c11a8c7884ef1e8c401849d053e09da24ec70905721f0213bcd870c9216f413b429f853e346a24cc2a70516104a245c1df16ae1ad445d870d100e1f1424587af0f521ec423685f70f55122e41187ed04821fea0efc48b03be316a209c4130d21077e1fa81df161a0a9c1af810b05820ad4271847710122842245c48b11761e62245c48b054e2cca245c48b0d460a3c3da448b8fbe13343da823518f21bf2233c9c510010ad615a8b8f0e1911965aa840888bf03ac5c280e688570c1c1858ad6882b127424c80c10c4d0eae15284650a960d7620a842b085e109c0e44015802a0d72041c015010509a600a826883ff00540ff41c9802a072201ec015007906be00a81ae83ab00540ea4333802a29da16fc01516d90b6600a84f08467005449041a1802a29ca083c0151069018e00a81a080ab005416c4053802a2ffa028c015075500ee00a8c988073005458c4037802a0cca01ac0151699009600a8024802f018c00ac65d08be119c0298051007600e400b8015006a00dc02a82df0996132420a841f0916041c45782c101ba0aa411988dd081d122e22f84c9082a132c02980171742122a265c4670aba132616f8035006e2e844c4448b8cde037222fc2df006a00dc22f4483824e25e2233c2df1742119a23ac11f1249119e2338657006a00dc32e89890966105431983ef0cea2da4207447392ce046c484446796ce1a0a22fcba10965116e1158d9d00191156565869a8883272c20443df8e9e1acc3a783df0e9e1a721aec41704d10cbe19d893081070cbc00c81af01060d7221dc803100e124c3fe44138d6a1aa458486a08823235c51b440984560032201cac702210f8e679851a87bb0fac3c0439f8646258218dc307189d0c4e1e380e6852f0c4c5838d9e80230c6c0ca400d801a03dc4cd400d801a28fc1ee839f00222a3c2098425152e2a441e3865f03a900461f18a91060e0a5c49f800d147e0e7c1ee81d500762a341e4801117150f8e00683bd07b90a5e01a800d052e0f721f0c57f171900364fc83e1152a36d45478da3127e003454583bf1522328c464833d0b66309c54643e1801a0f04545400d859a003454b8417083a0f0a006cdb5151e0f841808a4d127e25f4094836700190f8619b833b196223221eec3dd147d0dce1b98bd087bb0f741cf869087bf0a4435043dd952a04544fc8ca311910e7e07b813313f229344944393804615aa1c3c4bb14850b0e18082c285a70b4c54e434788aa2402187c63304fe251a170c7d107fe1c6216fc05300a204fa105c6b305221a720ffc1d5087907863b68b428393075421d41a388da17da0b7c4f3094100f62a38427007903a63de87c109261f1201fc1c907e600fc2a680e9054a152458e81a3118210cc0ff816e834713146b2416f83920fcc01f854d01d20a942a484c5163a2e945b383db11821074551813f00b202f451c816f17c6080436386150ec503a60e483f3007e1524262854d163a2e945b383db0216068c61f85d7140a02340478c19003228e407488bd13121c4c2bd872e8347072408583f3007e152458e8ba516ce0f6c0f088eb08661074551813f017a28e45f1820b05c2068a105c6c704160e4a0d1c82d1066068c38941e18392042c1f9803f0a9a0a2c58e8ba516ce0f3417087d30dfa0b7c0f087c885bf2c2416f42e191d610cc0ff42df8dee1f1c3e687cb080a30920f0cb09145e0fac41e41c9807e2e945b383cd0d6a237c35786b1184a1aaa01fc03f08622d9c1f983cd0d521abc35886b50d4e237c4b08c25063e0c8c3558bb90d4500fe21a841b07e60f6c1c38703073e1c341ed83d907e62d9c218841b086a0e7c1ee81c9007e130c1df8359063e2584383403f807e1bf41fe82de807f1d0c38c83eb05c2080401f8a1d077e03dc4bb83cb112e078406e802105e10786154866f0dba073c37d403f8e320fac19185d717c6153c14581e10cde00fc1f186fa83c335946b481e085c31c6416fc3eb145507261ee839f16ce0fcc1e6810b191e35a40e48ac519da2f9c170851b0dfe1c343828709061e1c1a0e4c3f30862106c21a839f07b20f6c0e4829b068d07265d08b4b021611945f3849509860b7c06981c904161b0c37e43dd8e020e7e21a841b07e60f6c1c3c29b070e175c6518110870f2bd41a3810b16962e846478bcd01b20a9401288d100de1a7c1a6c119022e22421a3cb2915e9078639586fb0de61d142888718807f0aa45f3803f12861b7437d871909920782170c3a307ee2c742eb841b036509ee1f68a5e83670fc41d1832b04f60e345f18b2d0c6233f20d7c1b3035d0b4e1e483c7153d0a7e201840510950a6e051890a852f0ef40ea42698822075212cc4dd071908b655e8a55023e26da112c1130811082e5a48722840b29d4101cce505de2cba0f6c2bb0ee50476450811d111d07561f9803c838f301c0d2861883470ffc5194113881610343f04067963e082c3a5403d807a019c381403d807a104c215811301ee29341b4416b8c260da20aec0c11769044e07b899880cf044c1f380670d69044e1f8815d0226042c01e841308560f9c412816b108628ca0b5c1a31049044e0b5815d007a0f9c0e38113076607543948d730e41075642186d5036e303c15f8b4b176a0cd46318b78838f05ac0ae803d07ce068e1d381138226278440e416b904a)))) (q (q (q (ReplayFast.packedGroup 6 0x7c5044043956a234c4d18578808303dc4d68a4f156e047c02089a30d21010600e843f018e022424782f4807307fc1de843f077e2aa45278023156e03dc4d68aab079628240698c6700722974196801e80732ad407b89ad149e047c07588d313461cfc19f80e2803f10fc03480c719ea297401284c7035e351c00f81490369008e057802311a500ae07c835a804702dc05a80a9155e2a1c4a58ca7187a131c1a481d706e2074c601401188ae34fa000c01110e20efc43b80390046004443880d110c60f0443c804110be0004433802b015e045422f4001802221c4020885f10ca00e401183150096112c2238445019603f46b38017047e05ec000886902ae16442cb85990be60f4c185887d062e05f4435400182f600e400080d110c600bc025819b0332065c43e886f10da02c41ea4041802221c4011835114ba219201cc023002221c4068803910c50006011801110e203444318029004e010c022804110d2217c0b1886700560efc43b800100730f1c1e4887b06e621ca011c02310ee00441df8870804721d401c8867008e00444388023078221e2011c3cd0092219407e83070096359c11f802307a5012600888710052009c434885f0782030c4328d6701a632c4034805502b20b7a011c307002221c40688863005e012c2f485eb0bde174c2b985d5004621cc1868049007626e442f80a5019202f419e8b6510da21841d082171a5101262f885950be60344431802f0096112c222817b009e055c05c8869032e21b2023c03910ce034443183c708d100e606888630072046c4328a4d10c100e643a8133079a072405b8307002221c40688863078221e401c83c910e630a45e8886106c201242be85e707360cf40234049995a011e4328ca310bd00e60688863009636ba011c449088e0f2417540118892111401180110a5e21da015c0d1008e218a008c02308921114008887d060a0b52008c0230892111416a831d0202112c222804d00920c0417c887510e600e4436802b10ce0044065859b002e32842c9886902ae055411f81bf038a31f442f402b81a2218c01580478236047c432886119be21ea015c31d009600ac43080c1020a16645c6402b820200e4436831d01a2218c0158063032a21bc004886a80571dec1d4834e8047034443185cf0b9216842bb817310ce00ac17b804d06060c0418282f910ee21d443e8873008e21b408280c1018e218442f811b0d1232b40f881f306c221ac64d80231b3d041622584470202065422a404780560c1443e830110ea0c0c43b8101007100ae0b988670b9e165401580a5008e2192015c02b0b8a0344431802f0096013c082886d031605fc437825510d504160688863005e012c2e2802b009e05ec12b8877020217242e98449088e041c43a810510c202fc65f887305d20d845da8864820b095c43b810102e6219c2e385750b92174c01581db10e60414062885f00ca32bc1de811510f1076e224844706ca0ba2023c44b088a011c05a80af10da217c60081db037e0554434425782e60f3412b81d510f1095e1e682cd07ce0f0a0b9c5cf0b4200440b941058b8a173c0688863005e012c2238311197e05ec02780b910da24f40cb886b192621a2008c44706060c0418282f910ee21d443e8873020a032c0088ca110d605f4434417384ae05cc43b425784ae11a643d842310fd095e2e585eb01a2218c02583c707a505ce21a887e81a3034412b886f030211a2068cc710896111c068859902e611a612f886a81a3095c11f886f1b52012e025886701e203ac437825710c5012e025844b088e034443180ed10de121c43581730b36164c432844b088a359c3038468890f034443180ed04aa21ba234c23f02ae21a222ac17310d503460688c60885b07ec66a4425941e0e0e488812912dd0d6622a86ae85cf10940b841cd83aa110a0b8c42d03a9051e0b885a10705021e665800b96ce35a4607808700161b7c115890b0399002e0438c0f16ce35a41738b55181e35a46ce8405026619bc0a387f50d5e1dfc3d0875b0576121c6038cc307d6193400587e6842b0b345804147981e35a46ce8455042a051c58e8ba5147a16c404a89ca828f13342a28437120612244b08a3d0c0a0c7c1ac8bb9028d0b9e0438b671ad2303c11580a3039b003421189f6810f2d9c6b48c0f045619bc04382e708d21a6c14586af0d321a7435386b5099a0aec0d284a90a2a19342d28609174e0734355814b0c5a2f1a234c89b18e230f433442e7981e19bc6b48b551b3a101417387f50d5e1dfc3d0875b08060aec6038487081e19341f5800b8c16002c3458b5d059a13e2173cc0f1ad22d546ce8405099a115410a8403081e240c2448605147a1a2c5ae8147859a2752043cc0f16ce35a436f866f1ad22d9c607822b0d22226c61e808705660b9c01f870d0366051c16e83c2828f051c22ec2cd078506ce1fc81b30401051e267864d0c16182422e8aeb08d2051a22ec6ef0dae2c0439c40878d222d9c6b48c0f045619bc5f78289037a31c436f889b010e31f44fd42e78d222d9c6b48c0f045619bc36f8d6511350a9e5228aa28373303c15f8c8f08ba01742fe82e703710a7e1958be484ef0fb44b44241894a1aaa0efcc5b054e22ec24c828b066e122c0ef8277053e0a2c24e82410f6e0c944b087b884832c2437f82410e0112763cb8b090dd1) (ReplayFast.packedGroup 6 0x62c11f8273037e02d407880e3103a19ec3ec880b0cfa18fc11082d10b5225d42e083ef0541038e078823f03620a0c15980e31686208c3428687102211bc64a83cf0ff5038e324856101c6203c3ea880d0a3e11ec35540e38c9a182c11f876d0d02208433f8a8508e233aa068c70d0e0a1c1c0f08708809b01340d88d2d16c6317c2ae847708d62a9205cc0b905c220e2067c1b11a5a2d8c2ae82871ace319c0ff40c988d61fd43f38707100217dc40940c78d3e0d3447340818102053c3a340bf9392108c14d89c681731f4420583fd0e2102c65308a5904c62632057c3e90d65015616b805501b206ba02ac4c703ce07ac0b0808500a9025604a84c50a91027604b8315078502562a484b70a9a02745e387090e1a1c0c3808705012a1c1a04ec08f159a027409980af007e110a057c28b013a04dc09a808f178e0e4459d84a3015e0fac08a87570cf21ff43cf867702a214a4058860d0c1e176c2d385af03a2072c0a68243048a12440d4818b04720b3c1a240b196ce20043cf8acf100502be047809d026600fc21e8b3b09460fe41c88c71015e01ec3ab832317b617ec2ec845d068502be44a811b111a337c45240a98266086c319409d813a01ec054808f159a22e2054c08f0143359c050409d813a0fac3ab409d813a0286047854d010e07da04eca67011e359a04bc08f01ba0084451408f811e025c2a484b70a9a0a945db82a90fb220043df875b07ba207c2698812811f2edc2a682a50516023c37e87b50fa61f7c04dc4cd0b7d023e04b854d054a026c5db803f02160aa42a48495011e01ec452809d07d61eea04ec0970a9a0a9404d810b0af61c0c3f78559100d023e1a9808f0186110a04dc0970a9a0a2c1528bb705521d4c3a887570da61d541a585ff16e609e43b040978a9a0a2c152841281132c2435a407f84560d64006407d88ee29b2039c4ff03e901b605084dd0c4d01a606f82d280cb13fc4d4404b870a012a030c3ed00c1017e17e842a80af127c50540518ba201ca026c0ff0381012e05f8ad480872f7c036401f95322aec2958abe8033235444481291125003e1f882dd177212fc63480508007175c6d180f712ee22944f2889f003208fc125824713d627f402180030096226c0e2800f141a081c58f801f1439012e0fd86368007010c44f8019048e27f412589eb047e279407b8977114a000c50e801f13ea02fc0c981fb0b99007e0c380af01d600bc01381c5192a003c17d8309141a285c5168207052d000e021889f0032091c4fe824b13d6061c07b897706ee28ac1ba8a17079603041b088a513ca02bc075801f0006288c17f8101008228b2021c89f0032091c4fe824b13d608fc45289e501ee25dc075802f13da012c511804306c2015c50e837706ea28ac5388a1707960134073405780ae0c041df8a1480af061c0578027009e15a42f3807b0735010e0a08977030e279405780eb005e015c50e804305f60c0450b8bd11429015e2188a2e809725dc4f68187114a279405780eb005e009c00f804b143a030404e801d00c9012e0a08187060e010e0a3866703e218dc4fa401f914a2794057897701d600bc013836101ca285c1ba8381143a28ac53880430625006645289e5015e227c07b8977004e007c00e8019164603744fe805f0202288c02b804b01ee25dc13182ed142d01961318cbb142d012e1b0804b01ca28741ba8a1680af06040c3818b13da27ac2d689f4803f22944f280af01ee25dc013801f164603744fe80570202027404d8a2300ca06040c589ed03f627d2032c04b143a07bc1318a16809703ac017830704c615b450b83c7070228aa00fc065196e28744f2804b14460c1c06788a5015e03dc4bb802700d20e0450b83c904c605ec5c5893304a2007c4fe818b113501a603289e50096288c01088a5015e03dc4bb8027013a01a402d8263191a285a034cb6f013a226c641818b13f9012e0258065819e22944f280af01ee28ac5388065145e0efc07b897713ca03ac0178069142a22940138431143a0d5c180833b065e1c441fd870e80d30efc50a8101114a05ec0868a1d06ae0cec38a86eb07b2099400b8c83168d01965388a2b12ee27940758a23078e0f84164404d8b721612025c41b11d501261bc874b082a0dc2023c31d03362c82021c3070b0615fc5b2831b016e22d2020c31d032900e602c8da48047091c532401f8266267405f8933148e32440fe8c1f19160e0432d894c8003008c000801f155e108407b843302e21a5455c8ab50d221ca41f687248047000400f8aaf1412108407b8a4d1a4d007e504801f1902000200fc0010046007c55a805b017a030c4a588d3067a107407b89ad156216cc5558b7705e1008e00f83910872328c4698ab7003e2ad407b89ad077e2aa41808771149a252a00fc0f7135a00041de8ab101de0f045548417149a0fc455b8ab9129632c446980a706ce275a000c01f01ee26b452780eb004609a455a803911a6268c00083bf08322aa455783010bc204f2000cab5149e008c1fc8ab108860e440008cdf1411000607b89ad149e03ac440800112960e2c1d28065027216242c585770ae6025c03f807d0642136c1a081a50ae2177c1b582fd0792232a01ccca31411007e00f80d31411007e55b81ff149e00e41de843f077e2aa408080f7135a047c06e8041197632ac4a583610086)) (q (ReplayFast.packedGroup 6 0x333c62d87d4813f14d41db8075099a2d84325852306ba026c0438961091a147411c823700a20ca4242839f0c02193430486171ad201e413f809f0176032665183f4817719cc33880c90fad027e19287cf07c61f9204dc09b013e02ec3da40c98a4611b4230846306aa3454274852d05c605fc1338ce0817701d43e284cd0f761a8448187b8813f026c03c807506ba02ec04f88230f4e1f7c40382350a460c8c04b87fb076e0ffc576409f899a027c3cf823518f2025a05dc28b188e0a3204fcb09012d026e03c807506ba130c0ef82ab0a9d01e645d80750ab6026c4118761095201e415283ab0a1e355c40881850cc6160431240798136201c04d88230ff61f1445d87610d0e1a1404b823f00ea156c1ae83ff007e1ad408581cf05261f7c62d86231aae204406483cf07a201e420180bb146101e629081a700ea12a420f840f07ee1a2c03c82cd09aa03ac30785a7013e33ba064c55b08ee289a04dc097117601d404d80c901ce19242de87b90eaa2c4435340e7968618f415c84050f75032603a835d054a31bc5f383ab0566128c3fb8b430eda1fc204dc075099a025c45d855b06ba102c2a8864d0c12026c1528be70756143c62d84a3030a03243b6875908d6198a064c7db073e200a04dc0c900ea133404b840b0aa219242de88bb01ce026c588875318b60a2c5848756813701d435186a918b60a2c04d40e781921ed462d8097081601d431187bb01d2258416683250d161eda064c075099a03243d286a0819301d404b88bb01920e7c35440c9899a102c2a886490b7a2c44481875680eb156c357855b00ea1efc40f809701ce1e8414780c881cf025c2ad80750f7e207c45d875b05260326584880080eb0d7408d811f0ab601d43ec86af020e1e8408d8ce70eb60a640738097103e206c33e8801191e032469a82bb034a1934324860b0b4a2d3c1dc803f0a361fd4405816d02a212b45d38b011812362453c8213060a0f440c140c98ab601d43ec84c30236339c083877f053e06e406440758ab61abc073881f10022f6c2b1864f00e9047e00582848237156c35780e7103e0acc2aa8649169e046c3ec8bdb1001046e1ae811b0016316a08dc55b01ce207c15985550c9a169415f877f020e1e841ae827f0236316c3ec411b999e202c35781e31ad21d6a083c55b103e14d41ae88bb054a2f9c1d5850f18b61d6c251880b0eee1f6404b80e7088a13640e383231001040667b803908fd031614a8106818303044968a6a818304ac092898e817728e4689813e816b1094241891a80d301a454e89a5078a2682055c03f07e610e421e80fd0139018e30f8bda806f047c44740258f0a154c3be401b89da13dc250401780da0734036801b0a1a248c080801700b20efc1de8025017600da012c06d00360ef421f806d166200941434017802e018c56040258a1a103c5a58c87092d006e05583bd016a02ac0808135077e030414180250036278c69883d9018a005a012c0ab00da10fc05a802501820a0c128824d02b60efc636803793460d5c4ae402581a6009408d8037081d046e09a80c105060efc08084ef1a62031465f82ca818b04d411381690c2103060698c40816b04d41428d0b050e307c54480c5113e03dc4c4869081570734036c13700da36d409e81fe80db107c21b84fd0a06141409b823f023603dc036809711ea23f4257893b0a56208c340867f0fee09ac20580b5015501b617780c116be01b208dc3b30762046a055c0ab125d04f61d3840e8273014c0de8024826f04dc24f81bd037604e406c83bf034104e618c83a705e504de58182870c2603ec219841908620da404b4135833a064208dc26d04de005a086c5d71311023e1f9808e820f0abc00040eb98ae2f12068c0fd1545025e38680970e0e2d9c38587090a3e1c04068870281bb08cc5ee40978e06025c38587010e1a13345b08649169e037437f86470d21037638680970e161c0c14d88190dfa1c045ae87050a4a034631a8690812f1c0c384809701a21bf462d870d03be0aac311870105361c144b08493064a0b3434586fe81a31a4438183eb0e061c343a68700812f025c1f98086812f1c3465186910e021334381890312c21bf419283f50dfd00ee1c98c5480431e54049884c801303ac09f80bd19ee03445518d67012e00845c98001001a2a0c638897b14022474004825b13e1008667b80eb01ba00846388d67027e032c05e80a5007200ec0688aa3126e0034510897b1402247445580ed031604a40138a33002a10745178a29067a0c1c1318cf9197a286a04bc03f012d04161c1812b025a23ba075c13f0196108c05e8435085e03ac100838901e3309c1e140eb81e2108c21a813f019602f40528cf7007200ec0688aa31ace31c406e8a1f123627fc01080eb118e062c08240eb93ee062c0754105914e03ae0028027067a28944bc85b301ea0c1c07540f1884610bc14d8d67145503ae67c8cbd1431038e48c812912ed025e1f9809681a300e413840cf83620a1c651804c80fb062c0c08a7e809b06c414180cf009a0acc0f584a303ca052c69689cf16c62a0453e8c5f0aba0034071807d190236d405e8a39071a034440d881d0fb2202c40f80e70d5e148456940d18aba0804363407d81a2157453580e701d6208c6ab807c81d729ac5a1840510061db43fe40e788ce207a071c55d0002) (ReplayFast.packedGroup 6 0x6e00d8034827304e401a4017802e00d206ec0dd006901ce0398034844735dc01a407f89c601fa110cd2f0069086e271845a803b007401a4205840a00d210bc2590069080e1018034842b29d401a4213870e00d2035c06b0069015e02b803484230e3c01a420d95be00d2105cd2d0069082656180348087010c01a4207929e00d2032c065006907f65bc803483f7253401a41f7931600d20fac233006906360c6803483df138c6bd419f833e00d20f5cd810069079e271834e83cb29ec01a41e3962e00d20efcd630069076e335803480a7014c01a41d98cc200d20ebcd250069074e672803483a32e0c01a41cf99ba00d20e5c3d70069071e2718c44838b2e5401a41c1965e00d20dec4e308fd06ee27e8034837313dc01a41b589be00d20d7c4dd006906ae25d8034835312e401a41a7896a00d20d2c4e308f106861118034833b138c240419b89c611da0b9c3a70069057e2868034828f147c57c40258292084401240e9880225aa00ec4c7003900f6217803c81b704ac0b940838cb2051a00ec01d010500d640f880101d2025c35780611035003e586815f01b2036c01a800e83332514524418398ce034c0e6850109ea1992042cb81009900c6018825f000900c601889ef010a0012025c04b123d05f60c1817c8313139454d4127957a257c09389cc82eb222c66f88868187030c28c4171854e005a0aac4e302a9054e0ec8b1a829b11cc4e940e3921e2762060c0c104590216037822e80ab05343a9875716721d62008c50d0022142a009c0130d4d011e01488ac8083038c51540138d4204f435a80410d36004c32286988027237c35480410d361a8409e86b5056e19242de81750d3a15845a7864d0c16192c0df84d90356194c32a8539076e2c1435187490d561114255852517c2186c367851d07ce0ca419386a5047a08ec009878d0b220b3422784530312054a020c6b5027a1a8435488df00821abc69b84a710321924351856115ca1a7402387490d562e64145876d0d61011e02086a90d6a1abc69b86490ac216f409e86a104521a62020c6a90d6a1a8402080c5008d010635486b50d420104023cb090d21010609e86b50d52088c0d684bb09be0edc46f86a1051605c458b8c5103ce1aac2928b3717b21a8c1f383ad0f6601540428d6308360f6c02380411909065e1d38a74832b1ac40c9c097023e208c13d8802819b138c0c9405f9326033402f8ae6818f12cc13f80c682d705ac4cc419382aa1102038c071177a0a220c8c06302d20002051c3f11755000e00180a2830b06144e1853d138d06160c28aef07962b6a0c2c53d15c1032e21a8c810186032c1df83bd06ae025c42b87db0d46052c3ef80610fa5060e19e833f154d05f619c88cc82f725ec094891c82af055c2044173825211d2038c1b700e1020607b88fe8017002c04040af801602ba010c00b004105c6005820a82df002c1ef416d80162bf20b4c00b0769058e0058ad082c3002c441415b801608c20acc00b1051055e0058bae82ab002c2ae41518016203a0a7c00b055d0536005875e8297002c3ee414980161e0a0a3c00b0d19051600586ca8283002c362413d80161aca09bc00b0d8104d600586ba823f002c410411b8016205a083c00b0fd503fe00587f881d7002c42040e98016207201bc899006e229a073c00b05590336184830b130d032616084df035a093c10640c580160a5200cc96f018a359c0698a4d14de3274125899f1b6a264400c89ae818b26d451d89830246293447c4019830e00a447c80ad136a0d9c2128123130600b44db843506ba26c44d980f5060e33e419b833d19620062034c0690fa102ee519835d145502ae18784c08123024446b89de814703dc31940a18016209204fc4f309fe334a04ec3ed100d026e0018632812b2934328408f80162012043cca311d101ee1f6814480f3002c062406792560f2449340498092019a03ac16f03d5018e00582b0807f3174296878f0d55007e1d38507189a2e5a005c00b00f2021a005c03f00160b9c2a484c50a9a18bc58e807900ea02ac04e842100ba356407f8d13019a0ddc63884c500f6025c0478bed00c631d400f877705763672047c989012d021e00583f3007e110c00583f3014101ee35880950fb501e6005808e80eb002c5d2406398e22dd459480d3021211e4037820880a32c545ed400b80f201d42ad835d013635a40318823100e1d8404387df0646014440884bd199e1ad41f5807b001606e467688c480a31fec40383b70a6e1e9c02885f905360f92043cd690ec21fec3d384c318b60a2c0058c8f0a36355c40885a3159e1e14302829f0bca0b943f6406381360d746b4807900ea021c04f879d0fee1d5403187d1053618f43268c8f0c16146c56787f080c71fbc14d80630d4d027e03a84cd0136156c1ae8d6904e601e404f879f100619e433b87570a4602ec3e980c91afa1ff46d38acf08de187422886050ba20f441e78265072e2bec312856f168618f433185c301460af2064c7570f3e12f414d86a90c7a19340dc85a51a861de205dc09b06ba35a43ab880300f21e7c0438075053618f43268c8f0c16146c5a8409f86ba026c0438075099a35a403c8b610c9a182c1cf8961064a02ec04f87db0eba1fa45ae868b042a203205dc79b01921e6204fc075073e14d41db84cd16c2192c028809f06ba))) (q (q (ReplayFast.packedGroup 6 0x25c6388368803b006400482bf004a09fc2078bbd02aa0d7401f801d03562d2c04b81b1066a01d44798cb10d3d00761ae8155003a009201fc35d02aa0064026800905660afc012803f005100be0268009057e0064012827f177a0acc0148021081e025c4a4800102aa0d74559802f007f056400ec01d0b3d00be04981490b761de2010c16d0002201c207809706ba0804559894907da0082014c0970d361a4c35a869d0d62301c32586010c9a177401486a5180e193c2c38093026200bc01f4045864a03a45e983d30776303201fccc301e6301c3248b4f0c9a17743548653064a02dc5e985b48053148c29886a50d52194c32a826704ca02da012c0250032103c1008a32804b0064100804d00120afc00c81b1050e0acc012840f06ba025c1168402804b1a6c35a8693180a19242b0864b0c021a7414586a50d6204f429189bb173202bc05186aa803f31c4063401980120afc02681b1003e0fe400a801902aa009426383a30f1a101c0148045007e2ab2022c1c7161a066a01fc097045603dc2754029898e0e8c687802903261e341668b5d08760fb4050849302a100a61d18155012e1a7434d86b5180e192c30086b100520f3441581cc8053148c01f4025856600940578037099a00a201bc80707da0fac07540298a2e00da012c09700520144022802480a3201c3fd882301422e8c3ef404589a2301c3248561006e051c299403781fe023c481814a80531a7434d86b5180e19242b08219028205143c981348033007c0d78173003233dc21180fd01b900660d58173003207140de81cc803306c40fd8331003e0dec0d5840702e607440d78213002a0d8400480970836006401b815b0b3e0a1c014804503ee2c3c12d815303ba2214028825112190146057818f16fa14ac0584045922e290448987d10732178c2e382c30122235c03388fa8053007c00a81ab042606c420d840703f600642cf837b0012025c1e18251121a155c0b98917130a06bc0d58361057e06c40df82db04b605341ca818100a6035c0fa81cb073a19a422c8051005201144b28411030603940f9893480a326145bf8629060e295a01bc0970b3e18ca00fc07102e602040d781b103a2002400f825d006d00ee05780970806002c1f780b8806f07241ae81ab0012025c02681b1010a175c0288c2b14e200dc11081cb007602bc49c811513ba02e2042c009012e12cc13f81bd010d020600482bf00e206c40e8801f06ba05cc0d781ab1a46030c21a838901a208840e782c50785007e0d781ab038a30ac00f407182aa002415f809700e236d407b816a80e3055400482bf00e208ac0678bed020222f2038c15503fe0ef421f405184fe175c0424009801201440d88289191e006401e81550356034c029403d812a025a00cc04d18e1002601e81f1003201345328039001203e4045405183620a240268d67007a07c4038809700a2089415d840f0101022e679817880a30284028809d0031014602681b1012e1fb40a38283051614fc31d85f51682201a01ec0d5007a052406a803d0032025c03d8778807b00640d882830516025c0268051028e01ec01e8119011610343f1403d812e0144026814703620a0c145803d0276022a01ec1b10512323c1af809f012e0064028807b05060134102820303f6070409081a1007a0df42eb813b0c0615ac36187d2813f0144026814703620a0c14583f90116027c0e040518032025c083835f011e101408d814b00a22dc2083c08f012e0464083811b023e068c07f40d581aa028208cc1b10512323c14181ab040a07040da81d319a600f408c810881ab006440381b105060a2c04b804d028e0fb429f863b0bea09dc3fd401983620a246478b4b003203540aa81ab081e034c09c40d582ca06c4144804d1ace025c6388650813f06c41448c15002a323c0d5809f080e046200cc1b1051201346b381b10512323c026869d05060a2c04b81650a82055401e86b50356070434d8b350c82006406a88f30212014c10486930d7e04dc57486b6803323fc06d801882cb06c452682888233126c0d585d7009a06c45d6891f044607a42b581de813f06c40fd81d300e1021e0d882870362328c105404d810e0a8c02681550362082c6518d0a810f01340aa8d0b013e167c685404d809a034415181b10506013401c8cf70566059406780150842089c000803919ee06740ca8aad03c2046441588e2809b021c10e80150099087604382a30362342c1418b81012e03dc00a8368809b0a8c0268b030b6e025c07b8368810f0a8c00b800103620a0c15981651a16065404381e184821ad40f086aa837b0f641ed81f4816f0db4661836f016e0bec2c641838cda087202cc059037905be2268958824b28ec04b408982160222073c0db024a04b4478408981ce022208ec115023900ce18389630066011c1318cf9067a22c2058c8a9008e02c2044c183045e05bc044809718e2038c1ae85d7113d08be044822d81fa00220c1c16f0001022604b86a10d3a08d409e8527052202240c186cc8113025c350869d027a0a440444183857209d206cc0d905b100d60c1803482e305c401a40c3818600d2008c0110069065e0cb803482af138c0ab40c9819200d204fc09f00690486090803480eb01d401a422b89c63042114c4e308c904062718100803f007c01a422788fa00d2036c06d0069) (ReplayFast.packedGroup 6 0x122002c001012e008400a80f70136000c002800902aa106c20f8065122e0e74207816106c206bc1cc80430bc6016c0058d61011a347c6b2824b048e01ac0d380190aae2364163891303f2001a005c1d9184e0632004c001009d001600080970042005407b8003113e02a4031824b048e011c4b189d1003203b40c389e90002025c0108015013602a44838899014e236c0aa841b083e2df448b840f060e35aa000c09702160004005835d000a034c65180f7021201bc063801c800b293401c8009191e042c06980f701fa2a8c0f2800502f2008c5374005801610d421b80090002034c620810900ee006c67b8b4b042e0bb402f810b06ba03dc10080fd154607940018cc1041232040528133012e0acc13f800502b200dc6bc8957068e330c324816101de1e1c5a78044800b10d421b805f000a04cc52580bf15de2a4c5798185010603bc315400b801200045a5810b0006002c13f82bf001a0b9c0088cf7198210a463282a7041a004c07b8c81078209441f880a5049a0bb41008143007e01f45788363139a0394571401380060642008c00b0012000c017400d8216002c15f827f001200040018097001a10fc00b8cf50c26007a006c0011b6a004a005c0090002025c005800d0022004c0b98cc50061004e0658438802333dc01c885101f610e2006c097087e05cc0ae80f70039002e000800b03fe03ec000801300170b9c0048001012e00e467b8db1006201bc69581031afe1384130842d04210026000810b0006025c0aa8027057e002c01c81ef0202002400682e70d8e1a5c095812d137e00ac273400b812e07fc07d80c0801336d40008155020200e400181ef0d8e002c0204001821600940048027057e042c0128009004e06dc20780110001009e0018097019a055c10d80610451004601c800303de368c10740018002073407d803c8013103c0008025001203dc0d7803d007233dc06882108013000c0858001002a103c00481af004a067c64783f904fe0afc01a8171038a00440d381c300a900962078c8f002a00040aa841b035e034c60a80f1066500265a58c3d19da335c02b81d0800701340018b1b0006002415a82c11406002416082b50042284c1ae8423141a045c4ed4009801205540138021012e005401281330059009e20780208013008420781b5034206b400481fd04b63522004c00303c6303c044817700420e0406c8ca6800703dc026802100520554001840f034207c420d8423083e06ac0048089047e025c013803b073a19a40648557043e243201dcb7b0041009e0268021005205540018027081d000e0148155009a008400a841b0846107c0d580090112025c160824701ee22bc2eb804b0006103a014c009021600a40048021009e03dc21082150075013e04b8021002a009201dc0970582368c48a4029809a002401480150112025c012810117f200ea026c009021500ce45e815e80070d840858089012e222c4de8b471136000c07a824b01ee062c08e804d115e0e04019404d82160922024c00f0bae368c04d811d13b5004e0608096801f04f400980090d6a233c009800f009a01243248b4f0d522d1435386a3076e07ac18f83e4809b1a6c35a80970576136434c84b1119e004c0078c070abe193434e860b0d62147c56e89a70d521a9c14583e7015e0edc036804d01d21a92026c00f035206bc5ae8d110656067c355806503b5003e09e86b50d4e025c205863d0c92158402680af001e004c14581551606002403f400f94d22e64007869c809b102c5ad86a880932dc4356400f801e1aaa020caad02bd00060248bed083e108400a800111d2010452e4049812e107c66f842101ee1942020c015075e107c4d1810f0012300201ac089081e00d40048168806b359c044828103a205cc01a800919da06bc1b0801504fe2d2c6478097116605d46388b2501a6319c5948557182a04e419981cd00ba23dc4a080ab033206e40d3809902ce03840be8aa10eea33e201ac08904fe03440048cd7002a010406981a5148a2e1c039803480832ca444f402f805e01e40b18016807f06240344031824e24144a88129136d00be0178088805b065c004810b13d233dc21080fd027e2a8c02c88bc8053042c010402783a60dfc0e0402581ee0434475401d804a0072010c029007e008451284351465008601f8029008200840188a1f015a02cc48d85d7114d00860248029007e009c01680fd105636d401088a7143e013c2f38a3302aa26ac05d4021807e00a404b8aa3027e27dc05e818b02fe27fc4f7824f04a60082024c03f01de03dc4bc4041807e00a41838a1f006310dc5194027804e20ac453402d805a00c448d403f81ee00a404b803f085e01040bd403f807e01066d180288017025c005813b013900fe46f8097008204ec0d980368077202451a4029812e00a4088402f80120642014c09701ee00a42eb83bf133210c42138357007629c2014c09701ee07240ea843d024a01240dd81551331009607380db11f2048c4c14021820a02d200ec16f11fd006604b890d0bae2d1a004c01900120afc1598097009a009413f8bbd00520084089802f009a002415f8019004a09fc5de82b3005200842078097003a14ec3278587007e024c098812f12be037c099811706ba1a7a01fc149053a01ec3b7401d809a002415f8019004a2ef4207801d1ace)) (q (ReplayFast.packedGroup 2 0x108407e8aa319ee00e420781af0421000e0008021002a000c04b80f7000a053c062889f187a038a002c001004200540018005187a23ac0008021002a03dc0018005187a227c03182470032092c6078ca5012e026c0aa841b16fa103c0eb820707020dfc01b815b1136222c295818b02c202c40f6801b04fa) (ReplayFast.packedGroup 0 0x780010042000c211842101fa04fc551803303ce000401080030846)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17093 : (runProg 6 (evenMask 217) (s17093,get4 s17093 0) p17093).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h32 h64 h74 h78 h79 h91 h96 h106 h109 h112 h123
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s17093 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1165,(R (R Z7352 u13 13) u64 64),Z1165,Z1165⟩,Z2415,Z3756⟩,⟨⟨Z251,(R Z6567 u64 64),Z251,Z251⟩,⟨Z1487,Z7576,Z1487,Z1487⟩,(R Z2718 u124 124),(R (R (R Z4459 u32 32) u96 96) u124 124)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),Z6914,(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,(R u4 Z1831 4),Z2901,(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107)⟩,⟨⟨(R u4 Z978 4),Z7192,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2021,Z3425,(R (R (R Z5244 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1208 u32 32),(R (R Z7387 u13 13) u64 64),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R u112 Z2489 112),Z3823⟩,⟨⟨(R Z332 u79 79),(R Z6770 u13 13),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1521 u32 32),Z7720,(R Z1521 u32 32),(R Z1521 u32 32)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z4813 u32 32) u78 78) u96 96)⟩,⟨⟨Z713,Z6935,Z713,Z713⟩,(R u53 Z1874 53),(R u57 Z2948 57),(R Z5010 u79 79)⟩,⟨⟨(R u68 Z1016 68),Z7241,(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2056 u48 48),Z3505,(R (R Z5348 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z5707 u127 127),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1290,Z7434,Z1290,Z1290⟩,(R u112 Z2505 112),Z3877⟩,⟨⟨(R u68 Z367 68),(R Z6805 u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),Z7797,(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,(R u117 Z2786 117),(R Z4857 u78 78)⟩,⟨⟨(R u1 Z814 1),Z6982,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1944,(R Z3182 u64 64),(R Z5052 u79 79)⟩,⟨⟨Z1077,(R Z7282 u64 64),Z1077,Z1077⟩,(R u106 (R u74 Z2180 74) 106),Z3599,(R (R (R Z5518 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6061,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 (R Z1388 u89 89) 91),Z7481,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,(R Z2634 u59 59),Z4143⟩,⟨⟨(R Z514 u27 27),Z6871,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1765,Z7827,Z1765,Z1765⟩,(R u117 Z2848 117),(R (R Z4928 u79 79) u107 107)⟩,⟨⟨Z901,(R Z7036 u64 64),Z901,Z901⟩,Z1977,Z3331,(R (R (R Z5126 u32 32) u96 96) u127 127)⟩,⟨⟨Z1121,(R Z7301 u13 13),Z1121,Z1121⟩,(R Z2319 u13 13),Z3689,(R (R (R Z5599 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5638 u32 32) u96 96) u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1174,(R (R Z7361 u13 13) u64 64),Z1174,Z1174⟩,Z2419,Z3778⟩,⟨⟨(R (R Z276 u66 66) u78 78),Z6722,(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z7659 u64 64),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,(R u53 Z2728 53),Z4491⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z6919 u13 13),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,(R u4 Z1837 4),Z2908,(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124)⟩,⟨⟨(R u4 Z986 4),Z7198,(R u4 Z986 4),(R u4 Z986 4)⟩,Z2025,Z3469,(R Z5260 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5655 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1229 u96 96),(R (R Z7391 u13 13) u64 64),(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u112 Z2493 112),Z3830⟩,⟨⟨(R u4 Z339 4),(R Z6777 u13 13),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1544,(R Z7747 u64 64),Z1544,Z1544⟩,(R u53 Z2757 53),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109)⟩,⟨⟨Z723,Z6940,Z723,Z723⟩,(R u53 Z1891 53),(R u57 Z2955 57),(R (R Z5027 u79 79) u107 107)⟩,⟨⟨(R u53 Z1033 53),Z7253,(R u53 Z1033 53),(R u53 Z1033 53)⟩,Z2066,Z3546,(R Z5372 u127 127)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z5731 u109 109) u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u74 Z1328 74),Z7448,(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R u57 (R u53 Z2524 53) 57),Z3882⟩,⟨⟨(R u68 Z377 68),(R Z6828 u64 64),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u65 Z1698 65),Z7806,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2806,(R (R (R Z4880 u78 78) u109 109) u124 124)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6998,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1954,(R (R Z3205 u122 122) u125 125),(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z1093,(R Z7289 u64 64),Z1093,Z1093⟩,Z2198,Z3632,Z5528⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6361,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z7486,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,Z2667,Z4175⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z6880 u64 64),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨Z1788,Z7837,Z1788,Z1788⟩,(R Z2880 u64 64),(R (R (R Z4939 u32 32) u79 79) u96 96)⟩,⟨⟨(R Z913 u66 66),(R Z7176 u13 13),(R Z913 u66 66),(R Z913 u66 66)⟩,Z1995,Z3352,(R Z5170 u109 109)⟩,⟨⟨Z1125,(R (R Z7306 u13 13) u64 64),Z1125,Z1125⟩,Z2356,Z3725,(R (R (R Z5605 u32 32) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1182,(R Z7368 u13 13),Z1182,Z1182⟩,(R u112 Z2481 112),Z3784⟩,⟨⟨Z281,Z6749,Z281,Z281⟩,⟨Z1507,(R Z7681 u64 64),Z1507,Z1507⟩,(R u53 Z2735 53),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z6923 u13 13),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u68 Z1853 68),(R u57 Z2916 57),(R (R Z4994 u79 79) u109 109)⟩,⟨⟨(R u68 Z999 68),Z7206,(R u68 Z999 68),(R u68 Z999 68)⟩,Z2030,Z3488,(R Z5290 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5679 u107 107) u127 127),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1233 u96 96),(R Z7395 u13 13),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u112 Z2497 112),Z3860⟩,⟨⟨(R u4 Z346 4),Z6786,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z7762 u64 64),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,(R u53 Z2762 53),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124)⟩,⟨⟨(R Z731 u13 13),Z6944,(R Z731 u13 13),(R Z731 u13 13)⟩,(R u117 Z1909 117),(R (R Z3075 u59 59) u64 64),(R (R (R Z5033 u79 79) u109 109) u124 124)⟩,⟨⟨(R u117 Z1058 117),Z7260,(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R u112 Z2073 112),Z3581,(R (R Z5416 u124 124) u127 127)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z5795 u107 107) u109 109) u127 127),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u123 (R u91 Z1374 91) 123),Z7457,(R u123 (R u91 Z1374 91) 123),(R u123 (R u91 Z1374 91) 123)⟩,Z2582,Z3886⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z6845,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1724,(R Z7814 u64 64),Z1724,Z1724⟩,(R u53 Z2810 53),(R (R (R Z4902 u78 78) u124 124) u127 127)⟩,⟨⟨Z882,(R Z7008 u64 64),Z882,Z882⟩,Z1963,(R (R Z3232 u59 59) u64 64),(R (R Z5102 u32 32) u96 96)⟩,⟨⟨Z1101,(R Z7293 u13 13),Z1101,Z1101⟩,Z2252,Z3641,(R (R (R Z5589 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u65 Z213 65),Z6537,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z7500 u64 64),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2678,(R (R Z4421 u32 32) u96 96)⟩,⟨⟨(R u4 Z563 4),Z6902,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z7847 u64 64),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,Z2893,(R (R Z4949 u79 79) u124 124)⟩,⟨⟨(R Z938 u27 27),(R Z7180 u13 13),(R Z938 u27 27),(R Z938 u27 27)⟩,Z2007,Z3359,(R (R Z5222 u32 32) u96 96)⟩,⟨⟨Z1129,(R (R Z7331 u13 13) u64 64),Z1129,Z1129⟩,(R u112 (R u106 Z2385 106) 112),Z3730,(R (R (R Z5619 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1198,(R Z7380 u13 13),Z1198,Z1198⟩,(R u112 Z2485 112),Z3803⟩,⟨⟨Z317,(R Z6764 u13 13),Z317,Z317⟩,⟨Z1517,(R Z7704 u64 64),Z1517,Z1517⟩,(R u117 Z2741 117),(R (R (R Z4755 u32 32) u78 78) u96 96)⟩,⟨⟨Z672,(R Z6928 u13 13),Z672,Z672⟩,(R u68 Z1862 68),(R u57 Z2927 57),(R (R Z5001 u79 79) u127 127)⟩,⟨⟨(R u68 Z1010 68),Z7235,(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R Z2051 u48 48),Z3498,(R (R Z5340 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5686 u109 109) u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u57 Z1245 57),Z7425,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u112 Z2501 112),Z3868⟩,⟨⟨(R u4 Z353 4),(R Z6792 u64 64),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1569,(R Z7786 u64 64),Z1569,Z1569⟩,(R u117 Z2782 117),(R (R Z4846 u78 78) u124 124)⟩,⟨⟨(R Z780 u48 48),Z6973,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1935,(R u57 (R u53 Z3123 53) 57),(R Z5043 u79 79)⟩,⟨⟨(R u117 Z1065 117),Z7269,(R u117 Z1065 117),(R u117 Z1065 117)⟩,(R u57 Z2100 57),Z3586,(R (R (R Z5512 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5837 u109 109) u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1384 91),Z7472,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2602,(R (R Z4013 u78 78) u107 107)⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z6860,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u106 Z1749 106),(R Z7822 u64 64),(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u53 Z2821 53),(R (R Z4918 u79 79) u124 124)⟩,⟨⟨Z892,Z7031,Z892,Z892⟩,Z1971,(R Z3237 u59 59),(R (R Z5121 u32 32) u96 96)⟩,⟨⟨Z1113,(R Z7297 u13 13),Z1113,Z1113⟩,(R u112 (R u106 Z2279 106) 112),Z3675,(R (R Z5594 u32 32) u96 96)⟩⟩,⟨⟨⟨Z228,Z6553,Z228,Z228⟩,⟨(R Z1471 u13 13),Z7534,(R Z1471 u13 13),(R Z1471 u13 13)⟩,(R (R Z2714 u115 115) u124 124),(R (R (R Z4439 u32 32) u96 96) u109 109)⟩,⟨⟨(R u68 Z577 68),Z6908,(R u68 Z577 68),(R u68 Z577 68)⟩,(R u4 Z1822 4),Z2897,(R (R Z4970 u79 79) u107 107)⟩,⟨⟨(R Z966 u115 115),(R Z7185 u13 13),(R Z966 u115 115),(R Z966 u115 115)⟩,Z2013,Z3384,(R (R (R Z5239 u32 32) u96 96) u109 109)⟩,⟨⟨Z1160,(R (R Z7342 u13 13) u64 64),Z1160,Z1160⟩,Z2401,Z3737,(R (R (R Z5623 u32 32) u96 96) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1167,(R Z7353 u13 13),Z1167,Z1167⟩,Z2416,Z3763⟩,⟨⟨Z264,(R Z6715 u13 13),Z264,Z264⟩,⟨(R (R Z1495 u89 89) u125 125),Z7586,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u53 Z2721 53),(R (R Z4464 u32 32) u96 96)⟩,⟨⟨(R u68 Z589 68),Z6915,(R u68 Z589 68),(R u68 Z589 68)⟩,(R u4 Z1833 4),Z2902,(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109)⟩,⟨⟨(R u4 Z980 4),Z7193,(R u4 Z980 4),(R u4 Z980 4)⟩,Z2022,Z3427,(R (R Z5245 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5651 u32 32) u96 96) u124 124) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1212,(R Z7388 u13 13),Z1212,Z1212⟩,(R u112 Z2490 112),Z3827⟩,⟨⟨(R Z333 u79 79),(R Z6774 u13 13),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1531,Z7724,Z1531,Z1531⟩,Z2753,(R (R (R Z4826 u32 32) u78 78) u96 96)⟩,⟨⟨Z714,Z6936,Z714,Z714⟩,(R u53 Z1879 53),(R u57 Z2950 57),(R (R Z5011 u79 79) u127 127)⟩,⟨⟨Z1023,Z7243,Z1023,Z1023⟩,(R u112 Z2058 112),Z3530,(R (R (R Z5349 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z5723 u107 107),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z1313 u10 10),Z7439,(R Z1313 u10 10),(R Z1313 u10 10)⟩,(R u112 Z2506 112),Z3878⟩,⟨⟨(R u68 Z371 68),Z6823,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u1 Z1663 1),Z7799,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u117 Z2787 117),(R (R Z4858 u78 78) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6989,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1945,Z3183,(R (R Z5053 u79 79) u127 127)⟩,⟨⟨Z1087,Z7283,Z1087,Z1087⟩,(R (R u106 (R Z2183 u105 105) 106) u122 122),Z3611,(R (R Z5519 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z6193,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1394,(R Z7482 u64 64),Z1394,Z1394⟩,(R Z2635 u59 59),(R Z4153 u107 107)⟩,⟨⟨Z515,(R Z6873 u64 64),Z515,Z515⟩,⟨Z1779,(R Z7831 u64 64),Z1779,Z1779⟩,Z2859,(R (R Z4929 u79 79) u109 109)⟩,⟨⟨Z903,(R Z7173 u13 13),Z903,Z903⟩,Z1982,Z3337,Z5134⟩,⟨⟨Z1122,(R Z7302 u13 13),Z1122,Z1122⟩,(R Z2320 u13 13),Z3691,(R (R (R Z5600 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5639 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1175,(R Z7364 u13 13),Z1175,Z1175⟩,Z2420,Z3780⟩,⟨⟨(R Z277 u66 66),Z6725,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1500,(R Z7666 u64 64),Z1500,Z1500⟩,(R u53 Z2729 53),Z4499⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z6920 u13 13),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,(R u4 Z1838 4),Z2909,(R (R (R Z4989 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z987 4),Z7199,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2026,Z3470,(R (R Z5277 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5661,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1230 u96 96),(R Z7392 u13 13),(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u112 Z2494 112),Z3837⟩,⟨⟨(R u4 Z340 4),(R (R Z6778 u13 13) u64 64),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z7753 u64 64),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u53 Z2758 53),(R (R (R Z4832 u32 32) u78 78) u96 96)⟩,⟨⟨Z724,Z6941,Z724,Z724⟩,(R u117 Z1900 117),Z3072,(R (R (R Z5028 u79 79) u107 107) u127 127)⟩,⟨⟨(R u53 Z1038 53),Z7254,(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u112 Z2067 112),Z3547,(R (R Z5389 u107 107) u127 127)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5751 u124 124) u127 127),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u74 Z1331 74),Z7449,(R u74 Z1331 74),(R u74 Z1331 74)⟩,(R u57 (R u53 Z2525 53) 57),Z3883⟩,⟨⟨(R u68 Z378 68),Z6836,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7807 u64 64),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u53 Z2807 53),(R (R Z4881 u78 78) u109 109)⟩,⟨⟨Z864,(R Z7000 u64 64),Z864,Z864⟩,Z1957,(R (R Z3206 u122 122) u125 125),(R Z5065 u109 109)⟩,⟨⟨Z1097,Z7290,Z1097,Z1097⟩,Z2207,Z3633,(R Z5529 u124 124)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z6409,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1420 u32 32),(R Z7487 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,Z2668,(R Z4187 u127 127)⟩,⟨⟨(R u4 Z551 4),(R Z6882 u64 64),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1789,(R Z7839 u64 64),Z1789,Z1789⟩,(R Z2881 u64 64),(R Z4940 u79 79)⟩,⟨⟨(R Z914 u66 66),(R Z7177 u13 13),(R Z914 u66 66),(R Z914 u66 66)⟩,Z1998,Z3353,(R Z5192 u127 127)⟩,⟨⟨Z1126,(R Z7316 u13 13),Z1126,Z1126⟩,Z2357,Z3726,(R (R Z5606 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5643 u32 32) u96 96) u115 115),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1183,(R (R Z7369 u13 13) u64 64),Z1183,Z1183⟩,(R u112 Z2482 112),Z3786⟩,⟨⟨Z301,Z6755,Z301,Z301⟩,⟨Z1508,Z7682,Z1508,Z1508⟩,(R u53 Z2736 53),(R (R Z4740 u78 78) u79 79)⟩,⟨⟨Z666,(R Z6924 u13 13),Z666,Z666⟩,(R u68 Z1854 68),(R u57 Z2917 57),(R Z4998 u79 79)⟩,⟨⟨(R u68 Z1002 68),Z7212,(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2033,Z3489,(R Z5303 u115 115)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z5683 u109 109),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1234 u96 96),(R (R Z7396 u13 13) u64 64),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u112 Z2498 112),Z3861⟩,⟨⟨(R u4 Z347 4),Z6787,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1553,Z7763,Z1553,Z1553⟩,(R u53 Z2763 53),(R (R (R Z4836 u32 32) u78 78) u96 96)⟩,⟨⟨Z758,(R Z6945 u64 64),Z758,Z758⟩,(R u117 Z1913 117),(R u57 (R u53 Z3110 53) 57),(R (R Z5034 u79 79) u109 109)⟩,⟨⟨(R u117 Z1059 117),Z7261,(R u117 Z1059 117),(R u117 Z1059 117)⟩,(R u112 Z2076 112),Z3582,(R Z5417 u127 127)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5816 u107 107) u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u91 Z1375 91),Z7458,(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2585,(R (R (R Z3997 u32 32) u78 78) u96 96)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z6847 u64 64),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R Z1734 u42 42),Z7818,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u53 Z2817 53),(R (R (R Z4908 u32 32) u79 79) u96 96)⟩,⟨⟨Z885,(R Z7021 u64 64),Z885,Z885⟩,Z1966,(R (R Z3233 u59 59) u64 64),(R (R Z5115 u32 32) u96 96)⟩,⟨⟨Z1102,(R Z7294 u13 13),Z1102,Z1102⟩,(R (R Z2264 u42 42) u48 48),Z3642,(R (R (R Z5590 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6541,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1447,Z7510,Z1447,Z1447⟩,Z2704,(R (R Z4423 u32 32) u96 96)⟩,⟨⟨(R u4 Z564 4),Z6905,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1816 u107 107) u115 115),Z7849,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,Z2894,(R (R Z4951 u79 79) u127 127)⟩,⟨⟨(R Z941 u27 27),(R Z7181 u13 13),(R Z941 u27 27),(R Z941 u27 27)⟩,Z2008,Z3373,(R (R Z5235 u32 32) u96 96)⟩,⟨⟨Z1135,(R Z7333 u13 13),Z1135,Z1135⟩,(R u112 (R u106 Z2386 106) 112),Z3732,(R (R (R (R Z5620 u32 32) u96 96) u107 107) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1203 u32 32),(R (R Z7382 u13 13) u64 64),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u112 Z2486 112),Z3806⟩,⟨⟨(R Z328 u79 79),(R Z6767 u13 13),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1518,Z7709,Z1518,Z1518⟩,(R u117 Z2744 117),(R (R (R Z4771 u32 32) u78 78) u96 96)⟩,⟨⟨Z710,(R Z6929 u13 13),Z710,Z710⟩,(R u68 Z1863 68),(R u57 Z2928 57),(R (R Z5003 u79 79) u107 107)⟩,⟨⟨(R u68 Z1012 68),(R Z7237 u64 64),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2052 u48 48),Z3500,(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5697 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u57 Z1253 57),Z7428,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u112 Z2502 112),Z3873⟩,⟨⟨(R u68 Z361 68),Z6796,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1573,(R Z7790 u64 64),Z1573,Z1573⟩,(R u117 Z2783 117),(R Z4847 u78 78)⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z6976,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,Z1937,(R Z3179 u64 64),(R (R Z5044 u79 79) u124 124)⟩,⟨⟨(R u117 Z1067 117),Z7274,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2102 57),Z3589,(R (R (R Z5513 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5861 u124 124) u127 127),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u123 (R u91 Z1385 91) 123),(R Z7473 u64 64),(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩,(R (R Z2607 u113 113) u122 122),(R Z4035 u78 78)⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z6862 u64 64),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u106 Z1752 106),Z7823,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u53 Z2822 53),(R Z4919 u79 79)⟩,⟨⟨Z895,(R Z7033 u64 64),Z895,Z895⟩,Z1972,(R u112 Z3304 112),(R (R Z5123 u32 32) u96 96)⟩,⟨⟨Z1114,(R Z7298 u13 13),Z1114,Z1114⟩,(R u112 (R u106 Z2281 106) 112),Z3677,(R (R (R Z5595 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨Z248,Z6557,Z248,Z248⟩,⟨(R Z1472 u13 13),(R Z7565 u64 64),(R Z1472 u13 13),(R Z1472 u13 13)⟩,(R Z2715 u115 115),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R u68 Z581 68),Z6910,(R u68 Z581 68),(R u68 Z581 68)⟩,(R u4 Z1825 4),Z2898,(R (R Z4978 u79 79) u127 127)⟩,⟨⟨Z970,(R (R Z7187 u13 13) u64 64),Z970,Z970⟩,Z2014,Z3385,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z1161,(R Z7343 u13 13),Z1161,Z1161⟩,Z2412,Z3738,(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1169,(R Z7358 u13 13),Z1169,Z1169⟩,Z2417,Z3775⟩,⟨⟨Z270,Z6716,Z270,Z270⟩,⟨(R (R Z1496 u89 89) u125 125),Z7641,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u53 Z2724 53),(R (R (R Z4465 u32 32) u96 96) u127 127)⟩,⟨⟨(R u68 Z590 68),(R Z6916 u64 64),(R u68 Z590 68),(R u68 Z590 68)⟩,(R u4 Z1834 4),Z2905,(R (R (R Z4985 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z982 4),Z7195,(R u4 Z982 4),(R u4 Z982 4)⟩,Z2023,Z3428,(R (R (R Z5246 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1221,(R Z7389 u13 13),Z1221,Z1221⟩,(R u112 Z2491 112),Z3828⟩,⟨⟨Z334,(R Z6775 u13 13),Z334,Z334⟩,⟨Z1533,(R Z7732 u64 64),Z1533,Z1533⟩,(R u53 Z2754 53),(R (R (R Z4827 u32 32) u78 78) u96 96)⟩,⟨⟨Z715,Z6937,Z715,Z715⟩,(R u53 Z1885 53),(R u57 Z2951 57),(R (R (R Z5021 u79 79) u107 107) u109 109)⟩,⟨⟨(R u53 Z1027 53),Z7245,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2059,Z3531,(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z5724 u107 107) u127 127),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z1314 u10 10),Z7441,(R Z1314 u10 10),(R Z1314 u10 10)⟩,(R u57 (R u53 Z2512 53) 57),Z3880⟩,⟨⟨(R u68 Z372 68),Z6825,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u65 Z1689 65),Z7803,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u117 Z2788 117),(R (R Z4874 u78 78) u107 107)⟩,⟨⟨(R u65 Z843 65),Z6996,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1947,Z3199,(R (R (R Z5055 u79 79) u124 124) u127 127)⟩,⟨⟨Z1088,Z7284,Z1088,Z1088⟩,Z2194,Z3613,(R (R (R Z5520 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z6253 u13 13),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1409,Z7483,Z1409,Z1409⟩,(R Z2639 u59 59),Z4167⟩,⟨⟨(R Z517 u27 27),Z6875,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1782,Z7834,Z1782,Z1782⟩,Z2869,(R (R Z4932 u79 79) u115 115)⟩,⟨⟨Z908,(R Z7174 u13 13),Z908,Z908⟩,Z1984,Z3341,(R Z5135 u124 124)⟩,⟨⟨Z1123,(R Z7303 u13 13),Z1123,Z1123⟩,(R Z2321 u13 13),Z3692,(R (R Z5602 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5640 u32 32) u96 96) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1178,(R Z7366 u13 13),Z1178,Z1178⟩,Z2421,Z3782⟩,⟨⟨(R (R Z279 u66 66) u78 78),Z6727,(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1505,(R Z7672 u64 64),Z1505,Z1505⟩,(R u53 Z2731 53),(R Z4613 u107 107)⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z6921 u13 13),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,(R u68 Z1848 68),Z2910,(R (R (R (R Z4990 u32 32) u79 79) u96 96) u127 127)⟩,⟨⟨(R u4 Z989 4),Z7200,(R u4 Z989 4),(R u4 Z989 4)⟩,Z2027,Z3471,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5676 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1231,(R Z7393 u13 13),Z1231,Z1231⟩,(R u112 Z2495 112),Z3854⟩,⟨⟨(R u4 Z341 4),Z6779,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1549 u78 78) u96 96),Z7755,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,(R u53 Z2760 53),(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115)⟩,⟨⟨Z725,Z6942,Z725,Z725⟩,(R u117 Z1903 117),(R (R Z3073 u59 59) u64 64),(R (R Z5030 u79 79) u109 109)⟩,⟨⟨(R u117 Z1053 117),(R Z7256 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u112 Z2070 112),Z3550,(R (R Z5394 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5752 u127 127),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1336 u89 89) u122 122),Z7450,(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,Z2576,Z3884⟩,⟨⟨(R u68 Z379 68),Z6840,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1712,Z7810,Z1712,Z1712⟩,(R u53 Z2808 53),(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨Z869,Z7005,Z869,Z869⟩,Z1959,(R (R Z3207 u122 122) u125 125),(R (R Z5075 u32 32) u96 96)⟩,⟨⟨Z1098,(R Z7291 u64 64),Z1098,Z1098⟩,Z2242,Z3635,(R Z5531 u127 127)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6453,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1422 91),(R Z7488 u64 64),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2671,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R u4 Z554 4),(R Z6883 u64 64),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1813 u107 107),(R Z7841 u64 64),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z2890,(R (R Z4944 u79 79) u109 109)⟩,⟨⟨(R Z915 u66 66),(R Z7178 u13 13),(R Z915 u66 66),(R Z915 u66 66)⟩,Z2001,Z3355,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z1127,(R Z7328 u13 13),Z1127,Z1127⟩,Z2358,Z3727,(R (R (R Z5607 u32 32) u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5644 u32 32) u96 96) u115 115) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1186,(R Z7373 u13 13),Z1186,Z1186⟩,(R u112 Z2483 112),Z3787⟩,⟨⟨Z302,Z6760,Z302,Z302⟩,⟨Z1509,(R Z7684 u64 64),Z1509,Z1509⟩,(R u117 Z2737 117),(R (R (R Z4743 u78 78) u79 79) u109 109)⟩,⟨⟨Z667,(R Z6925 u13 13),Z667,Z667⟩,(R u68 Z1857 68),(R u57 Z2918 57),(R (R Z4999 u79 79) u124 124)⟩,⟨⟨(R u68 Z1006 68),Z7224,(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2040,Z3495,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5684 u109 109) u124 124),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R (R Z7397 u13 13) u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u112 Z2499 112),Z3862⟩,⟨⟨(R u4 Z351 4),Z6789,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1567,(R Z7765 u64 64),Z1567,Z1567⟩,(R u117 Z2780 117),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127)⟩,⟨⟨Z759,Z6954,Z759,Z759⟩,(R Z1919 u109 109),(R u57 (R u53 Z3116 53) 57),(R (R (R Z5035 u79 79) u109 109) u127 127)⟩,⟨⟨(R u117 Z1062 117),Z7262,(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2079,Z3583,(R (R Z5509 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5826 u109 109),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R Z7460 u64 64),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩,Z2598,(R (R (R Z3999 u32 32) u78 78) u96 96)⟩,⟨⟨(R u65 Z424 65),Z6853,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1736 u42 42),Z7819,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u53 Z2818 53),(R (R Z4913 u79 79) u109 109)⟩,⟨⟨Z887,(R Z7026 u64 64),Z887,Z887⟩,Z1969,(R (R Z3234 u59 59) u64 64),(R (R (R Z5118 u32 32) u96 96) u107 107)⟩,⟨⟨Z1103,(R Z7295 u13 13),Z1103,Z1103⟩,(R Z2266 u42 42),Z3647,(R (R Z5592 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z6545,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1469,(R Z7511 u64 64),Z1469,Z1469⟩,Z2705,(R (R Z4424 u32 32) u96 96)⟩,⟨⟨(R u4 Z566 4),Z6906,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1817 u107 107) u115 115),(R Z7851 u64 64),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,Z2895,(R (R (R Z4966 u32 32) u79 79) u96 96)⟩,⟨⟨(R u91 Z948 91),(R Z7182 u13 13),(R u91 Z948 91),(R u91 Z948 91)⟩,Z2010,Z3375,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨Z1157,(R Z7339 u13 13),Z1157,Z1157⟩,(R u112 Z2388 112),Z3733,(R (R (R Z5621 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5648 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1205,(R Z7384 u13 13),Z1205,Z1205⟩,(R u112 Z2487 112),Z3808⟩,⟨⟨(R Z329 u79 79),(R Z6768 u13 13),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1519,Z7713,Z1519,Z1519⟩,(R u117 Z2745 117),(R (R (R Z4786 u32 32) u78 78) u96 96)⟩,⟨⟨Z711,(R (R Z6931 u13 13) u64 64),Z711,Z711⟩,(R u68 Z1864 68),(R (R u57 Z2929 57) u59 59),(R (R Z5004 u79 79) u109 109)⟩,⟨⟨(R u68 Z1013 68),Z7238,(R u68 Z1013 68),(R u68 Z1013 68)⟩,(R Z2054 u48 48),Z3501,(R (R (R Z5343 u32 32) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5704 u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u57 Z1254 57),Z7431,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u112 Z2503 112),Z3874⟩,⟨⟨(R u68 Z365 68),Z6798,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z7795 u64 64),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,(R u117 Z2784 117),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R (R Z784 u32 32) u48 48),Z6979,(R (R Z784 u32 32) u48 48),(R (R Z784 u32 32) u48 48)⟩,Z1939,(R Z3180 u64 64),(R Z5045 u79 79)⟩,⟨⟨(R u117 Z1069 117),Z7275,(R u117 Z1069 117),(R u117 Z1069 117)⟩,(R u106 (R u74 Z2175 74) 106),Z3591,(R (R Z5515 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z5872 u124 124) u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u123 (R u91 Z1386 91) 123),Z7475,(R u123 (R u91 Z1386 91) 123),(R u123 (R u91 Z1386 91) 123)⟩,(R (R Z2608 u113 113) u122 122),(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨(R (R u74 (R Z487 u66 66) 74) u78 78),Z6865,(R (R u74 (R Z487 u66 66) 74) u78 78),(R (R u74 (R Z487 u66 66) 74) u78 78)⟩,⟨(R u106 Z1755 106),Z7824,(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u117 Z2835 117),(R (R Z4920 u79 79) u127 127)⟩,⟨⟨Z897,Z7034,Z897,Z897⟩,Z1974,(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z5124 u32 32) u96 96) u124 124)⟩,⟨⟨Z1116,(R Z7299 u13 13),Z1116,Z1116⟩,Z2316,Z3684,(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨Z249,Z6561,Z249,Z249⟩,⟨Z1475,Z7567,Z1475,Z1475⟩,(R (R Z2716 u115 115) u124 124),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z6912,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,(R u4 Z1827 4),Z2899,(R (R (R Z4979 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z973 4),Z7190,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2016,Z3390,(R (R (R Z5242 u32 32) u96 96) u115 115)⟩,⟨⟨Z1163,(R Z7349 u13 13),Z1163,Z1163⟩,Z2413,Z3739,(R (R (R Z5626 u32 32) u96 96) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1172,(R Z7359 u13 13),Z1172,Z1172⟩,Z2418,Z3776⟩,⟨⟨(R (R Z275 u66 66) u78 78),Z6719,(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z7651 u64 64),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u53 Z2725 53),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z6917 u13 13),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,(R u4 Z1836 4),Z2906,(R (R (R Z4987 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z984 4),Z7197,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2024,Z3465,(R Z5250 u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5654 u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1224,(R Z7390 u13 13),Z1224,Z1224⟩,(R u112 Z2492 112),Z3829⟩,⟨⟨(R u4 Z335 4),(R Z6776 u13 13),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1535,Z7742,Z1535,Z1535⟩,(R u53 Z2755 53),(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107)⟩,⟨⟨Z722,Z6939,Z722,Z722⟩,(R u53 Z1888 53),(R u57 Z2953 57),(R (R (R Z5026 u79 79) u107 107) u124 124)⟩,⟨⟨(R u53 Z1032 53),Z7252,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u112 Z2064 112),Z3534,(R (R (R Z5351 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5730 u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u74 Z1326 74),Z7447,(R u74 Z1326 74),(R u74 Z1326 74)⟩,(R u57 (R u53 Z2518 53) 57),Z3881⟩,⟨⟨(R u68 Z373 68),Z6826,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u65 Z1692 65),Z7805,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2789 117),(R (R (R Z4875 u78 78) u107 107) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6997,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1948,Z3200,(R (R Z5056 u79 79) u127 127)⟩,⟨⟨Z1090,Z7287,Z1090,Z1090⟩,Z2196,Z3620,Z5526⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6309,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1410,(R Z7485 u64 64),Z1410,Z1410⟩,Z2666,(R Z4171 u115 115)⟩,⟨⟨(R Z518 u27 27),Z6878,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1787,Z7835,Z1787,Z1787⟩,Z2878,(R (R Z4934 u79 79) u124 124)⟩,⟨⟨(R Z911 u66 66),(R Z7175 u13 13),(R Z911 u66 66),(R Z911 u66 66)⟩,Z1986,Z3351,(R Z5137 u127 127)⟩,⟨⟨Z1124,(R Z7304 u13 13),Z1124,Z1124⟩,Z2348,Z3696,(R (R Z5604 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5641 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1179,(R Z7367 u13 13),Z1179,Z1179⟩,(R (R (R (R Z2453 u79 79) u107 107) u109 109) u127 127),Z3783⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z6748 u13 13),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1506,(R Z7677 u64 64),Z1506,Z1506⟩,(R u53 Z2732 53),Z4679⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z6922 u13 13),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,(R u68 Z1851 68),Z2911,(R (R Z4993 u79 79) u107 107)⟩,⟨⟨(R u4 Z990 4),(R Z7201 u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2028,Z3472,(R (R Z5289 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5678 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1232 u96 96),(R (R Z7394 u13 13) u64 64),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u112 Z2496 112),Z3859⟩,⟨⟨(R u4 Z345 4),Z6781,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z7758 u64 64),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,(R u53 Z2761 53),(R (R (R Z4834 u32 32) u78 78) u96 96)⟩,⟨⟨(R Z729 u13 13),Z6943,(R Z729 u13 13),(R Z729 u13 13)⟩,(R u117 Z1907 117),(R (R Z3074 u59 59) u64 64),(R (R Z5032 u79 79) u109 109)⟩,⟨⟨(R u117 Z1056 117),Z7259,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u112 Z2071 112),Z3570,(R (R Z5411 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z5794 u107 107) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u91 Z1372 91),(R Z7452 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2581,Z3885⟩,⟨⟨Z387,Z6842,Z387,Z387⟩,⟨Z1718,Z7812,Z1718,Z1718⟩,(R u53 Z2809 53),(R (R Z4901 u78 78) u124 124)⟩,⟨⟨Z877,Z7006,Z877,Z877⟩,Z1962,(R (R Z3209 u122 122) u125 125),(R Z5087 u127 127)⟩,⟨⟨Z1100,(R Z7292 u64 64),Z1100,Z1100⟩,Z2250,Z3639,(R (R Z5587 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6493,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1423 91),Z7499,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2677,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u4 Z555 4),(R Z6901 u13 13),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1814 u115 115),Z7843,(R Z1814 u115 115),(R Z1814 u115 115)⟩,Z2892,(R Z4948 u79 79)⟩,⟨⟨(R Z916 u66 66),(R Z7179 u13 13),(R Z916 u66 66),(R Z916 u66 66)⟩,Z2003,Z3357,(R Z5200 u109 109)⟩,⟨⟨Z1128,(R Z7329 u13 13),Z1128,Z1128⟩,Z2368,Z3729,(R (R (R (R Z5617 u32 32) u96 96) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5645 u32 32) u96 96) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1195,(R Z7379 u13 13),Z1195,Z1195⟩,(R u112 Z2484 112),Z3789⟩,⟨⟨Z303,Z6761,Z303,Z303⟩,⟨Z1510,(R Z7686 u64 64),Z1510,Z1510⟩,(R u117 Z2740 117),(R (R (R Z4750 u78 78) u79 79) u127 127)⟩,⟨⟨Z668,(R Z6926 u13 13),Z668,Z668⟩,(R u68 Z1860 68),(R u57 Z2926 57),(R Z5000 u79 79)⟩,⟨⟨(R u68 Z1008 68),Z7229,(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2046,Z3496,(R (R Z5327 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z5685 u109 109),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1244 57),Z7404,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u112 Z2500 112),Z3866⟩,⟨⟨(R u4 Z352 4),Z6790,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1568,(R Z7767 u64 64),Z1568,Z1568⟩,(R u117 Z2781 117),(R Z4838 u78 78)⟩,⟨⟨Z760,(R Z6970 u64 64),Z760,Z760⟩,Z1924,(R u57 (R u53 Z3122 53) 57),(R (R Z5042 u79 79) u115 115)⟩,⟨⟨(R u117 Z1064 117),(R Z7264 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u57 Z2095 57),Z3585,(R (R Z5510 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5835 u109 109) u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u123 (R u91 Z1377 91) 123),Z7469,(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,Z2599,(R (R (R Z4000 u32 32) u78 78) u96 96)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z6856,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u106 Z1743 106),Z7821,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u53 Z2820 53),(R Z4917 u79 79)⟩,⟨⟨Z888,Z7028,Z888,Z888⟩,Z1970,(R Z3235 u64 64),(R (R (R Z5119 u32 32) u96 96) u109 109)⟩,⟨⟨Z1105,(R Z7296 u13 13),Z1105,Z1105⟩,(R (R Z2268 u42 42) u48 48),Z3651,(R (R (R Z5593 u32 32) u96 96) u115 115)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z6549,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1470 u13 13),(R Z7530 u64 64),(R Z1470 u13 13),(R Z1470 u13 13)⟩,(R (R Z2713 u115 115) u124 124),(R (R (R Z4437 u32 32) u96 96) u109 109)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),Z6907,(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1818,(R Z7852 u64 64),Z1818,Z1818⟩,Z2896,(R Z4967 u79 79)⟩,⟨⟨(R u91 Z954 91),(R Z7184 u13 13),(R u91 Z954 91),(R u91 Z954 91)⟩,Z2012,Z3382,(R (R (R Z5238 u32 32) u96 96) u107 107)⟩,⟨⟨Z1158,(R Z7340 u13 13),Z1158,Z1158⟩,(R u106 Z2391 106),Z3735,(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5649 u32 32) u96 96) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1207 u32 32),(R Z7385 u13 13),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u112 Z2488 112),Z3809⟩,⟨⟨Z330,(R Z6769 u13 13),Z330,Z330⟩,⟨Z1520,Z7715,Z1520,Z1520⟩,(R u117 Z2751 117),(R (R Z4798 u78 78) u127 127)⟩,⟨⟨Z712,Z6934,Z712,Z712⟩,Z1871,(R u57 Z2947 57),(R (R Z5009 u79 79) u124 124)⟩,⟨⟨(R u68 Z1015 68),Z7239,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2055 u48 48),Z3503,(R (R (R Z5344 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5705 u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1288,(R Z7433 u64 64),Z1288,Z1288⟩,(R u112 Z2504 112),Z3875⟩,⟨⟨(R u68 Z366 68),Z6803,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1590 91),(R Z7796 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u117 Z2785 117),(R (R Z4851 u78 78) u109 109)⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z6981 u64 64),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,Z1942,(R Z3181 u64 64),(R (R (R Z5048 u79 79) u115 115) u124 124)⟩,⟨⟨Z1076,Z7280,Z1076,Z1076⟩,(R u106 (R u74 Z2177 74) 106),Z3596,(R (R Z5517 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5989,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u123 (R u91 Z1387 91) 123),Z7480,(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩,(R (R Z2611 u113 113) u122 122),(R (R Z4088 u79 79) u107 107)⟩,⟨⟨Z493,Z6870,Z493,Z493⟩,⟨(R Z1761 u66 66),Z7825,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2836 117),(R (R (R Z4924 u32 32) u79 79) u96 96)⟩,⟨⟨Z899,(R Z7035 u64 64),Z899,Z899⟩,Z1976,Z3317,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨Z1119,(R Z7300 u13 13),Z1119,Z1119⟩,(R Z2318 u13 13),Z3686,(R (R (R Z5597 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨Z250,(R Z6565 u64 64),Z250,Z250⟩,⟨Z1476,Z7575,Z1476,Z1476⟩,(R (R Z2717 u115 115) u124 124),(R (R (R Z4457 u32 32) u96 96) u124 124)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),Z6913,(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,(R u4 Z1828 4),Z2900,(R (R (R Z4980 u32 32) u79 79) u96 96)⟩,⟨⟨(R u4 Z976 4),Z7191,(R u4 Z976 4),(R u4 Z976 4)⟩,Z2018,Z3422,(R (R Z5243 u32 32) u96 96)⟩,⟨⟨Z1164,(R Z7350 u13 13),Z1164,Z1164⟩,Z2414,Z3741,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17093 ok17093)
