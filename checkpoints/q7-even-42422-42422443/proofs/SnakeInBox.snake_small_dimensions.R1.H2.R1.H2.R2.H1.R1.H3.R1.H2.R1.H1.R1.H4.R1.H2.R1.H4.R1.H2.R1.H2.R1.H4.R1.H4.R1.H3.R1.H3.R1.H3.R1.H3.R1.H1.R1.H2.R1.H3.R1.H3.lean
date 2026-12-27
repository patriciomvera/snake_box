import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s24612 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1144014369836744758) (lf 155655) (lf 155655)) (node (lf 103915460059277) (lf 963864884029325356) (lf 103915460059277) (lf 103915460059277)) (node (lf 9076798002144061472918) (lf 1022425977131155478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 7010591491709087449108) (lf 3416479) (lf 3416479))) (node (node (lf 24740957888523) (lf 139646903238752) (lf 24740957888523) (lf 24740957888523)) (node (lf 11363716799950966112292) (lf 1135007169977679926) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 17047478486) (lf 1130525564072607792) (lf 17047478486) (lf 17047478486)) (node (lf 3440955) (lf 6936804518712649908250) (lf 3440955) (lf 3440955))) (node (node (lf 10268893333) (lf 6711574556) (lf 10268893333) (lf 10268893333)) (node (lf 8389107741) (lf 1135033558256894030) (lf 8389107741) (lf 8389107741)) (node (lf 7449927727) (lf 8117234002149041668108) (lf 7449927727) (lf 7449927727)) (node (lf 3375485) (lf 7010609516003201613862) (lf 3375485) (lf 3375485))) (node (node (lf 94569275629700) (lf 139650460008506) (lf 94569275629700) (lf 94569275629700)) (node (lf 7047028805) (lf 9372081032898448162936) (lf 7047028805) (lf 7047028805)) (node (lf 16712130743) (lf 7010456380421731205134) (lf 16712130743) (lf 16712130743)) (lf 16644104312))) (node (node (node (lf 1597603) (lf 1135009369605242938) (lf 1597603) (lf 1597603)) (node (lf 34637770711055) (lf 9371981911925203976236) (lf 34637770711055) (lf 34637770711055)) (node (lf 16644776088) (lf 1022407286104293408) (lf 16644776088) (lf 16644776088)) (node (lf 3277077) (lf 8191237155624174780436) (lf 3277077) (lf 3277077))) (node (node (lf 3288473615) (lf 1135043454599921784) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841255) (lf 1135007169977810998) (lf 105015642841255) (lf 105015642841255)) (node (lf 57731139018789) (lf 1022435875286089788) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 7969786161343779700768) (lf 3424597) (lf 3424597))) (node (node (lf 102264984453258) (lf 138546787418140) (lf 102264984453258) (lf 102264984453258)) (node (lf 12819292335) (lf 138546787385428) (lf 12819292335) (lf 12819292335)) (node (lf 958547) (lf 8191048000041778364428) (lf 958547) (lf 958547)) (node (lf 3277185) (lf 8117423177522647384120) (lf 3277185) (lf 3277185))) (node (node (lf 8486322024707295297670) (lf 119861129461846) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832672909) (lf 1022439170599796748) (lf 14832672909) (lf 14832672909)) (node (lf 136905775456473) (lf 6051207677487115059220) (lf 136905775456473) (lf 136905775456473)) (lf 981879285692973100))) (node (node (node (lf 1171591) (lf 6711574533) (lf 1171591) (lf 1171591)) (node (lf 1450033) (lf 9297996778346138517550) (lf 1450033) (lf 1450033)) (node (lf 9224371956933029609626) (lf 1022420480512458788) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227943) (lf 8117288050842128351254) (lf 3227943) (lf 3227943))) (node (node (lf 14161240211) (lf 16912449564) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 1144016568389894202) (lf 16711622839) (lf 16711622839)) (node (lf 108807751456828358694338600) (lf 1022439174357893188) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375461) (lf 6789149506826970382372) (lf 3375461) (lf 3375461))) (node (node (lf 33537319477269) (lf 138550008840236) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685025441) (lf 1035945568885276758) (lf 12685025441) (lf 12685025441)) (node (lf 2023603) (lf 7969741114352389636108) (lf 2023603) (lf 2023603)) (node (lf 8926167068) (lf 8191345265104976052286) (lf 8926167068) (lf 8926167068))) (node (node (lf 11879653541) (lf 17046683744) (lf 11879653541) (lf 11879653541)) (node (lf 981902380672499858) (lf 1022438071222370318) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072827) (lf 6051252713483388846100) (lf 2072827) (lf 2072827)) (lf 95666437734446))) (node (node (node (lf 1006739467) (lf 119853479051269) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 1135002771931299886) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 1130507971215212582) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 6493974574551758274586) (lf 3309873) (lf 3309873))) (node (node (lf 819738705199775878) (lf 1116992771199516700) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399583387) (lf 138546787287118) (lf 103916399583387) (lf 103916399583387)) (node (lf 1958115) (lf 6124958620587021942796) (lf 1958115) (lf 1958115)) (node (lf 3506539) (lf 7969840206738331500580) (lf 3506539) (lf 3506539))) (node (node (lf 10625756950164750401552) (lf 119858981978166) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1630279) (lf 9298276025712291807322) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 8117540246923703418892) (lf 958565) (lf 958565)) (lf 11543814188)) (node (node (lf 12550791339) (lf 9371729710346070769708) (lf 12550791339) (lf 12550791339)) (node (lf 103367511432038939215151174) (lf 1022435872601735188) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773386943) (lf 7969732111551181389844) (lf 140203773386943) (lf 140203773386943)) (lf 837769595174993974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102260219002885) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 963864884700430380) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (node (lf 3383707) (lf 8191183112428646236180) (lf 3383707) (lf 3383707))) (node (node (lf 9887652997286160605188) (lf 136348368306276) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1499191) (lf 9150548930943806783542) (lf 1499191) (lf 1499191)) (node (lf 53332690018337) (lf 1022424879901212728) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 7010609509406131847194) (lf 3309887) (lf 3309887))) (node (node (lf 10805780629) (lf 117654187327516) (lf 10805780629) (lf 10805780629)) (node (lf 139100906021037) (lf 117654455763028) (lf 139100906021037) (lf 139100906021037)) (node (lf 1958119) (lf 6936651388628737638412) (lf 1958119) (lf 1958119)) (node (lf 3473789) (lf 8117540261217354580006) (lf 3473789) (lf 3473789))) (node (node (lf 56628540203047) (lf 15435874382) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 1022401787203895308) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16577781975) (lf 7969714093854136991758) (lf 16577781975) (lf 16577781975)) (lf 17046741118))) (node (node (node (lf 172037) (lf 8926167118) (lf 172037) (lf 172037)) (node (lf 105015240155303) (lf 6863008546213539004462) (lf 105015240155303) (lf 105015240155303)) (node (lf 104576584825608357357961242) (lf 1022420480244023328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227927) (lf 8117540251321749930004) (lf 3227927) (lf 3227927))) (node (node (lf 1204243) (lf 1144052852877934716) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 9371981917422762115126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 108203214782563847118798918) (lf 1022424880303865918) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473751) (lf 8191183119025716002848) (lf 3473751) (lf 3473751))) (node (node (lf 981886983751221386) (lf 1144040757645852700) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 140200551866551) (lf 138546787418196) (lf 140200551866551) (lf 140200551866551)) (node (lf 811091) (lf 6936696424625011425292) (lf 811091) (lf 811091)) (node (lf 94560953008133) (lf 8191237175415384080440) (lf 94560953008133) (lf 94560953008133))) (node (node (lf 3825541159) (lf 136353804124246) (lf 3825541159) (lf 3825541159)) (node (lf 12322920488879339945998) (lf 1022407284896333838) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136904835801273) (lf 7010438369321756573716) (lf 136904835801273) (lf 136904835801273)) (lf 94566926286892))) (node (node (node (lf 139271) (lf 136348368306260) (lf 139271) (lf 139271)) (node (lf 1369121227708629008) (lf 95663954755630) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53332555817045) (lf 1022424878559035428) (lf 53332555817045) (lf 53332555817045)) (node (lf 3440941) (lf 6936723451720333836310) (lf 3440941) (lf 3440941))) (node (node (lf 83572884127876) (lf 981879282806915100) (lf 83572884127876) (lf 83572884127876)) (node (lf 16711622809) (lf 9371927876426256826426) (lf 16711622809) (lf 16711622809)) (node (lf 16712016041) (lf 1022439174492110918) (lf 16712016041) (lf 16712016041)) (node (lf 3506533) (lf 6789194542823244169252) (lf 3506533) (lf 3506533))) (node (node (lf 51131384602653) (lf 11677630510) (lf 51131384602653) (lf 51131384602653)) (node (lf 104466222547104) (lf 1117010363385938006) (lf 104466222547104) (lf 104466222547104)) (node (lf 1859795) (lf 7969786150348663422988) (lf 1859795) (lf 1859795)) (node (lf 8926265372) (lf 8191345268403510935620) (lf 8926265372) (lf 8926265372))) (node (node (lf 15637815465) (lf 17046683748) (lf 15637815465) (lf 15637815465)) (node (lf 51133264076821) (lf 1022399588717477908) (lf 51133264076821) (lf 51133264076821)) (node (lf 2072701) (lf 6936696429023057936404) (lf 2072701) (lf 2072701)) (lf 981880385204600878))) (node (node (node (lf 5033287691) (lf 1117012563281772634) (lf 5033287691) (lf 5033287691)) (node (lf 12282388627) (lf 9298276001523035996206) (lf 12282388627) (lf 12282388627)) (node (lf 53332690001999) (lf 1022438072832983078) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506485) (lf 7969714100451206758426) (lf 3506485) (lf 3506485))) (node (node (lf 963870385950048390) (lf 963872580610506780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 1135024762163740750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1859787) (lf 7969633027961332547596) (lf 1859787) (lf 1859787)) (node (lf 3391859) (lf 8191237164420267802660) (lf 3391859) (lf 3391859))) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 138546787418208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523817079) (lf 6051198666989325418510) (lf 8523817079) (lf 8523817079)) (lf 12214919222)) (node (node (lf 6862972516324592599178) (lf 9297978762848117375020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 122610110881991) (lf 1130525562193559572) (lf 122610110881991) (lf 122610110881991)) (node (lf 1148555359906676926) (lf 6936723450620822208532) (lf 1148555359906676926) (lf 1148555359906676926)) (lf 981884783385329718)))) (node (node (node (node (lf 1138823) (lf 102261024309253) (lf 1138823) (lf 1138823)) (node (lf 846771849111306380) (lf 94564711661612) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526963769429) (lf 1022408385213284378) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260681) (lf 7969840197942238478356) (lf 3260681) (lf 3260681))) (node (node (lf 43433863553039) (lf 139647037456484) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772698647) (lf 981884781036519478) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321697) (lf 1130525564609478712) (lf 6510321697) (lf 6510321697)) (node (lf 3342661) (lf 7969849208440028119066) (lf 3342661) (lf 3342661))) (node (node (lf 14563942553) (lf 1135026961187029020) (lf 14563942553) (lf 14563942553)) (node (lf 34638576148527) (lf 1144031961552699476) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911023) (lf 5903651734897633214476) (lf 16040911023) (lf 16040911023)) (node (lf 3383707) (lf 7010609521500759752752) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120685952419553286) (lf 14362001492) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698504387) (lf 1022413881831981068) (lf 14698504387) (lf 14698504387)) (node (lf 8121147481) (lf 7969786151448175050766) (lf 8121147481) (lf 8121147481)) (lf 819749699107340332))) (node (node (node (lf 1220741) (lf 138547391594574) (lf 1220741) (lf 1220741)) (node (lf 105015105872015) (lf 9150404811357684154414) (lf 105015105872015) (lf 105015105872015)) (node (lf 122610379350227) (lf 1022435873407041568) (lf 122610379350227) (lf 122610379350227)) (node (lf 3375389) (lf 6936669408524805292054) (lf 3375389) (lf 3375389))) (node (node (lf 10134659219) (lf 12482723868) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 981886979388588090) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 131407143297191) (lf 990896378270679102) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391835) (lf 7969849211738563002400) (lf 3391835) (lf 3391835))) (node (node (lf 51129505521691) (lf 95669054717996) (lf 51129505521691) (lf 51129505521691)) (node (lf 12819341497) (lf 1135043453861691476) (lf 12819341497) (lf 12819341497)) (node (lf 2023669) (lf 8191075021639542636556) (lf 2023669) (lf 2023669)) (node (lf 95666571690012) (lf 7969876248729490063420) (lf 95666571690012) (lf 95666571690012))) (node (node (lf 7046766629) (lf 14630551642) (lf 7046766629) (lf 7046766629)) (node (lf 5704933443) (lf 1022418280012775438) (lf 5704933443) (lf 5704933443)) (node (lf 9187586568371679461560) (lf 6125012668180596998164) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1116987274648551468))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456468) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11879686313) (lf 9150548926545760272430) (lf 11879686313) (lf 11879686313)) (node (lf 51133398294557) (lf 1044959919126413348) (lf 51133398294557) (lf 51133398294557)) (node (lf 3440943) (lf 8117396137233185439766) (lf 3440943) (lf 3440943))) (node (node (lf 1237015) (lf 1144008871808172060) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 1144016568389992506) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 892971) (lf 1022439175700070488) (lf 892971) (lf 892971)) (node (lf 3424615) (lf 8191147092427720228900) (lf 3424615) (lf 3424615))) (node (node (lf 51131384569869) (lf 11677761582) (lf 51131384569869) (lf 51131384569869)) (node (lf 13356277955) (lf 119853479100506) (lf 13356277955) (lf 13356277955)) (node (lf 2007157) (lf 7969822179145682452492) (lf 2007157) (lf 2007157)) (lf 8926298140)) (node (node (lf 3959791659) (lf 138555109113976) (lf 3959791659) (lf 3959791659)) (node (lf 102762974726248130400632852) (lf 1022408384810631188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105000128732) (lf 8191075026037589147668) (lf 139105000128732) (lf 139105000128732)) (lf 95666437914670))) (node (node (node (lf 13624254603) (lf 1144034161180262490) (lf 13624254603) (lf 13624254603)) (node (lf 3825623061) (lf 9150422830154240180278) (lf 3825623061) (lf 3825623061)) (node (lf 69825364451415) (lf 1022420481317765168) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473719) (lf 6936723453919357091866) (lf 3473719) (lf 3473719))) (node (node (lf 3825410071) (lf 1116994970222805020) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 1135026961187029070) (lf 4094124077) (lf 4094124077)) (node (lf 1663147) (lf 6051198665889813790732) (lf 1663147) (lf 1663147)) (node (lf 3539315) (lf 8117360117232259432486) (lf 3539315) (lf 3539315))) (node (node (lf 12013887651) (lf 12482936890) (lf 12013887651) (lf 12013887651)) (node (lf 117661100425350) (lf 1144052852273938528) (lf 117661100425350) (lf 117661100425350)) (node (lf 8523800663) (lf 7969660050658608447502) (lf 8523800663) (lf 8523800663)) (lf 1089620)) (node (node (lf 33538393350157) (lf 8043618180232095678508) (lf 33538393350157) (lf 33538393350157)) (node (lf 122609976631495) (lf 1022407285433204758) (lf 122609976631495) (lf 122609976631495)) (node (lf 8523817057) (lf 8191102047635353419796) (lf 8523817057) (lf 8523817057)) (lf 100064618610742)))) (node (node (node (node (lf 1335435) (lf 102263507681338) (lf 1335435) (lf 1335435)) (node (lf 34637904994343) (lf 1116987273641754668) (lf 34637904994343) (lf 34637904994343)) (node (lf 16644776150) (lf 1022424877887946778) (lf 16644776150) (lf 16644776150)) (node (lf 3260685) (lf 7969849205141493235732) (lf 3260685) (lf 3260685))) (node (node (lf 9597698182) (lf 1135033558995271782) (lf 9597698182) (lf 9597698182)) (node (lf 101717107957927) (lf 1135007169977778230) (lf 101717107957927) (lf 101717107957927)) (node (lf 843875) (lf 1022424880169648188) (lf 843875) (lf 843875)) (node (lf 3244363) (lf 8191093047033168429088) (lf 3244363) (lf 3244363))) (node (node (lf 50031738724379) (lf 138546787385372) (lf 50031738724379) (lf 50031738724379)) (node (lf 1432179320012849198) (lf 1135026961187029076) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 1958065) (lf 6936669403027247153164) (lf 1958065) (lf 1958065)) (node (lf 3506559) (lf 7231970454783723536440) (lf 3506559) (lf 3506559))) (node (node (lf 6715398561535624495238) (lf 15435874388) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832722061) (lf 1022424876948422668) (lf 14832722061) (lf 14832722061)) (node (lf 8121032761) (lf 7010609502809062080526) (lf 8121032761) (lf 8121032761)) (lf 94566926106668))) (node (node (node (lf 122887) (lf 119855693643860) (lf 122887) (lf 122887)) (node (lf 8781442908838841073806) (lf 8043618181331607306286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122610245066907) (lf 1044959918857977888) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 6125039690877872898070) (lf 3244321) (lf 3244321))) (node (node (lf 10403111059) (lf 786460) (lf 10403111059) (lf 10403111059)) (node (lf 8120639513) (lf 1135009369000886330) (lf 8120639513) (lf 8120639513)) (node (lf 1908841) (lf 1130531062570352702) (lf 1908841) (lf 1908841)) (node (lf 3539291) (lf 8117540257918819696672) (lf 3539291) (lf 3539291))) (node (node (lf 33537051025421) (lf 119858310889516) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819308705) (lf 981902373222563926) (lf 12819308705) (lf 12819308705)) (node (lf 2007219) (lf 6936714439023520940044) (lf 2007219) (lf 2007219)) (node (lf 102263507337244) (lf 8191237178713918963774) (lf 102263507337244) (lf 102263507337244))) (node (node (lf 11342766245) (lf 819296) (lf 11342766245) (lf 11342766245)) (node (lf 14430134467) (lf 1130507969604599822) (lf 14430134467) (lf 14430134467)) (node (lf 1024123) (lf 7010456383720266088468) (lf 1024123) (lf 1024123)) (lf 1144008872278605868))) (node (node (node (lf 1253509) (lf 1035945571099918422) (lf 1253509) (lf 1253509)) (node (lf 1466419) (lf 9371927869829187059758) (lf 1466419) (lf 1466419)) (node (lf 68725987057693) (lf 1130504672680280102) (lf 68725987057693) (lf 68725987057693)) (node (lf 3178801) (lf 8117423158830949711894) (lf 3178801) (lf 3178801))) (node (node (lf 10256777044238889312262) (lf 1135002771930857500) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124557991190806554) (lf 9372062984415078187066) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 811083) (lf 1044959922884509788) (lf 811083) (lf 811083)) (node (lf 3359083) (lf 7969822192339821985828) (lf 3359083) (lf 3359083))) (node (node (lf 85837127663781805736230924) (lf 102266795671606) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1035947767908565082) (lf 1613893) (lf 1613893)) (node (lf 8389566565) (lf 7969840193544191967244) (lf 8389566565) (lf 8389566565)) (lf 136348502523932)) (node (node (lf 11611234467) (lf 6862972516317008347180) (lf 11611234467) (lf 11611234467)) (node (lf 52232775721031) (lf 1022420479438716948) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089087) (lf 6789140490831622602772) (lf 2089087) (lf 2089087)) (lf 1135002772535476270))) (node (node (node (lf 11476885643) (lf 126452897726560) (lf 11476885643) (lf 11476885643)) (node (lf 4094107669) (lf 1144014369366589494) (lf 4094107669) (lf 4094107669)) (node (lf 139652943790294) (lf 1022424879364341808) (lf 139652943790294) (lf 139652943790294)) (node (lf 3277113) (lf 6936768489915630878746) (lf 3277113) (lf 3277113))) (node (node (lf 5972893717) (lf 139646433083420) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 138546787385422) (lf 68723570860077) (lf 68723570860077)) (node (lf 8389500973) (lf 6936642381429482881036) (lf 8389500973) (lf 8389500973)) (node (lf 3449251) (lf 7969822193439333613606) (lf 3449251) (lf 3449251))) (node (node (lf 6778363941) (lf 12483067962) (lf 6778363941) (lf 6778363941)) (node (lf 4899528773) (lf 1144050653250650212) (lf 4899528773) (lf 4899528773)) (node (lf 7986667575) (lf 8191029986742780477454) (lf 7986667575) (lf 7986667575)) (lf 1106020)) (node (node (lf 90673421238057828838834188) (lf 9371783753541599313964) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076798002144061571270) (lf 1022420479572934678) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162371) (lf 7969786154746709934100) (lf 3162371) (lf 3162371)) (lf 1116992772072472630))))) (node (node (node (node (node (lf 155659) (lf 1144014369970962486) (lf 155659) (lf 155659)) (node (lf 103915728511141) (lf 981879282807242796) (lf 103915728511141) (lf 103915728511141)) (node (lf 9076798001593970114710) (lf 1022435872735952918) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 7231952420594004721684) (lf 3482023) (lf 3482023))) (node (node (lf 80999653353768227677749252) (lf 139647037456480) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11363716799950966112276) (lf 1144014369366638646) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 6510338141) (lf 846777891659677752) (lf 6510338141) (lf 6510338141)) (node (lf 3473723) (lf 7010591495007622332442) (lf 3473723) (lf 3473723))) (node (node (lf 10805780631) (lf 136347495596060) (lf 10805780631) (lf 10805780631)) (node (lf 68723570745373) (lf 1144050653250650190) (lf 68723570745373) (lf 68723570745373)) (node (lf 8523735119) (lf 8191020978444014092300) (lf 8523735119) (lf 8523735119)) (node (lf 3391869) (lf 8117414160427787976742) (lf 3391869) (lf 3391869))) (node (node (lf 1368103) (lf 14362001486) (lf 1368103) (lf 1368103)) (node (lf 7047159881) (lf 1022395190134030348) (lf 7047159881) (lf 7047159881)) (node (lf 17114783975) (lf 7969687072256372719630) (lf 17114783975) (lf 17114783975)) (lf 16912449541))) (node (node (node (lf 7158066364012550996100) (lf 1135009369739460666) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 9298276000423524368428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1794139) (lf 1022408385615937568) (lf 1794139) (lf 1794139)) (node (lf 3326229) (lf 8560172037099036901396) (lf 3326229) (lf 3326229))) (node (node (lf 2214731789) (lf 1144050653720461432) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841239) (lf 1144014369366769718) (lf 105015642841239) (lf 105015642841239)) (node (lf 107598678076773038304280612) (lf 1130522266342981692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490133) (lf 8117360113933724549152) (lf 3490133) (lf 3490133))) (node (node (lf 119857170497674) (lf 139646433263644) (lf 119857170497674) (lf 119857170497674)) (node (lf 17114325175) (lf 139646433230932) (lf 17114325175) (lf 17114325175)) (node (lf 958515) (lf 6125039685380314759180) (lf 958515) (lf 958515)) (node (lf 100064484048903) (lf 8191210153817619808312) (lf 100064484048903) (lf 100064484048903))) (node (node (lf 1384489) (lf 14362083414) (lf 1384489) (lf 1384489)) (node (lf 120959836651660) (lf 1044959917515800588) (lf 120959836651660) (lf 120959836651660)) (node (lf 136905641238745) (lf 6124994653782087483412) (lf 136905641238745) (lf 136905641238745)) (lf 94566926254124))) (node (node (node (lf 1237127) (lf 8926298196) (lf 1237127) (lf 1237127)) (node (lf 26941189365777) (lf 9371783754641110941742) (lf 26941189365777) (lf 26941189365777)) (node (lf 9224362949183415074970) (lf 1130506871569350692) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260711) (lf 6936714444521079078934) (lf 3260711) (lf 3260711))) (node (node (lf 7748434236364146507923) (lf 17046683676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297257) (lf 963872581281824826) (lf 136901614297257) (lf 136901614297257)) (node (lf 13282196222757233557544) (lf 1044959921273897028) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3391845) (lf 6936723459416915230756) (lf 3391845) (lf 3391845))) (node (node (lf 51129505521685) (lf 139649520484396) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416589985) (lf 1135024762163822678) (lf 12416589985) (lf 12416589985)) (node (lf 2056419) (lf 8117315066942334484492) (lf 2056419) (lf 2056419)) (node (lf 117656804573212) (lf 8560280146579838173246) (lf 117656804573212) (lf 117656804573212))) (node (node (lf 12416524453) (lf 15435874404) (lf 12416524453) (lf 12416524453)) (node (lf 51132995625029) (lf 1022439170734014478) (lf 51132995625029) (lf 51132995625029)) (node (lf 2089211) (lf 6125039689778361270292) (lf 2089211) (lf 2089211)) (lf 95666437783598))) (node (node (node (lf 1812045835) (lf 119855693725786) (lf 1812045835) (lf 1812045835)) (node (lf 3959840787) (lf 9150620984139798331438) (lf 3959840787) (lf 3959840787)) (node (lf 53332690034775) (lf 1022424878693253158) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 6789122479731647971354) (lf 3375413) (lf 3375413))) (node (node (lf 963853893275631750) (lf 1135007169977434140) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 139646433132622) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056431) (lf 6493893502061884063756) (lf 2056431) (lf 2056431)) (node (lf 3285391) (lf 8117414159328276348964) (lf 3285391) (lf 3285391))) (node (node (lf 1319064) (lf 12214599734) (lf 1319064) (lf 1319064)) (node (lf 47834058006599) (lf 9372063002007264231514) (lf 47834058006599) (lf 47834058006599)) (node (lf 958549) (lf 8191345237617185357836) (lf 958549) (lf 958549)) (lf 11678031918)) (node (node (lf 11745452171) (lf 6863008545114027376684) (lf 11745452171) (lf 11745452171)) (node (lf 103367511432038389123694614) (lf 1022438071625023508) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1148555360443678942) (lf 8117306064141126238228) (lf 1148555360443678942) (lf 1148555360443678942)) (lf 100064484245558)))) (node (node (node (node (lf 1138821) (lf 102263507550266) (lf 1138821) (lf 1138821)) (node (lf 846773498580123812) (lf 9150548925446248644652) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53332287348809) (lf 1044959918186889238) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178761) (lf 8560117993903508357140) (lf 3178761) (lf 3178761))) (node (node (lf 11610988683) (lf 138546787418117) (lf 11610988683) (lf 11610988683)) (node (lf 31339772796951) (lf 9298122883533751631926) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510338081) (lf 1022425979412856888) (lf 6510338081) (lf 6510338081)) (node (lf 3350935) (lf 7969840201240773361690) (lf 3350935) (lf 3350935))) (node (node (lf 12416393365) (lf 1135024762163740700) (lf 12416393365) (lf 12416393365)) (node (lf 16980091053) (lf 1035945568885194836) (lf 16980091053) (lf 16980091053)) (node (lf 2089199) (lf 7010438364923710062604) (lf 2089199) (lf 2089199)) (node (lf 3506557) (lf 6936804530807277813808) (lf 3506557) (lf 3506557))) (node (node (lf 88858040197222780681601030) (lf 16643981390) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663171) (lf 1022405085738827788) (lf 1663171) (lf 1663171)) (node (lf 16577781943) (lf 8117288046444081840142) (lf 16577781943) (lf 16577781943)) (lf 17046757502))) (node (node (node (lf 303109) (lf 119855693643854) (lf 303109) (lf 303109)) (node (lf 97318524477583) (lf 8043600166933097791534) (lf 97318524477583) (lf 97318524477583)) (node (lf 104576584825608357357895706) (lf 1022421579755667488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277079) (lf 8191345242015231868948) (lf 3277079) (lf 3277079))) (node (node (lf 1543675923) (lf 11543085084) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 9298276005921082507318) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 108203214782563847118798886) (lf 1130512370872401982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 7969840204539308245024) (lf 3490135) (lf 3490135))) (node (node (lf 18143888236565) (lf 1135043453861691420) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866543) (lf 139646433263700) (lf 140200551866543) (lf 140200551866543)) (node (lf 811059) (lf 7010483400919983849484) (lf 811059) (lf 811059)) (node (lf 94566925828124) (lf 8191246182614638837816) (lf 94566925828124) (lf 94566925828124))) (node (node (lf 7046766631) (lf 138552827412566) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 1022408384407977998) (lf 1728595) (lf 1728595)) (node (lf 1121531563521933528) (lf 8117243013746342936596) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 1035922481221517356))) (node (node (node (lf 204817) (lf 138547391594580) (lf 204817) (lf 204817)) (node (lf 11879702701) (lf 1116988373153251374) (lf 11879702701) (lf 11879702701)) (node (lf 68725987057755) (lf 1022425978070679588) (lf 68725987057755) (lf 68725987057755)) (node (lf 3457325) (lf 8117315072439892623382) (lf 3457325) (lf 3457325))) (node (node (lf 83572884127876) (lf 94564442800156) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116994424628641944) (lf 102261293056058) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 136355080093864) (lf 1130525565549002822) (lf 136355080093864) (lf 136355080093864)) (node (lf 3539301) (lf 6936768495413189017636) (lf 3539301) (lf 3539301))) (node (node (lf 33537050976269) (lf 117659421818926) (lf 33537050976269) (lf 33537050976269)) (node (lf 104465954111648) (lf 1144031961552814166) (lf 104465954111648) (lf 104465954111648)) (node (lf 1859763) (lf 8117360102938608271372) (lf 1859763) (lf 1859763)) (node (lf 6442680327) (lf 8191345279398627213400) (lf 6442680327) (lf 6442680327))) (node (node (lf 15637881001) (lf 136354877866086) (lf 15637881001) (lf 15637881001)) (node (lf 48933972254741) (lf 1022401787740766228) (lf 48933972254741) (lf 48933972254741)) (node (lf 8389369917) (lf 7010483405318030360596) (lf 8389369917) (lf 8389369917)) (lf 981880385338818606))) (node (node (node (lf 9597722763) (lf 1135026961791287386) (lf 9597722763) (lf 9597722763)) (node (lf 12550824099) (lf 9372062977818008420398) (lf 12550824099) (lf 12550824099)) (node (lf 69825498701911) (lf 1130525563401519142) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522869) (lf 8117288053041151606810) (lf 3522869) (lf 3522869))) (node (node (lf 1253401) (lf 981886979388424220) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 1144031961552699470) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859755) (lf 8117206980551277395980) (lf 1859755) (lf 1859755)) (node (lf 3424627) (lf 8191246171619522560036) (lf 3424627) (lf 3424627))) (node (node (lf 11476967587) (lf 138550679928886) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 139646433263712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147495) (lf 6124985643284297842702) (lf 8121147495) (lf 8121147495)) (lf 12483338298)) (node (node (lf 1417261) (lf 9371765739143089799212) (lf 1417261) (lf 1417261)) (node (lf 135804653084887) (lf 1044959918052671508) (lf 135804653084887) (lf 135804653084887)) (node (lf 9408965512754617893054) (lf 7010510426915794632724) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 100062001020933)))) (node (node (node (node (lf 1204359) (lf 102263507648570) (lf 1204359) (lf 1204359)) (node (lf 846773498580074636) (lf 1035922479141093420) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103971162662587912732344344) (lf 1022413882771505178) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3293449) (lf 8117414150532183326740) (lf 3293449) (lf 3293449))) (node (node (lf 9961448974183116652550) (lf 1117019160351539302) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 34638307581975) (lf 9371927874227233570870) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288929) (lf 1044959920468590648) (lf 6510288929) (lf 6510288929)) (node (lf 3260743) (lf 8191327230915257237530) (lf 3260743) (lf 3260743))) (node (node (lf 14564139161) (lf 1144034160575987740) (lf 14564139161) (lf 14564139161)) (node (lf 69823216705591) (lf 119853210615892) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114718383) (lf 6125012663782550487052) (lf 17114718383) (lf 17114718383)) (node (lf 3408255) (lf 8117423173124600873008) (lf 3408255) (lf 3408255))) (node (node (lf 127005875314855) (lf 14630469716) (lf 127005875314855) (lf 127005875314855)) (node (lf 14698504331) (lf 1022418279878557708) (lf 14698504331) (lf 14698504331)) (node (lf 8121147449) (lf 8117360104038119899150) (lf 8121147449) (lf 8121147449)) (lf 819749699241558060))) (node (node (node (lf 1351813) (lf 139647037456462) (lf 1351813) (lf 1351813)) (node (lf 131403384938639) (lf 9297978763947629002798) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610379350219) (lf 1022438072430329888) (lf 122610379350219) (lf 122610379350219)) (node (lf 3440925) (lf 7010456384819777716246) (lf 3440925) (lf 3440925))) (node (node (lf 10403094675) (lf 639004) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 102261024473146) (lf 1515577) (lf 1515577)) (node (lf 9076870068535266394310) (lf 999903577525436478) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440987) (lf 8117423164328507850784) (lf 3440987) (lf 3440987))) (node (node (lf 15944730714125) (lf 100067101294636) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819341489) (lf 1144050653250650196) (lf 12819341489) (lf 12819341489)) (node (lf 2056437) (lf 8560009903114404757516) (lf 2056437) (lf 2056437)) (node (lf 100064484048924) (lf 8117450201319434911804) (lf 100064484048924) (lf 100064484048924))) (node (node (lf 3825606697) (lf 136354072559706) (lf 3825606697) (lf 3825606697)) (node (lf 5704933395) (lf 1022420479036063758) (lf 5704933395) (lf 5704933395)) (node (lf 1121531562716496056) (lf 6493947549655459119124) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1135001672419213317))) (node (node (node (lf 1106053) (lf 117656804655190) (lf 1106053) (lf 1106053)) (node (lf 11879686313) (lf 9298122879135705120814) (lf 11879686313) (lf 11879686313)) (node (lf 68725718605853) (lf 1022413883576811558) (lf 68725718605853) (lf 68725718605853)) (node (lf 3457327) (lf 8191183113528157863958) (lf 3457327) (lf 3457327))) (node (node (lf 10256632912558071889926) (lf 819750793317302300) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178124558541550665754) (lf 1116994970223149114) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 909411) (lf 1044959922616074328) (lf 909411) (lf 909411)) (node (lf 3457383) (lf 6936804524210208047140) (lf 3457383) (lf 3457383))) (node (node (lf 85837127537679366701088780) (lf 136351119769646) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13624729795) (lf 1035947767908532314) (lf 13624729795) (lf 13624729795)) (node (lf 8121131109) (lf 8117396131735627300876) (lf 8121131109) (lf 8121131109)) (lf 9060515868)) (node (node (lf 3154468899) (lf 139654620758136) (lf 3154468899) (lf 3154468899)) (node (lf 102762974726246480931749908) (lf 1022413882368851988) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139105000128700) (lf 8560009907512451268628) (lf 139105000128700) (lf 139105000128700)) (lf 1035923580867362862))) (node (node (node (lf 10403045515) (lf 6711672837) (lf 10403045515) (lf 10403045515)) (node (lf 4094058533) (lf 9297996782744185028662) (lf 4094058533) (lf 4094058533)) (node (lf 69825364451407) (lf 1130506872374657072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522871) (lf 7010510430214329516058) (lf 3522871) (lf 3522871))) (node (node (lf 5972893719) (lf 1144016568389681180) (lf 5972893719) (lf 5972893719)) (node (lf 4094124061) (lf 1144034160575987790) (lf 4094124061) (lf 4094124061)) (node (lf 1126030763894587562) (lf 6124985642184786214924) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 3252619) (lf 6936804525309719674918) (lf 3252619) (lf 3252619))) (node (node (lf 3020202019) (lf 117660227125306) (lf 3020202019) (lf 3020202019)) (node (lf 126457193447558) (lf 1117019159478976612) (lf 126457193447558) (lf 126457193447558)) (node (lf 8523800631) (lf 8117234003248553295886) (lf 8523800631) (lf 8523800631)) (lf 14630838362)) (node (node (lf 33538124849165) (lf 837764095133827116) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976631447) (lf 1022408384944848918) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599329) (lf 6789194534027151147028) (lf 8389599329) (lf 8389599329)) (lf 100064484425782)))) (node (node (node (node (lf 1597579) (lf 1035930177802911802) (lf 1597579) (lf 1597579)) (node (lf 26941189316623) (lf 1144008871808630828) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564376728) (lf 1022438072027676698) (lf 14564376728) (lf 14564376728)) (node (lf 3162383) (lf 8117423157731438084116) (lf 3162383) (lf 3162383))) (node (node (lf 11678113926) (lf 1144040758115811430) (lf 11678113926) (lf 11678113926)) (node (lf 105015777091735) (lf 1144014369366736950) (lf 105015777091735) (lf 105015777091735)) (node (lf 1892579) (lf 1130511271226540092) (lf 1892579) (lf 1892579)) (node (lf 3408207) (lf 7010510433512864399392) (lf 3408207) (lf 3408207))) (node (node (lf 50031738707987) (lf 139646433230876) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325111) (lf 1144034160575987796) (lf 12819325111) (lf 12819325111)) (node (lf 1908913) (lf 7010456379322219577356) (lf 1908913) (lf 1908913)) (node (lf 3539327) (lf 7969840217733447778360) (lf 3539327) (lf 3539327))) (node (node (lf 8486285992611741450374) (lf 16643981396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1810629) (lf 1022425976460066828) (lf 1810629) (lf 1810629)) (node (lf 8120901689) (lf 8117414147233648443406) (lf 8120901689) (lf 8120901689)) (lf 94563637493765))) (node (node (node (lf 188423) (lf 6443139077) (lf 188423) (lf 188423)) (node (lf 8781505959783715651726) (lf 837765194645454894) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122610245001371) (lf 1022408385884373028) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 6789122477532624715798) (lf 3277089) (lf 3277089))) (node (node (lf 12013723795) (lf 819228) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750265880) (lf 1144016568389845050) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66527500755045) (lf 1022425980218163268) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 8191327234213792120864) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069837) (lf 11543511084) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819243169) (lf 9298140915524447191126) (lf 12819243169) (lf 12819243169)) (node (lf 2056439) (lf 8191093036038052151308) (lf 2056439) (lf 2056439)) (node (lf 102263641554972) (lf 8191246185913173721150) (lf 102263641554972) (lf 102263641554972))) (node (node (lf 11879653543) (lf 15435874400) (lf 11879653543) (lf 11879653543)) (node (lf 14430134419) (lf 1022424877082640398) (lf 14430134419) (lf 14430134419)) (node (lf 1040507) (lf 7969687075554907602964) (lf 1040507) (lf 1040507)) (lf 1144008872412823596))) (node (node (node (lf 1384581) (lf 1117010364258517078) (lf 1384581) (lf 1384581)) (node (lf 450611) (lf 95664223289390) (lf 450611) (lf 450611)) (node (lf 68725718556701) (lf 1022420480646676518) (lf 68725718556701) (lf 68725718556701)) (node (lf 3211569) (lf 8191246163922941165590) (lf 3211569) (lf 3211569))) (node (node (lf 118207768879251) (lf 1144009971319816220) (lf 118207768879251) (lf 118207768879251)) (node (lf 105016045559987) (lf 9372080998813587701818) (lf 105016045559987) (lf 105016045559987)) (node (lf 811051) (lf 1044959923018727518) (lf 811051) (lf 811051)) (node (lf 3391851) (lf 8117396144929766834212) (lf 3391851) (lf 3391851))) (node (node (lf 1297054836503805968) (lf 12214452278) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 55531042054213) (lf 1144034160576069722) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389566549) (lf 8117414146134136815628) (lf 8389566549) (lf 8389566549)) (lf 138547391594524)) (node (node (lf 12550774955) (lf 783720899605282860) (lf 12550774955) (lf 12550774955)) (node (lf 52232775720983) (lf 1022421578950361108) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523604031) (lf 6936714443421567451156) (lf 8523604031) (lf 8523604031)) (lf 1135002772669693998))) (node (node (node (lf 13624369291) (lf 136348368306272) (lf 13624369291) (lf 13624369291)) (node (lf 3825508373) (lf 100062001266742) (lf 3825508373) (lf 3825508373)) (node (lf 14967062742) (lf 1022425978875985968) (lf 14967062742) (lf 14967062742)) (node (lf 3309881) (lf 7010555466210603302938) (lf 3309881) (lf 3309881))) (node (node (lf 3825475609) (lf 117653516222492) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860061) (lf 139646433230926) (lf 68723570860061) (lf 68723570860061)) (node (lf 1957999) (lf 7010429357724455305228) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 8117396146029278461990) (lf 3539321) (lf 3539321))) (node (node (lf 774711505958748292) (lf 126456320278586) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5973286983) (lf 1144052852273938532) (lf 5973286983) (lf 5973286983)) (node (lf 17114800375) (lf 5903651735997144842254) (lf 17114800375) (lf 17114800375)) (lf 15436128358)) (node (node (lf 97318390292621) (lf 981879282807193644) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191327264458147414166) (lf 1130506870629826582) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 8117360107336654782484) (lf 3195139) (lf 3195139)) (lf 1135007169977434117))))) (node (node (node (node (node (lf 286731) (lf 102259816349701) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 1116987273641623596) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1022438071759241238) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 7969822183543728963604) (lf 3514795) (lf 3514795))) (node (node (lf 9887580933094851559428) (lf 126452763508836) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11363716799950563344404) (lf 963870382258569270) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 53332690051105) (lf 1022420481854636088) (lf 53332690051105) (lf 53332690051105)) (node (lf 3506491) (lf 8117396139432208695322) (lf 3506491) (lf 3506491))) (node (node (lf 12416393367) (lf 138546787287068) (lf 12416393367) (lf 12416393367)) (node (lf 12685107373) (lf 1144052852273938510) (lf 12685107373) (lf 12685107373)) (node (lf 8523735087) (lf 8559955859918876213260) (lf 8523735087) (lf 8523735087)) (node (lf 3416479) (lf 8117423167627042734118) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 14630469710) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1022398488668962828) (lf 1663051) (lf 1663051)) (node (lf 17114783959) (lf 8117261024846317568014) (lf 17114783959) (lf 17114783959)) (lf 16912523388))) (node (node (node (lf 1089541) (lf 1144016568860000314) (lf 1089541) (lf 1089541)) (node (lf 91277957943849737030778894) (lf 9372062976718496792620) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398278171) (lf 1022413883174158368) (lf 51133398278171) (lf 51133398278171)) (node (lf 3162391) (lf 8117459186528457113620) (lf 3162391) (lf 3162391))) (node (node (lf 3288473613) (lf 1144050653854679160) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 9150620988537844842550) (lf 105015642742935) (lf 105015642742935)) (node (lf 107598678076771388835266596) (lf 1044959920737026108) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539285) (lf 7969822190140798730272) (lf 3539285) (lf 3539285))) (node (node (lf 119859250946194) (lf 1117019159478976540) (lf 119859250946194) (lf 119859250946194)) (node (lf 17114325167) (lf 126450683117652) (lf 17114325167) (lf 17114325167)) (node (lf 974931) (lf 6493974566855176880140) (lf 974931) (lf 974931)) (node (lf 1089564) (lf 7969876246530466807864) (lf 1089564) (lf 1089564))) (node (node (lf 2751782949) (lf 14362116182) (lf 2751782949) (lf 2751782949)) (node (lf 43435743043599) (lf 1022399588314824718) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641238713) (lf 6789077440436839301140) (lf 136905641238713) (lf 136905641238713)) (lf 94567060471852))) (node (node (node (lf 1368199) (lf 126452763508820) (lf 1368199) (lf 1368199)) (node (lf 11215841098488869093392) (lf 1135002771931119662) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956382669815962) (lf 1022421580024102948) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309863) (lf 7010501420816051503126) (lf 3309863) (lf 3309863))) (node (node (lf 5704491029) (lf 837764092583575580) (lf 5704491029) (lf 5704491029)) (node (lf 136901614297241) (lf 981886980059775034) (lf 136901614297241) (lf 136901614297241)) (node (lf 16712016103) (lf 1022435875957178438) (lf 16712016103) (lf 16712016103)) (node (lf 3424613) (lf 7010510435711887654948) (lf 3424613) (lf 3424613))) (node (node (lf 33537319477261) (lf 100067235512366) (lf 33537319477261) (lf 33537319477261)) (node (lf 104466222612656) (lf 1144031961552781398) (lf 104466222612656) (lf 104466222612656)) (node (lf 2056403) (lf 6936768482219049484300) (lf 2056403) (lf 2056403)) (node (lf 119855693643804) (lf 8560289153779092930622) (lf 119855693643804) (lf 119855693643804))) (node (node (lf 15637749925) (lf 16643981412) (lf 15637749925) (lf 15637749925)) (node (lf 46734814781461) (lf 1130525561790906382) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056411) (lf 6493974571253223391252) (lf 2056411) (lf 2056411)) (lf 95666572001326))) (node (node (node (lf 5033271307) (lf 119855827943514) (lf 5033271307) (lf 5033271307)) (node (lf 12550856883) (lf 9298194936729743179822) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034767) (lf 1022425978204897318) (lf 53332690034767) (lf 53332690034767)) (node (lf 3424565) (lf 6936696432321592819738) (lf 3424565) (lf 3424565))) (node (node (lf 7896026202252887867526) (lf 1144014369366392860) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 981902372551442510) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1958091) (lf 6936615359831718608908) (lf 1958091) (lf 1958091)) (node (lf 3482023) (lf 8117423166527531106340) (lf 3482023) (lf 3482023))) (node (node (lf 2617548835) (lf 12214632502) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 9372081016405773746266) (lf 56630687899719) (lf 56630687899719)) (node (lf 16980582645) (lf 8560280119092047478796) (lf 16980582645) (lf 16980582645)) (lf 11678048302)) (node (node (lf 12550758563) (lf 819749696624312364) (lf 12550758563) (lf 12550758563)) (node (lf 122610110882003) (lf 999880487781253140) (lf 122610110882003) (lf 122610110882003)) (node (lf 1148555360443678910) (lf 8191093040436098662420) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 100064484294710)))) (node (node (node (node (lf 1204357) (lf 981886979388424197) (lf 1204357) (lf 1204357)) (node (lf 792728653582860428) (lf 981879283209945132) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769431) (lf 1022405086678351898) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211529) (lf 7010609506107596963860) (lf 3211529) (lf 3211529))) (node (node (lf 94567463469188) (lf 138547391594596) (lf 94567463469188) (lf 94567463469188)) (node (lf 34638441930791) (lf 9371909859828724056118) (lf 34638441930791) (lf 34638441930791)) (node (lf 6510321753) (lf 1022435875017654328) (lf 6510321753) (lf 6510321753)) (node (lf 3547567) (lf 8117414153830718210074) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 119853210615836) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198956) (lf 1117010363385823316) (lf 138551150198956) (lf 138551150198956)) (node (lf 1958063) (lf 7969669056758351577100) (lf 1958063) (lf 1958063)) (node (lf 3539325) (lf 8117396151526836600880) (lf 3539325) (lf 3539325))) (node (node (lf 88859811084653856798556166) (lf 16912449614) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1794251) (lf 1022407284762116108) (lf 1794251) (lf 1794251)) (node (lf 16577650871) (lf 7010501416418004992014) (lf 16577650871) (lf 16577650871)) (lf 783720902088310828))) (node (node (node (lf 565253) (lf 9060483150) (lf 565253) (lf 565253)) (node (lf 105015240155279) (lf 819750796135940142) (lf 105015240155279) (lf 105015240155279)) (node (lf 104576584816600607743361050) (lf 1022424878290599968) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293463) (lf 8560280123490093989908) (lf 3293463) (lf 3293463))) (node (node (lf 1812111379) (lf 11677319196) (lf 1812111379) (lf 1812111379)) (node (lf 9076626847213796245654) (lf 9372062982216054931510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 108203214782563297027211302) (lf 972881979761164350) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277145) (lf 8117414157129253093408) (lf 3277145) (lf 3277145))) (node (node (lf 18143888236557) (lf 1144050653250650140) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 1135033558256894036) (lf 140200551833775) (lf 140200551833775)) (node (lf 679987) (lf 7969714092754625363980) (lf 679987) (lf 679987)) (node (lf 94567060045852) (lf 8117540271112959230008) (lf 94567060045852) (lf 94567060045852))) (node (node (lf 3288670245) (lf 139652339056726) (lf 3288670245) (lf 3288670245)) (node (lf 5839167571) (lf 1130494775464869902) (lf 5839167571) (lf 5839167571)) (node (lf 1121531563521933496) (lf 8191029990041315360788) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1035922481355735084))) (node (node (node (lf 335889) (lf 139646433132549) (lf 335889) (lf 335889)) (node (lf 11879702701) (lf 1135002771931168814) (lf 11879702701) (lf 11879702701)) (node (lf 53332555816989) (lf 1022435873675477028) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522861) (lf 8191102048734865047574) (lf 3522861) (lf 3522861))) (node (node (lf 10000416900) (lf 1035922479140667420) (lf 10000416900) (lf 10000416900)) (node (lf 1531963) (lf 1035930175722487866) (lf 1531963) (lf 1531963)) (node (lf 893027) (lf 1044959921408114758) (lf 893027) (lf 893027)) (node (lf 3359079) (lf 7010555471708161441828) (lf 3359079) (lf 3359079))) (node (node (lf 51129237020685) (lf 119858445107246) (lf 51129237020685) (lf 51129237020685)) (node (lf 103366442483872) (lf 9298276023513268551766) (lf 103366442483872) (lf 103366442483872)) (node (lf 1728691) (lf 6936804511016068513804) (lf 1728691) (lf 1728691)) (node (lf 9060483100) (lf 8560289170271767347292) (lf 9060483100) (lf 9060483100))) (node (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 1022405086275698708) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852565098911132447113276) (lf 7969714097152671875092) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 95666437881902))) (node (node (node (lf 10403029131) (lf 1135026961925505114) (lf 10403029131) (lf 10403029131)) (node (lf 12550824083) (lf 9372080992216517935150) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701903) (lf 1044959919260631078) (lf 69825498701903) (lf 69825498701903)) (node (lf 3408183) (lf 8191075029336124031002) (lf 3408183) (lf 3408183))) (node (node (lf 1677910037) (lf 102261024309276) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 119853210615886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056395) (lf 5682263784414951669772) (lf 2056395) (lf 2056395)) (node (lf 3473779) (lf 8191345250811324891172) (lf 3473779) (lf 3473779))) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 1135033558256894048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121147447) (lf 6936642382528994508814) (lf 8121147447) (lf 8121147447)) (lf 12483354682)) (node (node (lf 24741897609229) (lf 837764093925867564) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881943) (lf 1022401787874983958) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523849849) (lf 7231871355800711905300) (lf 8523849849) (lf 8523849849)) (lf 100064484393014)))) (node (node (node (node (lf 1335431) (lf 102263641866298) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1135001672419639340) (lf 1433647) (lf 1433647)) (node (lf 103972048106303450790821912) (lf 1022418280818081818) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326217) (lf 8191201126827155750932) (lf 3326217) (lf 3326217))) (node (node (lf 9961593089371192508422) (lf 1117019160485757030) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93696104730989123407855654) (lf 100062269800502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12986944728738600517664) (lf 1022421581634715708) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293511) (lf 8191345245313766752282) (lf 3293511) (lf 3293511))) (node (node (lf 7969822190145161576596) (lf 6711672860) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216705583) (lf 119853479051348) (lf 69823216705583) (lf 69823216705583)) (node (lf 1958121) (lf 6493947545257412608012) (lf 1958121) (lf 1958121)) (node (lf 3441023) (lf 8191210149419573297200) (lf 3441023) (lf 3441023))) (node (node (lf 127005875298467) (lf 786516) (lf 127005875298467) (lf 127005875298467)) (node (lf 1810635) (lf 1022420478901846028) (lf 1810635) (lf 1810635)) (node (lf 66528440164409) (lf 6936804512115580141582) (lf 66528440164409) (lf 66528440164409)) (lf 837764097616855084))) (node (node (node (lf 1613957) (lf 117656804573268) (lf 1613957) (lf 1613957)) (node (lf 7010555477762724118670) (lf 837765193437495342) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122610379350171) (lf 1022439171941974048) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 7969687076654419230742) (lf 3490077) (lf 3490077))) (node (node (lf 12013707411) (lf 688156) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 102261292908602) (lf 3825655849) (lf 3825655849)) (node (lf 9076870068535266394278) (lf 1022439173955239998) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473755) (lf 8191210140623480274976) (lf 3473755) (lf 3473755))) (node (node (lf 33537051025429) (lf 102266124582956) (lf 33537051025429) (lf 33537051025429)) (node (lf 12819341473) (lf 1144052852273938516) (lf 12819341473) (lf 12819341473)) (node (lf 2007267) (lf 6125057699778824273932) (lf 2007267) (lf 2007267)) (node (lf 100064618266652) (lf 8117540273311982485564) (lf 100064618266652) (lf 100064618266652))) (node (node (lf 7046832169) (lf 138553095848026) (lf 7046832169) (lf 7046832169)) (node (lf 6107619411) (lf 1130506870092955662) (lf 6107619411) (lf 6107619411)) (node (lf 1121530463204868280) (lf 6789095454835348815892) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1135001673023848492))) (node (node (node (lf 1253511) (lf 117656670470230) (lf 1253511) (lf 1253511)) (node (lf 1450157) (lf 981880382990008366) (lf 1450157) (lf 1450157)) (node (lf 68725987057749) (lf 1130500274633703462) (lf 68725987057749) (lf 68725987057749)) (node (lf 3506479) (lf 7010609507207108591638) (lf 3506479) (lf 3506479))) (node (node (lf 10256777027746147745798) (lf 95664222879772) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124558541550600218) (lf 1144016568390025274) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 909387) (lf 1022439175968505948) (lf 909387) (lf 909387)) (node (lf 3539303) (lf 7010591500505180471332) (lf 3539303) (lf 3539303))) (node (node (lf 85837127663781805736280084) (lf 138550143057966) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14161600707) (lf 1135026961187078234) (lf 14161600707) (lf 14161600707)) (node (lf 8121131093) (lf 8191183108030599725068) (lf 8121131093) (lf 8121131093)) (lf 126452897726492)) (node (node (lf 3959808043) (lf 139654889193596) (lf 3959808043) (lf 3959808043)) (node (lf 102762974726248130400518164) (lf 1022418280415428628) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104999932092) (lf 6125057704176870785044) (lf 139104999932092) (lf 139104999932092)) (lf 1116988374025961518))) (node (node (node (lf 11476787339) (lf 8926298208) (lf 11476787339) (lf 11476787339)) (node (lf 3422855189) (lf 9371783759039157452854) (lf 3422855189) (lf 3422855189)) (node (lf 69825364418639) (lf 1022421580829409328) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178809) (lf 7969741122048971030554) (lf 3178809) (lf 3178809))) (node (node (lf 2214797333) (lf 6443089948) (lf 2214797333) (lf 2214797333)) (node (lf 8389107771) (lf 6711672910) (lf 8389107771) (lf 8389107771)) (node (lf 8389501029) (lf 6493920523659648335884) (lf 8389501029) (lf 8389501029)) (node (lf 3408249) (lf 7010591501604692099110) (lf 3408249) (lf 3408249))) (node (node (lf 6778298403) (lf 119859250413626) (lf 6778298403) (lf 6778298403)) (node (lf 1035945575395639430) (lf 1135033558256894052) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798679) (lf 6124994650483552600078) (lf 7986798679) (lf 7986798679)) (lf 1106016)) (node (node (lf 59926403915789) (lf 9150422824656682041388) (lf 59926403915789) (lf 59926403915789)) (node (lf 135804653068487) (lf 1022413882503069718) (lf 135804653068487) (lf 135804653068487)) (node (lf 211114689265784) (lf 6936768486617095995412) (lf 211114689265784) (lf 211114689265784)) (lf 1035927978779656246)))) (node (node (node (node (lf 1335443) (lf 1035930177937129530) (lf 1335443) (lf 1335443)) (node (lf 34637904994319) (lf 9150620983040286703660) (lf 34637904994319) (lf 34637904994319)) (node (lf 136354006220952) (lf 1022439171539320858) (lf 136354006220952) (lf 136354006220952)) (node (lf 3244303) (lf 8191210134026410508308) (lf 3244303) (lf 3244303))) (node (node (lf 1140973581) (lf 1144040758250029158) (lf 1140973581) (lf 1140973581)) (node (lf 101717107859607) (lf 1035927976699265078) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859779) (lf 1022425979681292348) (lf 1859779) (lf 1859779)) (node (lf 3457359) (lf 7969741125347505913888) (lf 3457359) (lf 3457359))) (node (node (lf 120409073868947) (lf 126450683117596) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 6711672916) (lf 12819325103) (lf 12819325103)) (node (lf 15973810352) (lf 7969687071156861091852) (lf 15973810352) (lf 15973810352)) (node (lf 3178881) (lf 8117414170323392626744) (lf 3178881) (lf 3178881))) (node (node (lf 8486322021408760414342) (lf 16912449620) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613965) (lf 1022435872064864268) (lf 1613965) (lf 1613965)) (node (lf 66527500640313) (lf 8117423154432903200782) (lf 66527500640313) (lf 66527500640313)) (lf 94566926155820))) (node (node (node (lf 319495) (lf 8926265428) (lf 319495) (lf 319495)) (node (lf 8781505959783715618958) (lf 837765194913890350) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9224371956933029675210) (lf 1022413883442593828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522851) (lf 7010483406417541988374) (lf 3522851) (lf 3522851))) (node (node (lf 14161207443) (lf 15435874332) (lf 14161207443) (lf 14161207443)) (node (lf 12416639145) (lf 1116994970223018042) (lf 12416639145) (lf 12416639145)) (node (lf 66527500738633) (lf 1022435875822960708) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375457) (lf 8191345248612301635616) (lf 3375457) (lf 3375457))) (node (node (lf 51131384569883) (lf 11543543852) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685090993) (lf 9371927891819419615318) (lf 12685090993) (lf 12685090993)) (node (lf 2023651) (lf 6936723446222775697420) (lf 2023651) (lf 2023651)) (node (lf 8926117916) (lf 8117540274411494113342) (lf 8926117916) (lf 8926117916))) (node (node (lf 12416524455) (lf 16643981408) (lf 12416524455) (lf 12416524455)) (node (lf 14698569923) (lf 1022425976594284558) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 8117261028144852451348) (lf 1007707) (lf 1007707)) (lf 819750798618968110))) (node (node (node (lf 1384601) (lf 1117010364392734806) (lf 1384601) (lf 1384601)) (node (lf 483379) (lf 1135002771931267118) (lf 483379) (lf 483379)) (node (lf 16980353243) (lf 1130506871703568422) (lf 16980353243) (lf 16980353243)) (node (lf 3244337) (lf 8117540252421261557782) (lf 3244337) (lf 3244337))) (node (node (lf 118209782161559) (lf 100062001020956) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559963) (lf 6443139150) (lf 105016045559963) (lf 105016045559963)) (node (lf 614443) (lf 5460875833932270125068) (lf 614443) (lf 614443)) (node (lf 3441003) (lf 8191183121224739258404) (lf 3441003) (lf 3441003))) (node (node (lf 10625756950164750401552) (lf 12214501430) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 11953868501719538221060) (lf 9298194960918998990938) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1024117) (lf 7969849200743446724620) (lf 1024117) (lf 1024117)) (lf 138547525812252)) (node (node (lf 11611234443) (lf 9150368781461153497132) (lf 11611234443) (lf 11611234443)) (node (lf 48934106488855) (lf 1022424877485293588) (lf 48934106488855) (lf 48934106488855)) (node (lf 115457101795695841518534718) (lf 7010501419716539875348) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1144009971790233646))) (node (node (node (lf 7453250302387237781643) (lf 138547391594592) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4093943829) (lf 100062269702198) (lf 4093943829) (lf 4093943829)) (node (lf 139652943790294) (lf 1022435874480783408) (lf 139652943790294) (lf 139652943790294)) (node (lf 3359035) (lf 7969786158045244817434) (lf 3359035) (lf 3359035))) (node (node (lf 5972959257) (lf 119852807913500) (lf 5972959257) (lf 5972959257)) (node (lf 4094009373) (lf 126450683117646) (lf 4094009373) (lf 4094009373)) (node (lf 8523735143) (lf 7231790286609372577804) (lf 8523735143) (lf 8523735143)) (node (lf 3187075) (lf 8191183122324250886182) (lf 3187075) (lf 3187075))) (node (node (lf 92370051022980) (lf 136351925076026) (lf 92370051022980) (lf 92370051022980)) (node (lf 7047028807) (lf 9372063008604333998182) (lf 7047028807) (lf 7047028807)) (node (lf 16712130791) (lf 6125012664882062114830) (lf 16712130791) (lf 16712130791)) (lf 15436144742)) (node (node (lf 103915460059301) (lf 94564443078700) (lf 103915460059301) (lf 103915460059301)) (node (lf 9076798002144061571222) (lf 1022421579084578838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227907) (lf 8191147083631627206676) (lf 3227907) (lf 3227907)) (lf 1135007170581987382))))) (node (node (node (node (node (lf 286739) (lf 102263507501114) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 8043744281021662281772) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348821) (lf 1022439171270885398) (lf 53332287348821) (lf 53332287348821)) (node (lf 3547567) (lf 8117396136133673811988) (lf 3547567) (lf 3547567))) (node (node (lf 9887652990688889487364) (lf 126452897726564) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363716799950965997588) (lf 8486466144289054965814) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 6510338137) (lf 1022421581366280248) (lf 6510338137) (lf 6510338137)) (node (lf 3522875) (lf 8191183115727181119514) (lf 3522875) (lf 3522875))) (node (node (lf 14563877015) (lf 139646433132572) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 117654187327572) (lf 16980091067) (lf 16980091067)) (node (lf 7449731119) (lf 6124994649384040972300) (lf 7449731119) (lf 7449731119)) (node (lf 3441021) (lf 8191210143922015158310) (lf 3441021) (lf 3441021))) (node (node (lf 56628003266595) (lf 786510) (lf 56628003266595) (lf 56628003266595)) (node (lf 6107553867) (lf 1022399588180606988) (lf 6107553867) (lf 6107553867)) (node (lf 17114783927) (lf 6493974567954688507918) (lf 17114783927) (lf 17114783927)) (lf 16912539772))) (node (node (node (lf 106501) (lf 1144016568994218042) (lf 106501) (lf 106501)) (node (lf 97318524510375) (lf 9372080991117006307372) (lf 97318524510375) (lf 97318524510375)) (node (lf 104576584825608357357961290) (lf 1022418281220735008) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211543) (lf 8191246162823429537812) (lf 3211543) (lf 3211543))) (node (node (lf 3288604689) (lf 1144052852743716988) (lf 3288604689) (lf 3288604689)) (node (lf 7010591510958326464662) (lf 9298194941127789690934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731273252903) (lf 1130531062436134972) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 8117396142730743578656) (lf 3408215) (lf 3408215))) (node (node (lf 119859250946186) (lf 1135033558256893980) (lf 119859250946186) (lf 119859250946186)) (node (lf 105015911309487) (lf 136347495727188) (lf 105015911309487) (lf 105015911309487)) (node (lf 974899) (lf 6789122472035066576908) (lf 974899) (lf 974899)) (node (lf 1105948) (lf 8117450199120411656248) (lf 1105948) (lf 1105948))) (node (node (lf 3288670247) (lf 126458199326806) (lf 3288670247) (lf 3288670247)) (node (lf 52232104501263) (lf 1022405085873045518) (lf 52232104501263) (lf 52232104501263)) (node (lf 136905641107641) (lf 6936651393026784149524) (lf 136905641107641) (lf 136905641107641)) (lf 94564711235589))) (node (node (node (lf 1630343) (lf 126452897726548) (lf 1630343) (lf 1630343)) (node (lf 1369121227842846736) (lf 963865983540953134) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1810525) (lf 1130507971080994852) (lf 1810525) (lf 1810525)) (node (lf 3375405) (lf 8191093041535610290198) (lf 3375405) (lf 3375405))) (node (node (lf 83418980732527781374738436) (lf 94563637493788) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711622825) (lf 9298140900131284402234) (lf 16711622825) (lf 16711622825)) (node (lf 15638257833) (lf 1022438074980466758) (lf 15638257833) (lf 15638257833)) (node (lf 3457381) (lf 8191102056431446442020) (lf 3457381) (lf 3457381))) (node (node (lf 51129505521677) (lf 102266258800686) (lf 51129505521677) (lf 51129505521677)) (node (lf 104466222612640) (lf 1035945568885309526) (lf 104466222612640) (lf 104466222612640)) (node (lf 2056371) (lf 7010555458514021908492) (lf 2056371) (lf 2056371)) (node (lf 6442680325) (lf 8117540277710028996676) (lf 6442680325) (lf 6442680325))) (node (node (lf 12416589993) (lf 16912449636) (lf 12416589993) (lf 12416589993)) (node (lf 51133264076869) (lf 1044959917650018318) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056379) (lf 6789122476433113088020) (lf 2056379) (lf 2056379)) (lf 963865986829303854))) (node (node (node (lf 1812062219) (lf 1035947770123173978) (lf 1812062219) (lf 1812062219)) (node (lf 12282388643) (lf 9371981913024715604014) (lf 12282388643) (lf 12282388643)) (node (lf 69825498701915) (lf 1022435873809694758) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473717) (lf 7010483408616565243930) (lf 3473717) (lf 3473717))) (node (node (lf 963870386017198214) (lf 102260219002908) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029082) (lf 117654187327566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1958059) (lf 7010402336126691033100) (lf 1958059) (lf 1958059)) (node (lf 3359091) (lf 8191210142822503530532) (lf 3359091) (lf 3359091))) (node (node (lf 87650737709102135901454371) (lf 126456051843126) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630687948871) (lf 126450683117664) (lf 56630687948871) (lf 56630687948871)) (node (lf 16913465589) (lf 5903624714399380570126) (lf 16913465589) (lf 16913465589)) (lf 12214902838)) (node (node (lf 12550758539) (lf 9150404810258172526636) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748119) (lf 1022439171136667668) (lf 119311441748119) (lf 119311441748119)) (node (lf 1148555360443547838) (lf 6789149498030877360148) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 981884783251111990)))) (node (node (node (node (lf 1335429) (lf 981886982274367546) (lf 1335429) (lf 1335429)) (node (lf 846773498580123788) (lf 9371927868729675431980) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287332425) (lf 1022407285701640218) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227913) (lf 7231970434992514236436) (lf 3227913) (lf 3227913))) (node (node (lf 1171471) (lf 139646903238756) (lf 1171471) (lf 1171471)) (node (lf 34638441930775) (lf 981884780768084022) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332555800609) (lf 1022438074040942648) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260741) (lf 8191201130125690634266) (lf 3260741) (lf 3260741))) (node (node (lf 12416458905) (lf 119853479051292) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 1135024762163740756) (lf 1564735) (lf 1564735)) (node (lf 17114718439) (lf 8117243009348296425484) (lf 17114718439) (lf 17114718439)) (node (lf 3359103) (lf 8191183127821809025072) (lf 3359103) (lf 3359103))) (node (node (lf 88859811120682653817520134) (lf 17046683726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663115) (lf 1022408384273760268) (lf 1663115) (lf 1663115)) (node (lf 2039929) (lf 8117315068041846112270) (lf 2039929) (lf 2039929)) (lf 783720902222528556))) (node (node (node (lf 1155205) (lf 8926298190) (lf 1155205) (lf 1155205)) (node (lf 105015105904807) (lf 8486322024702932336686) (lf 105015105904807) (lf 105015105904807)) (node (lf 104576584825607806998102042) (lf 1022425977802244128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326231) (lf 6125012669280108625942) (lf 3326231) (lf 3326231))) (node (node (lf 1812127763) (lf 12214255644) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 9372080996614564446262) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 128108608413863) (lf 1022435875420307518) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359067) (lf 8191201133424225517600) (lf 3359067) (lf 3359067))) (node (node (lf 33537319477275) (lf 1144052852273938460) (lf 33537319477275) (lf 33537319477275)) (node (lf 1144019321196298414) (lf 1144040757645852756) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 111830139851395718072385586) (lf 8117288045344570212364) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 95666437472284) (lf 8117423179721670639676) (lf 95666437472284) (lf 95666437472284))) (node (node (lf 3825541157) (lf 14630518874) (lf 3825541157) (lf 3825541157)) (node (lf 6107603027) (lf 1022413881966198798) (lf 6107603027) (lf 6107603027)) (node (lf 1121531563521802424) (lf 5903651739295679725588) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1116987274514333740))) (node (node (node (lf 598033) (lf 139646903238740) (lf 598033) (lf 598033)) (node (lf 1450159) (lf 1144009971320127534) (lf 1450159) (lf 1450159)) (node (lf 68725718605909) (lf 1022438072698765348) (lf 68725718605909) (lf 68725718605909)) (node (lf 3408175) (lf 6936804516513626652694) (lf 3408175) (lf 3408175))) (node (node (lf 10201768068) (lf 1116987273641295900) (lf 10201768068) (lf 10201768068)) (node (lf 34638710399003) (lf 1135009369001033786) (lf 34638710399003) (lf 34638710399003)) (node (lf 893003) (lf 1022438076188426328) (lf 893003) (lf 893003)) (node (lf 3408231) (lf 8117360116132747804708) (lf 3408231) (lf 3408231))) (node (node (lf 51131384569877) (lf 11677728814) (lf 51131384569877) (lf 51131384569877)) (node (lf 4765294659) (lf 9372081014206750490710) (lf 4765294659) (lf 4765294659)) (node (lf 9224480056518695862450) (lf 7010591487311040937996) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 6711115781)) (node (node (lf 3154485291) (lf 139653412798566) (lf 3154485291) (lf 3154485291)) (node (lf 102762089264516544363790356) (lf 1022407285298987028) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664395965) (lf 8117288049742616723476) (lf 139104664395965) (lf 139104664395965)) (lf 95666572099630))) (node (node (node (lf 11476770955) (lf 1144034161046044762) (lf 11476770955) (lf 11476770955)) (node (lf 837769598262853778) (lf 837769592691966006) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424567) (lf 6936714446720102334490) (lf 3424567) (lf 3424567))) (node (node (lf 2214797335) (lf 102261292744732) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 1035947767908483150) (lf 1548349) (lf 1548349)) (node (lf 2056363) (lf 5903624713299868942348) (lf 2056363) (lf 2056363)) (node (lf 3506547) (lf 7010555472807673069606) (lf 3506547) (lf 3506547))) (node (node (lf 11476983971) (lf 12482887738) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1144040757645852768) (lf 127008023044291) (lf 127008023044291)) (node (lf 8523800679) (lf 7010429358823966933006) (lf 8523800679) (lf 8523800679)) (lf 1105998)) (node (node (lf 26941055082509) (lf 7896044227642150830124) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 1022405086409916438) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523849825) (lf 8117315071340380995604) (lf 8523849825) (lf 8523849825)) (lf 100062001020935)))) (node (node (node (node (lf 1204363) (lf 102261292744709) (lf 1204363) (lf 1204363)) (node (lf 26941189349391) (lf 1144008871808598060) (lf 26941189349391) (lf 26941189349391)) (node (lf 136903762043033) (lf 1022420479841370138) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195149) (lf 8560136008302017871892) (lf 3195149) (lf 3195149))) (node (node (lf 95667109314694) (lf 1135033558861054054) (lf 95667109314694) (lf 95667109314694)) (node (lf 93696104730988573316399126) (lf 1035927976699232310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 827491) (lf 1130507972691607612) (lf 827491) (lf 827491)) (node (lf 3342663) (lf 6125057710773940551712) (lf 3342663) (lf 3342663))) (node (node (lf 1269787) (lf 126450683084828) (lf 1269787) (lf 1269787)) (node (lf 69823216672815) (lf 1035947767908483156) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040927409) (lf 6789095450437302304780) (lf 16040927409) (lf 16040927409)) (node (lf 3473791) (lf 7010609525898806263864) (lf 3473791) (lf 3473791))) (node (node (lf 127005875364007) (lf 819284) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663117) (lf 1022421578413490188) (lf 1663117) (lf 1663117)) (node (lf 8121032793) (lf 8117396132835138928654) (lf 8121032793) (lf 8121032793)) (lf 837764097751072812))) (node (node (node (lf 1105927) (lf 119852807913477) (lf 1105927) (lf 1105927)) (node (lf 8781505959783715651750) (lf 837765193840148526) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510733373595) (lf 1130525562998865952) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211553) (lf 8117261029244364079126) (lf 3211553) (lf 3211553))) (node (node (lf 14161191059) (lf 14630469660) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 1116994970222968890) (lf 8120639543) (lf 8120639543)) (node (lf 9076870067985174806694) (lf 1044959920871243838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490139) (lf 7305793446681575456800) (lf 3490139) (lf 3490139))) (node (node (lf 51129237069845) (lf 11543412780) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819308721) (lf 981902372954128470) (lf 12819308721) (lf 12819308721)) (node (lf 2007251) (lf 6789140486433576091660) (lf 2007251) (lf 2007251)) (node (lf 102258473926661) (lf 8191345264005464424508) (lf 102258473926661) (lf 102258473926661))) (node (node (lf 7046897705) (lf 139652607492186) (lf 7046897705) (lf 7046897705)) (node (lf 14698602707) (lf 1022421578547707918) (lf 14698602707) (lf 14698602707)) (node (lf 2056315) (lf 6936669407425293664276) (lf 2056315) (lf 2056315)) (lf 1135001673158066220))) (node (node (node (lf 1384583) (lf 117656804687958) (lf 1384583) (lf 1384583)) (node (lf 1450153) (lf 9298140893534214635566) (lf 1450153) (lf 1450153)) (node (lf 53332555767837) (lf 1022418281623388198) (lf 53332555767837) (lf 53332555767837)) (node (lf 3522863) (lf 8117414151631694954518) (lf 3522863) (lf 3522863))) (node (node (lf 84023517546404981246148614) (lf 1116988373152940060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178115550791936065562) (lf 9298276008120105762874) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 909355) (lf 1130525567025397852) (lf 909355) (lf 909355)) (node (lf 3309929) (lf 7231952429390097743908) (lf 3309929) (lf 3309929))) (node (node (lf 85837127663780156267462668) (lf 139649654702126) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8338874188302428700867) (lf 1144034160576036954) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 991349) (lf 7010609501709550452748) (lf 991349) (lf 991349)) (lf 136348368306204)) (node (node (lf 11745468587) (lf 6715398563727063498796) (lf 11745468587) (lf 11745468587)) (node (lf 1761367) (lf 846758100450377748) (lf 1761367) (lf 1761367)) (node (lf 1139548161054572732) (lf 6493992585651732906004) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1116988374160179246))) (node (node (node (lf 13624270987) (lf 126452763508832) (lf 13624270987) (lf 13624270987)) (node (lf 4094107685) (lf 1135007169977630774) (lf 4094107685) (lf 4094107685)) (node (lf 140202699612375) (lf 1130507971886301232) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227961) (lf 8117315074638915878938) (lf 3227961) (lf 3227961))) (node (node (lf 3825410069) (lf 136347495546908) (lf 3825410069) (lf 3825410069)) (node (lf 33539064438813) (lf 126450683084878) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693613) (lf 6789068428839538032652) (lf 7315693613) (lf 7315693613)) (node (lf 3424633) (lf 7231952430489609371686) (lf 3424633) (lf 3424633))) (node (node (lf 6778331173) (lf 12483035194) (lf 6778331173) (lf 6778331173)) (node (lf 126458200121478) (lf 1144040757645852772) (lf 126458200121478) (lf 126458200121478)) (node (lf 7986798647) (lf 7305586271203111387150) (lf 7986798647) (lf 7986798647)) (lf 1089636)) (node (node (lf 90673421238059478307651620) (lf 9297996777246626889772) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609976533143) (lf 1022418280549646358) (lf 122609976533143) (lf 122609976533143)) (node (lf 211114555015264) (lf 7010555462912068419604) (lf 211114555015264) (lf 211114555015264)) (lf 1035927978913873974)))) (node (node (node (node (lf 1597587) (lf 1116994971095728186) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 9298194935630231552044) (lf 61026184060943) (lf 61026184060943)) (node (lf 136354006220952) (lf 1044959918455324698) (lf 136354006220952) (lf 136354006220952)) (node (lf 3195157) (lf 7305793440084505690132) (lf 3195157) (lf 3195157))) (node (node (lf 2214731791) (lf 1135043454465704056) (lf 2214731791) (lf 2214731791)) (node (lf 135802102669479) (lf 1116992771199893558) (lf 135802102669479) (lf 135802102669479)) (node (lf 1859747) (lf 1130512370738184252) (lf 1859747) (lf 1859747)) (node (lf 3375445) (lf 8117315077937450762272) (lf 3375445) (lf 3375445))) (node (node (lf 120409073868939) (lf 136347495727132) (lf 120409073868939) (lf 120409073868939)) (node (lf 17114325179) (lf 126450683084884) (lf 17114325179) (lf 17114325179)) (node (lf 974965) (lf 8117261023746805940236) (lf 974965) (lf 974965)) (node (lf 3244417) (lf 8560136028093227171896) (lf 3244417) (lf 3244417))) (node (node (lf 8486322024707362447494) (lf 17046683732) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1810573) (lf 1022438071088152588) (lf 1810573) (lf 1810573)) (node (lf 113643491687329514818043960) (lf 5903633724897170210836) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 981879282806915077))) (node (node (node (lf 581639) (lf 9060483156) (lf 581639) (lf 581639)) (node (lf 8781505959233624260750) (lf 9150422825756193669166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 1022418281489170468) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211559) (lf 7969714098252183502870) (lf 3211559) (lf 3211559))) (node (node (lf 12013756563) (lf 16643981340) (lf 12013756563) (lf 12013756563)) (node (lf 12416639129) (lf 1135009369000935482) (lf 12416639129) (lf 12416639129)) (node (lf 66527500738601) (lf 1022438074846249028) (lf 66527500738601) (lf 66527500738601)) (node (lf 3514795) (lf 8560280130087163756576) (lf 3514795) (lf 3514795))) (node (node (lf 18143888187405) (lf 136350985551916) (lf 18143888187405) (lf 18143888187405)) (node (lf 12685090977) (lf 117654455844950) (lf 12685090977) (lf 12685090977)) (node (lf 2023635) (lf 7010510422517748121612) (lf 2023635) (lf 2023635)) (node (lf 5637373957) (lf 8191327250706466537534) (lf 5637373957) (lf 5637373957))) (node (node (lf 15637749927) (lf 16912449632) (lf 15637749927) (lf 15637749927)) (node (lf 14698569875) (lf 1022435872199081998) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 8191048004439824875540) (lf 1007675) (lf 1007675)) (lf 837765197128482862))) (node (node (node (lf 92369178378372) (lf 119855827910746) (lf 92369178378372) (lf 92369178378372)) (node (lf 417827) (lf 1144009971320225838) (lf 417827) (lf 417827)) (node (lf 16913244378) (lf 1022421580158320678) (lf 16913244378) (lf 16913244378)) (node (lf 3260721) (lf 6125039693076896153626) (lf 3260721) (lf 3260721))) (node (node (lf 118209782145171) (lf 100062269456412) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399648923) (lf 6711574606) (lf 103916399648923) (lf 103916399648923)) (node (lf 109412288176133264657432618) (lf 5903597691702104670220) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3457387) (lf 7010609514903689986084) (lf 3457387) (lf 3457387))) (node (node (lf 1297089471455625232) (lf 117659958689846) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13222035588) (lf 9371981937213971415130) (lf 13222035588) (lf 13222035588)) (node (lf 7852564565) (lf 8117423153333391573004) (lf 7852564565) (lf 7852564565)) (lf 139646903238684)) (node (node (lf 11745452195) (lf 9297942734051098345516) (lf 11745452195) (lf 11745452195)) (node (lf 52232641372183) (lf 1022425976996937748) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310257855) (lf 7231862348601457147924) (lf 140204310257855) (lf 140204310257855)) (lf 1144009971924451374))) (node (node (node (lf 1155085) (lf 138547525812320) (lf 1155085) (lf 1155085)) (node (lf 7852040213) (lf 1035927976699134006) (lf 7852040213) (lf 7852040213)) (node (lf 17047478490) (lf 1022438073504071728) (lf 17047478490) (lf 17047478490)) (node (lf 3391803) (lf 8117360110635189665818) (lf 3391803) (lf 3391803))) (node (node (lf 5973155865) (lf 6443139100) (lf 5973155865) (lf 5973155865)) (node (lf 8389107757) (lf 139646433263694) (lf 8389107757) (lf 8389107757)) (node (lf 7449927759) (lf 7969660049559096819724) (lf 7449927759) (lf 7449927759)) (node (lf 3219847) (lf 8560118003799113007142) (lf 3219847) (lf 3219847))) (node (node (lf 94569074278532) (lf 138550948364346) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286981) (lf 9372081023002843512934) (lf 5973286981) (lf 5973286981)) (node (lf 16712130775) (lf 6936669404126758780942) (lf 16712130775) (lf 16712130775)) (lf 16644087928)) (node (node (lf 95119232770189) (lf 1144008871808450604) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076770979996205891734) (lf 1022424877619511318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326211) (lf 6936804515414115024916) (lf 3326211) (lf 3326211)) (lf 1135007170716205110))))))
set_option maxRecDepth 524288 in
private def p24612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x171441187db042e01a410f805f0b8a170c20b861b08f22f1230dc5c50b86086c23c8c80843f14ec29985af043e2ba2152c2ad065d087e20b805e842f17142e185450a76067c152819b004211fc1b98095812a100c57440958b8a170c2a2853b08fe0dcc2018ccb135627341b3898c80d314ec29985af09c613bc2a385b70b86171441187db18b231545d681b3043e085c03480950b862dc42e28b6508ca2c12034c4970b8a16dc0348b5516ba15bc25586d10df21c542ee846d15e101a62db858f00d22db4233809598d6017c2e285c3082e11e2034c0a10072125c2b784ab0d9e1b4438286f90db61c542ee847308ce17dc38e87210dfa1b8c30d865f012a09240348fbe8fb7125c0218041008a21b4454889904720ab427e856f0fb61ffc43f818908ce404c2554bb98a7614cc2d7882309de138c63b834b0222017c020804504762ee4630821b0fb5208e187882300be04441a54c4398863dc4411c30f0b86151c29d85c700860114454882305620c4c3ff4c438f4a138c65384c50992403427782c90582310c7b88f910082005444c87ff047205f43ed820b03120cc46304c438302017c2e388230f6e0bc40bc8c430662311a5a7c6f90cdd1bae37c86eb0a5d2cee37e861a95d317142e18ae916ca2c142378b4e95d340545748b3aa02b11c423a8af0a02315bc27e83ff20220ff2809cfc10bb9404623083610bba3f042544cab9fd21a0a653c51b0f491aa61888aae87c315d41f086a90951185e37f86169937044402f47a5a01a150c29d84e30b8e14cc28e85ad2022071c3d28c9b00be3e440238823096a226419e825520260bc43db4c9b8a6614ec2d685c710420cf412a8c9b05e21ed23d2c5330a7616b42e387a500660cf41608255049e0cdc64d82f519561e540bc8c46993700cc01a8ca71886128464d4cab8b8e32ac17a87bf062e1f82655c5c30b8e1ee417c88248f4b14cc29d85ad038e40442e1854309c6171c02f8f91002a011c25a833d058209541278337202a405c8098cab0f4a32e6401882706221f7a3d2c5c70bde205417c87a4995732e463084a71955405e40e889d0fee1eb40bc82f506263b7a80ac1c704aa05ea809cca718ba129c64f50118a7614cc2d581130b59403e28d834c9673119c59c500d938e170c4e485ef13712196432886300bd402e12e84d0a0131a7c1e85007975a315410e8c60a00b31dc630821b1771400e19e851c9123223c448805ea0030cf42d64fff8226017a7fec24f0695049e2e285c7024b04940934ffb8b8a117a092c01702492ba62398ae89ff3095c02f4ff7849a3fce286823a885f0b547f9842e9feb0ac415480b9020a038a1dfcfe3088613cc1df83bd03ba07640114fc78b86144c7e34ff38d0e1a3435c4ff18b86160c28785e49fb33f642f24fef8d1a1a1a7f6c24b046d3fae3388fe98dca1b4a7dac4df1f6a1a0a7d8c5bf06263ec27f3cf690e013f7e2e38fde9fcb19fc2794fb789323eda7f1c4e90a92110a7f0c36709513f7e17285390ba53f762e3826506360bb235bc6b10db61ada7edc5c70ba918ee31d86118c22014233bc6f30ced19ee35d867a8803171c28584009fb3150417246df8dbe137a381c50b0bc5180630087029faf171c0f0831d05d13f560f084f28d5f1c443574fd38b8e079c08f82ea9fa3142c2f44fcf817203a27e6c30708bd100618f85e887f7100429f83fa9f9712642564fc98b0a178a7e3c32b0bc90cb619685e48db3126c24f819a8d6f109c29484de8c13182436c84de8c0b181435b4fc58e0a1ac27b3cf670d613f0e00f81229f833ef438a467f893a127c011465783c208ea327c49909be1b6c300864f0d9e1c4c11284ad074e1772301c4990cfe1a0c30086030c9e1b3c36f8225095a0e9426f46078c0e195a7dfc4f709bd3ef637c86d09f7707541114fb989ce138c18382e49eab3d5426f4fb786ce12b2354c6d30dca1aa27dac6e50dbd3ece12a820a9f6309841684faf83aa098416c4fad820e03827d5c3ad07c13ea635787110e01194e37286529f4f0664288819c9f4b01140cc85111efd3e8e15d80510cf2184637186109f4300cc0dc816902f93e7e02281bb04520662046c02f040e02327cec61f0dfe18da7cdc0b7016a153a7ccc50d011a01c40f184f2819f00c406743eb87ca0fac2a74f978062042c02f44b1893612c42794353808e0d4c1b84f95808a075c0ec819a9f2708bc171816f03d13e4602281bd00bd032605980c89f1f02cc08580c89f1b075c1fac38d09e50fc61fa83f10a9d3e2e023805e9f1308247c14f8784163e0a7c2c2dd02413e0e017808c9f031c143674f7b808a3dea7bfc1b9008a05a40ce4f7d84523de27bdc19d001e017a7bcc0450376067a7bbc5c30af63dca7bac5b90cfa1a1430486050e021adc214842b0a42133c2e64f738a260c942f24f71858e0b2402f4f6f8ab616ec2b883ad09a313442e687010c1219f437382d109b614ba268c4cd09a214bc1688f6d8dd61be43404f6b816203327b4c7110cf93d9e30087129e9f3d3c2224f658616083a7abc4970ac213dc7ab4f638b1a153a7b0c5c5071a110a2ebc5c1071a175c29b84429ebf0bf40bc80c51bb53d763898f5b8e0a19fa7acc25d05a13d5e0bc84a49eab1c1436d4f5384c20b5a7a8c5bd075e113c213435186a20d7a387c7110e1d3d3e1de83bf0045) (q (ReplayFast.packedGroup 6 0xb4433e87110e3a1f0a438c179061e0c8c42f85ef0b72204c438825d0cfa1c4438e883c90bf223c0bc887e895b0f0c25685d90c4a0c3c337c3c3005e00cc12a820d09e219ba3f6c5ef0f9919be33787768f5717bc43b46c78a6e0f9c2d7466f89ea15742dc866f0e021c4433e85ef10e119be2dc802f006a217a256c30f0b7215741c283230fc21fcc3de8af709ea19f438887010fda17321c2c88f0f72095452b838511350f0e029805b001e01645fd8199188600cc0178c370cde2fa43b383c305fe00c4019878d0f721eac18b81891d8a09f46f543c380a6016c0078199095a1e24029805b001e0664018802f00660f0c3e88885062e06247628f011a7e37ac0f7827b1dde0cf477a43c38ae613e4029805b001e066402c800d001605e404b80e107860c5c3b143c384b615740198edf1d8a3634722829105023b541e1833d04363b321e1c4970b72199c33586e50d1a1b1c38686f1094a173429783c30f8512b62dc8031005e00cc3c687b90f521eac28283170ae6157427a81891d8a34fc6f584ad0b9a0534395466f80a6016c007805917f600cc0178c370ece19bc17f83010e5519be33787768ef717bc43a466f80b6003c029805917f600cc0178c370332310c3b081790cdd1c762ac84f5092e16e436086630e02129414283cd0b9919be018802f00661d8c3bd81891d86375469a83351d2e04fc39244ad84b6125c38487070dca1be4369866f095a12ac14a83610972128413d871c9887126c5754c3784aa076c1064bfb8b020b04132831b0f4a0aac36c819b098a14242d984b307de106a5f4c57b0f452f1624b86c10c8e128c0fb84b91773090428e4bb59da6390c1488ec2975b199c325c6e50c952d961c38f50967b04cc6064b059cc237140998d2495f714042bb81890c051fb639984590fd92bde0ea8f5895db397c69181331b852bae262857d0b6d2ba652b818315cb09041114a57898a220e284851c90ff13d424b855d0b721f7441281d504ba0b4433e87110d82198c380887d894a0a142e683cd109d1a76372869c90e321c412e881290e3204c3e681d505a121b64188d2902663992418c12b027e34621c2c4f5092e15742dc802f006a209441887dd03aa0974168838510d719f4388870110bf1734419c447074520c641287dd03aa097416885011f6920b65ed8b97027e30aa411c5bf03aa0c44168481d8502205636386e50ccd1fde01780330fe309340eb820c8fb7194c34147d39eda14ba3e7c17918811f1e0d28c6c8c9f014432780888f4b0b0418d82a88f47142c2f2471d806200d46f68e1f094e388a374c7110cfa0b4236dc02f00661474273820c8d6f00cc01a8ec11dfe128477b45b78a1212d2277c50d09db093c28e44e3858216042d6406980d200bc01980350f4a131425c900d0b8a170c2db84ef09da138c2e3851b041a0e8c22386b70b86189427a86da8d6f125c43588a71042225c3da887d106207442b784fd09ee119c1c386b70e0a1a6c3678713075212ac2ee808f0442060c11c87d88db7156424b85b705fe05e42e6853309451b4637286c68c4b1ee42f787a2895313f4254460f8de6183c02845338d8a1be43834365820a017a114c22903350b16162805e86c71bf4312421f8e0a1ba42974069a01a01a43d284c5099214ec27785c70a66146c10f85af0db60054160817d06c60cc410586d105ea0bfc3cb436389c6011427780410472171c1b1881d0fa61fdc188900486c7138c02284ef008208e42e18363008a01042e1900703120d92368c545008614ec02383ff09c6011427780410472328c5da8c5d18e6327c3688bfa8db714ec2998f710b5d1b4610d83dd0f8d187e37f861e8d630bd44fc464f8c2e183230dc63902c1087e2d4851b098a132425c821e86cb1fc42f78802843f156427a84970b8a170c2db85470a8a14ec27784e30b8e087c0218041008a011c02a82ad0472106c201846106ca217c2f7887086cb0d8c1b2888310f220b440a87f1062a14142b7838703aa06243274365889617bc44e8803104e20cc28081890aee07541c384ab1f021ada1b1c7df0bde1f3a145c0ab01a9087e2e285c30b1e017c07584170222041c086847906ee087c6488c81186e30245f48ccb06c60d2c1a6830f05150d8e1b185ef167a2d7c1b38af286c72d4c5768367166d0a2e17780290076029c0d9821f0b8a170c23c85b70b8e186c358828b15ba2b9c57b8ab3089e3dbc1b282611f450a2e014828b160e2b0c5a0844f075e15bc805428b80760d9c1b18acd163e3e8c227828b1edd1ac657d8b4506ce2dba30dc5c50896117c66b421f8b86087c231c61b08c611942338aea8c37186c57d846f1689186e238847315cd087e2e285c3043e2d5c234caed08ea2cda10fc5c50b86025410bcb3d08d22bca04ac46b08da2b92034c7a5098a132425c900d194e310c29d85330b5e138c27785470b6e170c2e288230fb62ee42a280690642085c11c819d004200741b9847f1f5a025210bc2150a7614cc2d785c50b86163c118805f01d6105c088810708fa2ba46488c81181230dc63581b3014e0a4412382bb0cee1972034c53b0a6616bc27184ef0a8e16dc2e185c510461f6c10b809b00d1085e5368a5714ba299423384fd0ade177438987050d62293422483af084e0e1c52240698a7614cc2d78bb909c613bc2a385b70b86) (ReplayFast.packedGroup 6 0xec06c40d38076034a049c0390125063601e818c831f00f40c7418b807a062a0c8c03d0321031e01480c686d700fc1b5436d807e0db21b4c03f06d112ae24c84aa8d7f1c1436146158e221852349c7110d991a3e371868e8c871b8c32146198dc6186232fc6e30cbd1a3637186928bfb1bcc2fe46418de61902314c6f30c51059e34681668ce71a34339466b8d1a19aa326c68d0c991aae35f86aa8d471afc35146358d7e18d236bc6e50dbd1b1637c86f68ccb1be433246a18df21a82348c6f90d891a2e34586908d2f1a2c34b46bb8d761b5a344c6bb0d11198635d86608c8b1aec32245fb8dfe17ea2fcc6fd0bf114be378852e8d331bbc297463d8dda14ba30ac6e70a5d137e37084de8c271b7426f43898d320e220b3c63d02cd014630a80508c1b184c028460b8c1a01422ffc60b00a100262ff80088bfb17f400445fb8bf60022343c6870d1a1c6c2ee42d18b7e0b4216cc5bf05b10b4e2df82d285af16fc16b45cd8b7217322eec5bb0bb910ae2de842a884f16f421344298b7a10a2216c5bd0859128e24b84a2894b125c2524c5980863eb25f4c5c317d11e8e2e187a28b6f126c2db40698b8201a262ac1d71fed311e2e18fd08e07170c3814c378b863f225fdc1b91f492f160228fa695f3010c7e74af180f23e4a575c0311f1d032601880c8958f01b47c4487f8b863dca0ccc0450331066e022819a833b01140ce41a1808a06821bac04706e90dce023837286e3011c1b84377808e0dda2f3c5c30bcd17962e185e48bd3170c2f445e38b86178a2f5c5c30bd5067e022819e88831714220443f8b8a10fa176c5c705d911162e28444887b171421e44438b8a110a2ebc45d0bad0d5e24e8356819b00c406644b7893612da43ec0311ed5038e02180e281cb010c07240e9808603a2073c04301cd026e020809a812f010404b409980820262065c0310195038602180e0896b126c25a44b3893612ca0bdc03302f50606019818082fb00cc0be417f806605fa1afc03506bd0b962e382e485cf171c17342e98b8e0ba2175c5c705d517562e085d48ba717042e945d18b8217423f6c0410fd91dee2dc877a90ef17147f146d9808a1b621a8c03506a117e62fc800890e3025c03a886b80ee13ca42fc43502490d561ba849d06aa153a419c54f018620ca1dcc3b90776008a419c4eb09d201f433f481b89fa12aa3fac5350a7a16aa3f6c07701311f9e0f0832704751eae020804504711ea624d819715d51dee2de85bf158d1d8e4c6847513551c8e27b817903ed1ba6280856f0bb91b4e24f84eb02fa08322dacf4d1dda12847a445b38b6611b42338af08b672be42398b548b4b16cc29885b4822b16942d181148cfb357c70d813f1d6519be095813f1a3d192608381050b5d18963128143028e340a312ce2b027e358a161c58109920b0c2d646039d32374413d8ea8884b34ac6e5814d1d650eae021804505610e166bd8cdf0266359a121c0110026048a012c05b00b21e1401284ef098a180c1218069004a3ddc3c286250c920e1402d805909de13147bd824f0a1a180c25c8f770da608dc0e684f10ed61ba42ac849709f216e40bc825d0cde128c5e283130d8a1c443fa86f90cfa1b9c2b7870705ae14bc2e68117084a0eac22384430fcd1ba62ac849709f216e4400889b04b615dc0bc84a3178a1b1438886f90cfa1b9c3838f530a5e173408b84250756111c221886e8da7156427c850d0b720c3c337876a8c93016c02c8025049e13bc26286030fee1922337c1d102f209743748bc48c4b00947bb87f70c4a1e12324c2c106421b4a301c24f0a1a078418e82371ef612b616083c382c60d2a029c4990a0215dc391402580d200945f4878500a60e163bd888e80a71e1403483c3048600941c28be900a6003c02d81790c920a240cc84ad0f7e1f741898602895b12b4621817900663b140c487ab1135192603487850786090c01283850c921d8a301c1eb0c0519260bc878509f207ac0348be90486073c337876b04ba0c5440082c10c9207dc12086d3861a0d12324c4970aba16e4324864d0df21a3436286650e1a21f2337c1790f0a07ac121860380660c3476f44ad86220c5c412438597d20e143f687dc870b2fa41e183850ed60c543c4438597d20f0c1c2866f0c490096029805b001e01a43c283c304860094144819918860c3c2dc84ad09f21b4c3e88819110a073c57b81890aee1404301882e8da71e1403483c304860094256825b061e16e40bc86d310ee1efa369c0690f0a0f0c1218025095a05e400784f90aba014c02d828903320c3c2dc802f006a073c3698af70cfa1c443808bc50b9a139441946d382f207ac6218785048600cc40d8189061a3b0a256c05300b6003c144819918860c3c1e185b9095a1f4440c87a9110a2bdc12a8499031215dc28086830db61b9425c86d3095512b612d855d061e0f0c2dc802f006600d427a84ad0f1a1efc12a820d039a13c443582d08e47062425544ad878613d42ae830f0b721dac57b867d0e221c042e68761088e00bc019803504aa083427883a2848700bc01982ef036a0bd417f8794836b09541094025878612b427c830f0b7200942c7855d10be1f843f987230f7a075412e8af7092e05e433e87110d82191c33184a3094a07dc1408285036a0e0412180f71f45217e187832310be21c43bd487783a2))) (q (ReplayFast.packedGroup 6 0x2c365868141025e2f2a586cbd90256305a584cb09161942d685a8b95027e2f6285ac141216942e601e8039175542de0358096a16b05145c250b382261082858cc2d02563062857cbdf07ba2f22856c3cb17cd42ae5ed83cb195142a608480cea14f18d434250a581660332851c0c900aa41d259dcb3b0125428624f8468a13f3da4331509d894230b284dc0ef01a942660538710a12f00fc01d8c009617005c0654b0989362c2c25d8b08a12b14f42a4849b093a0dcc1ff4c939926165c2cc8c8c9927324c2cd8cd2a1270b5c848c4dd0859423e24f908d838a05f23d2c7a507a1422e61683cb186142265e6849317c1421e24e835ea10b126c24e83e906e91cbe397873100bd094e12981cb0a39420e1488beea0eb00c483a508198a22fac13d8c92a0ff042c0674c1f99b230e4098814320ee307c5f5805501912e7e83f8b9f027e2f8a83fc143028e2e1283ecc3f0942322283bccd9026241da0afc60f02bd41ee7d08236a0f314f42a5849b093e0174089819b0559332623a898688d3070c0be425f8bb2118c23441d3984e308413d8bcc830f332466883dd180d05d6126851c82cf074c0c3817504be059a83bcc1f19b2050c0a38beb174641d6059806d0cfd41ce29a85d0a0e31ae47f782d28d5b0e1c21540e5820e0fbc072468f8d1e1ab20afc63902bd41be0de819ca0db05a40bd506b84ca162c155506984d607941725067896e370c2594e6f9cde34e40998ddaa0cb15ec82950638a3213ca830cf7100be13242d2505f871a10f282ec50b20a5416e2c082aa8dd312643745059860e415e2b285d2a0ab096c2bc8614a0a70c7c2f250518aca31ca30dc60f0c35413e1838fbea09b066c15446738ce6128a825c6170cb541262858c36a08f05e431e86d109453e9e2c08fa6a08b07140c0504384b61852820c1d105a140fe2c5854ea07b05a40cc46f586b20e8a339c6bf0de90a8e086841a852f014c0c486d50ce60a5a05ec0bd020e038c62c83e705460ee281dc4c9004a017a05ec0bb017a0ee62d185a10a9d036e00e801701b60ee281cc221031540de05e80bb0a9d1446288823687330e64279503584d60794175462386f20d3c063862306b9396e08480ca811304fc0444a0b8a2a13ca330c0ad0256031a317c6970c5d183601f803b1cb5091630686610489281602e841e9403034c003818a8d171a2c208840d14011a2e50284071415188e3458622a067044420f50318b1614440cb84b4855f0e5c27942a7855e1504153502f81f202ac1ee80d6a05b3fa431e502b817e153a0b6c16d02f90fde1fb8370a05301e4091502780d60262812c54b0a7a0ab2811c1c102f940860e1817a96a718a406a4b1796a62c7c2258b1696a711542278b52a03f0984268501d805200b40158ddea037331463384a719a5130e30686bb098540662ab856316650ee61dc83fca02f15ac2684205840a05ea59fcbeb04fa314259ccb4b16722cfa80ac5c704ca3d8a809c10d019d40461838fc903b614e4175417384be05cc142500d84da0baa805c1e11fb9401e20380c5075a0f42802c10301cd3fde28285dc9feb19941414feb84b63f9606282829fc70eb412d86f89fc30c1c7ec4fc7865607847e3854105d93f66132831b05cd3f461818ca38ab6328a174c2e705d2150427385e48c33186431044158c221ab420a4fcf8172038a194c587065217927e4c30b0ba53efe132831b05c93ed60bc856109453ebe12d86ea9f5b0bd436f4e97860a3a5a777c31f060e3bbc2e94fa985660aaa196c5870a260cb27d3c2c10aca16ba7d2c56b0dd53e66133819a9f27075c1074f8f83ae08ea7c4c1d709e53e160bc82809f03108c22f4f49875e10a2776c2fb02323d222f4c5e70bd215047764f758b12153a7b9c4d9084d3d4e2ae84f91ea53dbe03580229b1b15746c64f6d820203827b5c5770312014c7accfeb05293d4e17f85cc8df312642bb86ea8c77141c37c415b8c76056a7a7c05d08413d3613082d29e933dd41694eff820e039a77bc1bd033d3bd602e81629ddf14c429c85e51ddb139c1724ecd823e04741718fe49d8b0b740924ec382060382760c25d05ad3ace0e882d49d2f076c1724e5f80de3e0a722c5830a1e178a711c31d1a45387e2b186ea9bdb18142144dc3837e06626c6c3010b9901461ae868b00a135ee00f837283bf08ec11e81df033934d608580ca9a4707841724cd780e6025a665c60d0cc2091a653cfa90b99328e27c85cc8bff06dc0d486e486c7035c1b185fe993f01cc04c4c918af6178a640c4b9080a169263bc3250a2617a2639c45d0ba131ae20880c502f23782630c27107a131760d98fa295ef07040c048718aca16b2418c3af10370e1c213425184a2017a3d2c6a10d651c46306866104911c161db843c8dff13d42e646fd83aa0b6237cc1cf0dad1bde2dd90108c9f009c32743bf8b8a0efa217c5bf085d13462dc84d08de7010443843e189320f82378c3ab1fe91bbe0178f988ddb17147a746e98aea3f82373c5c31fb11b9624c881a8dc716ec37446c78a7e1b1a196c5c3065919be0a1866e8dc3050441846df8b7e2bda145c03b051512a624c84a88453011411446dd84ca1e92366c3111f5d1b0e0368f8485ab16fc16a435d805a0d72043c027010d020e0138082810b009c0424089804e022206bc03b01ad035601d80d481b3) (q (ReplayFast.packedGroup 6 0x99c8a7518588ee41228c1c1e909e5460622e85d4906311cc418452b8b7e3d6c29545b78b1616da664ccc9134545fe2e2850d1f1909ce13986ea9ecf3d9c40d517d938226bc23989869fab14347ea510b80c202740434f898a1a3e2208fc44b221623f208ec11f023a19fa2f3c58508ee179a8bdce7b12c510be08c842ea2f312e42db51778a6a174a61bc477186d45d617084f28a5714ac10f51738a5a0f428b8c14b1a211bd603f86f4a08715b4821516d889245b28b7d0df1f1145b623288309e4f0eb4793516b82d208328b4c0df0776030a7d2c4991f49459e274854e89a309842ad84d0a2cb0eb48a4452b89b614ac16844d1875a13428b1c44f1e91458629b8442a2bf04cc69750aba15632ba259c57d096515e620283d088df11bc41845078a0e1b5a268c57909a1457625c9030a2b7011402384b68c87062c321862aa03f15b480f5159822e05528abc16903354556014802d07a5452624c91489f373e6c06651538d4619a28a8c3b70a9d453e1348022a1271abc7b490928d131a24316514d8d0210b426c86eaa29704644db51498aea1baa25ac50f0b0612d2793c40907a13c962df86b30d721bac7f784db05b1380e7928e031e4d451e019802f04253ebe00d801f024139ee2b68fae9bef16242db466d893219b26a3cdf71cf604cc6a351459c26356c09f8eac9f87052c0a68eac9e4b3c9c1e483cd1e49380e70183c71c0919b60c4866c9e5b03147094d239d0a3a9c0968d52864f0c9c691467d80363f0a288c01f0199109633e84250286051c67d436f808e0dbc0114197832e1442793cf2d1c0e0f2c79346ab8a9a0b7c22146618b7a0ebc10f43e38af212641b386610d320a4c35583e2a287075413081890ce30a5411186530ce13b361c68ecc877b0ef41c8843ca283076c105513fa26240d289ec7a3227714c42e951398af617927acc1891eb244de25d8052849b14340eb824d046e3e841054ae995d2310a89ac2112046083a898c019003a048a820c1db1fbd40fe12e82f12081128e2b086830d021b4433284a30b320a02330c4990cc1000607a80009d9b171c76646f789321bda1aec37f06b901461bc805086ab011c1aa44858db240fa0aec48502b9036e02c80da852f15dc14b4eed88a63bb288dc2612261419e2879066846703cc11944138086104a887c39f22350dae1c0836aa1f30e448874167892e059a862c1cb21f141e608390789fa304b486246e989fe1ba259dc45b1fa108160e082048bff15bc2ff46e58ade1b92145c0ed051512a62b784a8845306ec11446dd8b021b72366c5bf0d991966050824716761962035c06b1f0540f60dc903ca26704240644bfb82d22fea898c1d106260b42833c58320cd3e4e1268f92a25f15ec381512d823210aa895c1db060a1b9e18f86e69fff071c7ff486b838205ea336c21f0cda0a52119c3dd015e035a0f1c1e3046621aa894c11102c5449e2d4834ca203043488080ca9223139c10548fd8896243447e8455122144962bf8402a247072402f407b80f601e42795121a13e0a0a88ac6ed023a008a209c10300bd0d76209835c8d8f16143d143fb8a6e14fc2d743f987f615fc36383f8935b127424d85490a7a0dcc1fc423d935a263c23789b6846b08f42738234a227444c88a8994a23f0c84155511d8882110c1db84808477144c19281e104760d043735115a226445422d89bea2371714036887700dd446626285a4a22f099418d8e96a22b444c45c510984ca0c6c8844d2384ca348a889d11308aa115c4605113933a116445a5111849e3fca05bc1090196032405b8442a21f006c00f83bd0242110a886c53905552c860368f8288972c84224844d08962412589c90d1626442e22d8b54a2130b04155407d83ba01f2883c50909650f861b384bb07c12c865908919089e23fa590c45308a22c82882c10505360382815c05d08350306060902aa20707fc279510180260034086805ea1cf03bc873422f845e13ca87fc0d721fb18bc1b650fb886a117a81fc01d0332066c134903e8d1f005c7c144138d1e104a87cc1130b520b2a042c0630109057607a815ca1ef27044df90f58bda26f2879c1cb00bd43c604d8325090143be15d867b8cf618b20aec0ab02b943b63c5878900bd3e760598f9ca1d70034009805ea1d3002c008805ea1cf00ec0ad4661843e1b3c7e54051807e0d3c02846398396132a31bc0f50cc101be037807109e505861f690e6818f041c1f6841a800300a40b086370c72187c3078001018d41b60dc906c8c4300a4310436b869e129c1b550e7820e3f3a872c8b3116e11cc46140ad815a04dc871c3cd0c454386322818e98b302e462c4f9d821a032a0afc0a702bd05760a1815d1f3a031a308c02d06fe1842370c6e119da04bc67c50df8a6a3f22866d0cd028a04bc5c450dd87ba302a044c0a30111436e669848919b54366039867ea1a713ac86950d7808601148124cb5996a122465750d5988230fc642827d17a9434e10890c3041d43465e680f9186142ee07680ab01a51f1e85d87c718a1433e07e80f517c118863088621018d433660b812d1729432e642814517254326019802f0421431e275849f02fa082a862c0a30107018c04150c3893e408a860c10d084131066208bd904ee2f3a620c27904f6310285fcc5b04f22f4285ec05d019d42ee0d881ab1875) (ReplayFast.packedGroup 6 0x174c7ef853903c2276c2828317060e1654834817f0ba614e41738117088e1174547825b14b61c4c2ee847311ea27f47af8af494b73f141d7842d09b21982509c0c505fa38324edc9db14b6284c4564a8f860e2d444868a0d142703148cf4a11856e096c1808fe48fdf03147154591821e058a26dc5ed137d0f867fa870685730edc7ba4253818a465a0e1c537087901e64bb85bf07c209cc03c82530572070c54d8a97151e1e8c2b585310b2217420e1c97704c215b415c858f04e60f840e180790b7e15543f787a30d8e26bc298852b0ba2111c26d8917122a232c24c84bb09ee411a3f7c2b904a625dc2df87ee8573094c1f089770aaa0ae24f2c0c5097d0ae663982b90a621e8a129c58f04e60f840e1807912ee15541298a9713ca097417888dd018a2a54377c4bb09ee465a129c3e112ee15a4189858f04e6070c03c86ef1421070e185825506920d1408782cb038624441294a11856e09845098b671422296c81f8a8583121a045a7829494270adc13084bd14263d644ed46ef849e13bc26586391dea0d2a03cc9770b7e09cc7f88079153615b437787ef96ae246c3f5c45109b51bbe1f08ff100f225dc2aa82b8881312e427742b9871a117463985d50a6e0bbc1858b6b0886246c50b8117018a427a03cc3e112ee16fc13985550ad2102403c8a8f075e0ae42c8c44709b6237203cc97704e60f84204825d0ad216fc2aa8079150a0eb415c844711ba031425f849715290ae63f587ef0baa0bbc1858a950572279203cc6ef076e01e2204ccad0b223fc4204452b875e0eb459b44098b1e10644bb83130ad20f842aa847904be3cfc2048b370a562b9a2c8c58f195a10644bb831304c215a4284849b07c216fc2e0838d08ba31cc1fa85d50a6e0734177843d1f6211843408fef0b221c6c8a98ae6995b32b41db8cb307c201e6284849b0b820e3422e83f50886175403c830b1f1b07a47b9c01d024114ae189826108e614aa2c9c0c50c2a164a659c3e10dde32b64bb85691fe21554189847f22fa32cc65683af135d32b618982610b7e1bac38a85dd0a06261a377c509093617041c6845d1f1a179e87c86ee87c709cc4b143e187c225dc2f383e3188e2d16363847a8ef71c1c38086eb0d5e3dca2f3c273202e32b21f1c27312c61dec2f385550b7e09846238ff108c226ec4d18987075a13fc1f1477b84e632b42f3831316e22d141d683130622297c130856d0b7e15543bd8b6f22921c1c48d845b05f61bfc5b5477b8b7e126c3bd87070dd6125c5b5477b92362cec8bf8a168bcf26fc2f382730ef6405e18989c081d340dc0744cb1a1222b3a378c3b709a30e3422243e184e61bc41f08be512c626fc2f388b908b60bec26889a2995b1dec54c4be5959a26fa343c68705b12b362f689c095871b34559ccab00a50f863788be5159a32b456885e715860eb42048c4708c22acc27f83e1159532b62f68ace97cb2b3c7f8909096ab08d40df81de8b2315542c8477b8bda2a6a378c77b17ca25dc08f845f196209cc2aa8cad15322d5448c856d075e04643758f250d021bc2656c11f04e615542f68cad12362a6c5ab82fb075e407a656c11f0aaa163c7f89017135e0ebc80f82fb0d8e10646568908a02f09cc2aa8a8f11ba2a5c1d782fb202d42462f68ad097cb09cc2c78be504c22b3c2f68ad10d8e10645618cad881246225f2c25d14dd2ce608c86f1a1220b622cad0a5019a09b417345938cc60a0a2c8c3ad081232b4375452b875e140c2ee87131f8a14ac41882ef088e1752237c1bf033d09ce2c88273063625da139c59308de0c1c89d846f0b263f84852811704ca0c1c88b8595234615a42ec9193117211442c883af08461554378847d20da03141398471233a2ce2139c5bd08522f946f28e1504e61aca237c595232622e42288591075e15545618409018a0f4434f86af08de2aca2cad1a30bb2464c21185930b1e46848278fe104ca163481480df07760aac23f859483db07b40fa86d6a34722e42c980c523423bbc88b8265060e285c8cf8b6aa34316444bb519f85ce41a4852919089bf13dc26f4591a32622e422885bd05e616428cec9091586413c7f09117060e03140f290a5232228228cdc25d05094666062825d232f05e47da8815902a0a128c9c9b9135e464c2c9845d0baa0c1c4bb46ef86be1bbc1d15193a326164c8cac30b2301464e8c988b90b26174429b85d505de15541c68443022e031449d909f84ba07440bc82d7213e0a128c9c45d0b2546460bf90a782f20bf46ed5009860e11747ed463da14e055a297c07b024112fe2aa83ad0812185480444bd89ee0974178903f02f2128a15cc25d03a215a42dd849709ee05e431e852f0da2192c3358fef1f6a1c8c0fc828105a212fc25e80a505720c54665518d9ed21b028a9c5030bb9164e4df85ed0b2617b44e085872319164e19189c08a0f0e1c2834591875e155412e84db018a16442c983d122a60a0a8c7c255069146363d189c089b70ebc062855504ba046417984db085a137426c87d305ad462e1278234a313117c08f8f3c8bfb139c10743898bfa0e228c3c54d04ce0e4422250b389763ed27e5c4fd1f952d0617390a51c251ae62aa8b41018a3c9a2cad0b307f9136e12e85550d661ae430286a10cca3fbc1e8828305ae165426d8698832f075c1258196a29f161c19187a284cf)))) (q (q (ReplayFast.packedGroup 6 0x3b8a58ccb19137945be062875ea2cf44843dc5163857a0b0427584e11f7e0cf48a9cfdb0a39454649680c516653d46273851c8fcf14343f344db8be2136a58cc273164523f67a8844b11fa115c58c514d84e626f28a4c5c908963d445ab4195804206541b943eb8b4e0faa89ac5f11079448602c803100661d7c4488f5f109d20f6139883c8f4b115c3d250b3986e1ad21f0c3e10b993d8e1338f62a123132402f505f876e417a846c0550835143e287858322b512ce26284b2811f315404783a8a08f044c20d5041837a066281bc043008e100a500c0c5140140b61db857f1fc9407e125820c9edb02c47b6501792d20c5c4a94d5f9e5e357c0a58e1a9d670bdc759500d820a3f3a799cf331c260f2c79a4ff58a02088a2c9c5bd075e158c2c94309861217527f6c4d70bb93fae0628e288c7b18f416b4fe784ba15742f444ff8aea13fa7f2c5c522ce11127efc56f0bb9133e2bb84ce9c3f0ebc70f4ec185e604647604fdb8936132a7eac7090da219b27e5cff103351f6e24b85bf03a2137a111c311104606243ed82229f8b072c165426b84d6079417642878aba0bf459d80c50e0e19941434fc382f231127dbc6af0e1e10ac21484d50a4a177227fc4ff1f6d3ed62b180c505093ec606690a520191b9e28586e69f4b01b40114f9f8b8a45427c6c30b0ba93dd622887ee842f118c10b4f319c220f347984f6980f225aa7b3c97500f225827b2c2fb08b217a27a8c45911f930de24b8c369e830c544aa4f3b95ea29ea653c41104e530de27b863a946b140c2828a34951711fc7a04a5394a640c4545449582aa0f2c24a4b6594620c4c51f44b7896e132a5a7cb65089e329a3e9c5bb04c21f4c7d84b4d880e2d32567c03f007a1ae2487c44f121d2a1612a820e8f4b45b406283af0f4928060bc82848c83096c2b1821e844f06ec0b78227033118a63148641140122f679d83511e7122de2b285d09167081c590481d9a4e05346e346ad8232113423286ac8c4302ac310477b89ee42ca37dc5c71fa91b3609f8fc287eb17141fa40db80aa036a362c571159d0ae62e282b8832f0c840cb46b98ade3f2a336c4f71f69189618490408bcf13dc7da8179103914ae3128ebd1ba2053469844cf84c22a1441144cd864a093c1a24295836a14ac10740799ece01e208fc3af089e1dec2e684cd099e1bac3598f5080f301e47b2850b052a23044da80c50d9a30dc33489ab0d46047c22b827280f33d9428585c3059a01e41c68c7308ba46042f385350a6e0c2c1fa844300f63e3203cc2b7052a01e420885550ada22dc17986cd0cc619ac7b486fb1046167c204894c852b3d942df856d0fd60ebc21182b70aaa01e43368f75115a0c4423d856d0aaa0ebc20885bf0fd63d9415b82610b0a22cc8b686b3169e1b147d282950b3e1ae445e4f7590fe161423d466d84c216fc7228c77188e22f4456830f0cd93d967b38af513aa3dd457a8f6508ba26da7b2cf7515ea0b342ea82ef1eca1b343318f69104626dc2f389569eeb16fc2b687eb1ec93d9e2f9827283870e3422e81c29ecb2bd44614f598622255a7a6d17f065d3c9e18883e29e4b1a0416b4cb38d5e45b2411c261104532b60ea82d097cb07640cc4b69881a2c3a0bac50d02e90f8e2a98261056e05e481f82f107c61a025a1cae708e63d9a5a0c1d70a1a3fb259cc1eb06192bd657a85f113292cde0bc84f709452bd62f8807895cf140c23985dc959f140c23a85dc8d9b155413086cc94b7141452d4acd83ae08e254ac4e50a39296e2818a4494130cbc1a244bf869a3e7c1a34283893240b4029427384e6258c03cc0790506282403c8555061e15b414184bf14b60c9445c897704c201e41878555129e0adc06282f322421b7a52dcad112362d5c2df8261075e04642288f25229a2ce2508c555142127960ea85e8897f279480488b914b609cc03c832f0a1630dc25f8497137112fe03c830f129e25dc2df84bf1345296e1418079064a27024f2c28300f22794504c31f1381279603c89e5064a142c61b88b9141216e403c830f12ee253c4dc89a3092e12fa504c079061e2da45678a5d1686125c2df84be93cb0a0c5668b708507136c141830713ca44fc2ea88b9018a26e450481db073e44d2504c2b702fe24ec17e90a702f241fc76942b989360ae24f2c4db20120a0a385c255073e3d92141c70b00f20c3c2aa897704c222e415b82f3018a0a0c3318f691e9a276e08c89ae8e17136c2ec807904e6179c19741c3838617422f3c50d0b8231cc1c6845d0a6a45bc2f346cd856e03141798282897f0754130856d0aaa0eb437586810d9a0b4409e8135097d1ae60c191788bd30b447f385cc8a57076484643e38cca0a0203cc07907c5047e2aa8f2680f301e44ed8eef137e01e44ed84010e1601e42f489db1dde282408f85b9060a0bbc13985550d8e14ac4f287070d4222e435c849922f5282603c85e9060a0bbc4ed847714b61c1c54a89e58b7215b42aa85cd1ea613344658a0904b6279252dc5550cca22e415b8fea8e173fc44ed45e980f217a44ed8e970a821e8a2f4ca5b00f2276c17485e915ce045c23089af22c6181445c870b167624ea573ca5b00f2276c17485e9086a2a543d18541127622e418180c516812a5622d88b8951f071c7cb4a5b80f2276c77789be93b7270403c8be5060e15b42aa90411fb6) (q (ReplayFast.packedGroup 6 0x85403984e90a92156427a85e9088e113c21e887702c20cbc5fe8291190d113e039849b16be113c59742238ce20b34039821504462822358c559167d088e29a85d314360754166849b093e01cc10a81a104820954162919f0a02062411186b11875467e24d8b77175a28827dfcfbf196d450e7df8ca4a04b126c0399025042a2df403c8b2ea04b126c24f8073042a06841668b81865e317a59fc4f51ec9286e24d849f00e608540d086710a7a138429a84b90b5a147412a8a1b167e315c62f85990666174c62d82f917012cfe29e85350ce212e42d6821500e6126c5be80792049290e4bd8189148519c659f84e10ce21472413c5770a020c448a14671838e19c408980730596152c8cf84eb066e0b9412085350ba60acc12a80251ff2224445487bb05fe209a8cfcb3f20052df65be8aad031229aa338c5350a7a2cfc2d582b300e61384275854b0936400c28e84ef04820cdc12a82e50ce2127c59f84e10a3a095c12a817b0a96400c275833705ca0d0c29a85d3233e1ac48d48ca0a36b30bc61184a718712dc61c0838319792c8e24d849f20dd246e5918907125e115448d4b23a36a2c8c22d8b70a36b116422b8b34989732ec2508c4aa33b31341e58bcea1172e645ce83cb1709409624d902516552276401889d03121f7a657d08b179931d684e8c38976f467463e4b2f965e06245414b3f967e458c27084eb0a6a0b245db833706621eac8db4bb7893601cc24f81cb033a13842758b6f849e08da59fd1630b52126c039849f0396067429a8b3f0592423c5b7851b236a46f48dd8caf18ea124c10d8c2b23722eda8dec7dd0fbe017a8ddc51b059216a429a8221043246cc5d791b9867e01048dbc5d3207546d624d851b22c6423c2d48073093e072c0ce84eb0a9614d48d18c3b067e174c172820b0d62316a5b7c0730a96126c5b78b6b14be2a6c0c48c5f18760c440bc8ad11d2e285a8d9cc25092631f259fd1630b5212e4159807309d614d419b83310672423c2e9820b23662cfc5b58a9b16e2285c12d856105fe179a59fd16306720b242d4849b00e6127c0e5819d236a468c0c487dd167d46d60398aa322c616a4275833706620ce4847820b233e05e44f551b389362ddc5b78a2102f2467a8d1cc670926308a8cfcc4d0926308259fc7df20c119c64de8a1716de2b4452f8a9b0ad609840e8850103120c4433840738a6a01cc2e991a3167e01cc29a85d3234614f48cf8c45236a3f6c32491b3078546d603985350ba6468c29e854b037e0aa48d9c0730a6a174c19a91a3233e21f424f90df02fe074c8da91b3139146d603990df128546ce190830f00e614d42e991a309720bbc24f90df02fe13ac82784f7175a05e433688f314862f3c36581cf027e19340fc51a389c214748018c44975b19b48c6903e904f2eb44134b3d967a2f2e09f812d1795458e0e58fda9f7f07247ed4a1b8936458c50d42c5893e21aa039c073058a2cfe0e582c11fb50b1603982c51f7e400c59f8ca49f7f01cc7df900389c2400a7dfc073058a13ac2a58ca5214231447df90a305d63ecc358d1a305fe1ac27d9c4eb1f653efe16280732142314465284eb174608440f98a271f7e1ac259fd0a1167d46be3fb87b8a34f2e2c61281ef1841452610d8c22a04706fc0cd4b3d967a2f327fec1bb0db101ce0398ffd0a7a152c3f3833b05513ff6039902309c23ff419a851d234e467a7fec07321ae14f42a582ab0552040c270849b0a3a06fc81d84ca80e701cc0f591af188a0c347eec31b0695311629e854b06661f9c1544c1f98de30fc0f78b92969706bc0d98c3c8fcf126c24f8c1e80e7408c162807316962752039d0d70a7a13ac2a5849b093e0c6c7ee911705560aa405c87b910fa19fc8408073037e066c12787e6969714f42a5849b093e2d2c18782a90696307e12b824f03352d2e8d98b4b183d2f6e6228c8704f62f6a60fcffd12ad2d2e4c084eb20460954106802f21ae0b1424d849f093a3eb40ea86831fd245245bb8923073e022c60f802315fe467c06f86e9169545268d782ef09c213d47f384470a3a0d2c8cf91490d8621da8d9c30d235d3ff61908ffca35f0d3411491a72047127c81191af235a07147ed51b18a7a14d42d751af8a6a423c2714b7b8366029c12442c58a7a14d425c8b7b0b5a0b128d5c49b093a0fbc1ba47cf9876128463142c58972138428e82c516f2223c5bd84b90f9d0b165bd84b9093646ac8d782c516fa1f3e8d88c92858b2dec8d782c5097614f42a5849b093e095c127825502f61b648b182a906360ccc56c82f90f9d46c6114810721ae3fe28d7c4b9235b138428e51ab913612ec4514b7b897213845bd851ca3430bfc3e75163944a12ec5104b7b85660b1424d8241038e2dec15f825522c6468444851a9892630a28d0d1a9097625ec8d08a20a353289456c91a185fe2eb2812cb2f09762cca5bdc4b923410b1625c853d093614d45bd88a9114e2dfc25d8b8105860b142d642298a7a152c24d849f055608a4812509da13a30828d3c87d21a9469646881791245468e5bd8179144d3e8e0538fa28d8702e436151a18a6a138a8cfc53d0a960aac8128321232546765e983cb18f1464e0df86d8a313126c24e83728407127c101886a975b09742b081d102f21c8c5d68280a2f7313c2508cbea1b302e486c517983760d2a771c27904f6) (ReplayFast.packedGroup 6 0xf45468b2318c50d561aa862784fa2dba1fbd0a1189209f464c83f70bd70cf463c43f7805230b407a80a72162056a1aac33f193108de24f81eb03de4084624418b867a326206bc62701ae2cbc59140d798c6062c5ff80ed167e00a401e862707ee182c29e854b0a86126c29a80d7197a42541aa8cbb046e40ba06bcc6303162ffc0768b3f005200f431383f70c16044c06b83d70835035e05580ed01ae08de1498ca9066e08dc63c43f797fe126c24e8191048e330c1be8cbb06ea0f5c1454247839616a47ed41918a7a152c2a1849b0a6a32f41bd90951251062e0c88ca903160cdc63c418b832232a40c58237814e08da0c5cc63034e062c32d8246846f0ce4616418b820a062c6318215046e31e410d8bbb01c2005c04b423783220cdc65441918316318c275854b061e064410c8c79046e01cc18b8315067a0b944ac42378a7a13842f2419198c6064463c81a709c213ac18782370cb6026c5dd80a1048d0646187853d09c206442f2807283230c3c631863f09d6152c24d849d0bb6330419e82e5167e146c1fb8cc31976129c0c8831312f5062e631818b15510a6e6608ca90a7a13842f5418b853632a4144863f167e062c0b28b6fa14231220c5d03903162eec10a809a967f069c0d58a43948631e2554c2890c4e2aa2597c29d05122aa685d8bfe951b00f401d8c63053a2ffa521c51b198524a61aa8cba8fcf06a4148818a8bd717ac2ed80728ce3027c0538bae881313843f3840923261472204c40909de18060df8fda8813093c29e854b0a6a057c2d6816106420aac1a5864902c5057e1608b228163126c01284ca80e702c40af8a4313920c3c338807313023d6449486010812250a300c07301620c3c0af8a4313023d6449484e109d6092c10690271f1d10260bc84090c01290e24f854b01620c3c27582e5060a05fc176815f0ce201cc29e85351392250c0bc8c3f0c020a3c15b84b917e2274c62c85b092531384275849b1efe430c11b47df89c213ac49446e985262fda300cc3f18a20a340b08c3a82bf01cc4b640b180e602c455186710a7a14d40af87df0b5a12e4521860121be0c1c4f58bad14e91806058815f0fbe290c17786710a7a14d42d785ad00e6126c5548aa3155e13d42ac8a9b0dd21b3c3008a8308aa1732374c4b9100629e481d86e9082e2a32521c53d0a6a19c42d685af00e6200c2e9834d022240ea3efc15f00e602c455184e109d614d43ef85d3155e14747ed81c5041646844f547df80e602c455687df155e286e2f98a9a8fbf01cc0588aa321be0c1c4f584bd14e9057e058867100e6057c19987df14362ab23efc6710a7a14d415ac51b0b59057e0398801100619c429e849f0a6a057c2d685af0392095402f817b021a43520afc0730a6a174c557849b15522a8c55684bb2286095417f89ea816319c40af80b1056a1f7c1998a1b049e29aa50dcc870b323efa3efc073056a2824058815f0ce214f429a8a1b0fbe1f741998c8718be0a447fc864917f9286e12782b49413126c24f81bb033907c60f88c26856b282450d82b5063a260250dca0900e6102450d42b589d6138450482b5016201cc166830d235a423c0b0901f204e08e2510d14b1185286e27084eb046e058465b45e983a217a2504c15f12ad113e84891ac856b113c33880b1056a321a494c16116dd113e24f90df02fe113c338807309362f6c43e8bfd0522317c0d0816109dd113e05882b5860e02c412d82ef06660cd424f90df02fe01cc27084eb065e13bc25c8161047201ac4a191a7056a2b54479856109ee05e48cb813f17190ad65d689c882c3126c24f81bf033902c60af8161089e32543388c8500e6126c24f82b50162316c0ce81a104623df47bf805d176631c486a89290192305a494c0670cb102c63388c85056e01cc24f829117f202c4070805d020205f462040b18ce2321429e8535016231048478ca5094e32748d585b113a5113e0af854b22ee113c711889d913a0c041798ada913b24bc17a88f2889f29b418088da86072fcc60584a71801088e6088bed052230520f8d0831845058624d89ce82bf126c24f8073042a0684275854b02c20c0c1118c5f18a6057c62d82eb113a07c4107867118ae152c275844f05d507c63388c570a7a14d45908b8f03e2052c5e88f9d0b5e319c2cd8a24913b152c27582eb18b6314c3388c57113a113c107489d964223440f88b8e82bf19c462b81b3093e0b741828335182205fc6118c3b01f6469424f817f187600ac611812b026204b45e88c69171e404c1d0806b18ce468c63190b906fe057a111c30302c2126c24f818916ee088c44e82dd060a0cd4494817f144205e461e8c21181e086c0968ba900d62e3244ec49b042a13ac2a585350ba60bac5bf8cd712520c04638821b17650c0e0b082150ce201cc29e84eb0a96126c29a8a09113a062411183330676174c1758b7f1252286c14882b716fa16bc62c825517f20c0c5104a1b990a309c0a090cb20ea2f52504c49b093e01cc0d08c5f0666316c3388c5704aa0b1413b8c3a82c3058424d849f00e608540d08a4318be0854039832e889f428c85f422389362ddc2a5849f1d2e28840bf8fc282c3286c13082cd0936127c03982150342409411182ef195a1a0c7f48053089e2dfc0b08b80889f437c8cf416189362ddc338853d0a6a16bc0ea8261059a))) (q (ReplayFast.packedGroup 6 0x13e017849f093a0df2003c0d5014a043c84a818b000e31ec5fa80a518fa0f740638c252152029404e8baf01060d645e98bb711f604cc64f8c12800f043c84a818b018e020c1ac849b0a36063c003828914120d0c5f78c31187246d461783dd168e428484e4007831e035404e80c7000e02c41a18ba6800f063c28d810f212a062c063804b009e0134041828b068630c461191b5185e0d3c1ee836d21fe1a5400390e08517063c063834317dd063e08780c7031e08a4504853d0a3614d42d890950316430c649849b153e2a9454483691615063e1148a090a3642540c581f10982430c29e85350b62126c2ce8c0318160c0c145818e8b3b14f429a85b107be0e9a260c22914120cec37443df81060d641488c6518da1f3c1ee859d16910f66041919d0796329c5f590af09422d221d3cc8d0522319a167c0830a6a14f42d8849b07b246741d3901b059e334a1ecc49b14fa29fc1b49080874f020c1e58ca7215e2a22167c4a11539043e894810e8517020c1ac84a10f9e41f41488bf0821f0354052809d018e020c1ac849b174e309402091890a3602c461191b5021e3ffc0198c751109043e61c8bef0a7a126c29a8c27045216b414885991549035606a8b9b031603545cd810f1742421484a410f81aa2e6c0638b8b0a7a1524230818b22520ff206acb87010614f42a48361069e0a2c5c280ab021e11841ef8403059e327c5c183a701a90b3e1ef846101060d3c29e85490a9614d47f280d5134611944d0410f9742031c5c5810f17060a2c0258c9f171244a45c38b8501560d8404183590a7a152484583ff0c460f64240410f8516031c5c580a1172213045c2810f059d1306063816317150a2e06390a9171508b60418359038313a41d140c7809e020c051809f0ce2031c5c1851b01622e8c5c7918917360d3c25381c1170e327c5c480af045a0a2c1b6862f21350a2e8c48b9b07ae0f741518b9c845b031c05181c1170e013c04f8b830ce202c45c7851b174646245cd84a7045a020c1a78041170a0a2c1ee8b9d1ffe0b3e8618b9304f62e32145d0fd0515070605180c70ce2146c5d1809f170602c45c791891736129c116804121b20702116c083093600cc26088848383031c0518671013e2e0c0588b8f0a362e8c8c48b9b094e0104041849b045a00c4080805f03820b3a260c4a1171908b605180c70ce2027c5c180b1171e146c5d191891736129c041849b045a080c167cb8d0942270a116cb89170a04ac275854b172a0bac1168017059e2e5c8828475a1864352116c22d172e0b3e16788b0818f127c3388205013e020c29e85350a36409c5e38ba9094246240638bbf08ea130414e85b1176216744e244c1977e2ef429e8549174a0ffc1ee89a488eb027c81380c7177e46245de80830ce2146c5e3849f040a2ea4250853d093614d45d584a708ea16ac5b944758a36165c5e3418f8b3a2dca063c09f204e46245de80830ce2146c5e3849f040a2ea4250802f0936031c5d286431756129c4438fff04522ec41488a9c818f020c04f902723122ef41a786710a362f1c24f820517521284017804f0a7a126c02181071ffe017c5d881bb1756129c57e818f018e1c0c34a8bc300e611d41b6418f82ca013c02686450d76063c15b84c08c8701145048fff04510356025804f01a90da604183591896129c3e7422d845a025a06ac36901a918ae32180d286d318ac34683688ce32db481386708c33050c0988bd320ea304a042c0a30c6e1864096808497032d7414e9096924346c47ed490f9202243c4904b7d983604ac5f14b71999e050c5f04b6f8ac2465a5b6c0a701462e425aec03f007a319259fc731198d2cbe07d8c8c964700a40158bce962f2c7c25d8b1c846314f42a5849b093e066c0ce823105552c2e66990dd19991ba662b86e9190d2aa624f8a8d9dea05f2524c1cb1f2d290e0818162925314f4270833b0bc91eae236917c8c4303b4310429d853a2c8a398cccf07ba30122e5c5cb18510f661ec8731026a04cc5ca4731970a04e45ec43d98a7a138419a85e484bf118c04ac09504bd061e0c3873107b20f6c6004731998a0f7c60146d982063f3a32cc0430172035a041d0870105189e5e68c33029a2e2a2f5c53d0a92010c02383fe87ef2c5c5b68b2d08922d721bec0411edd0d5610e8658832309cc524408386aa020c5ee90a9185a41fc0c88493202632f20c8c53d0a6a06421aac58f01062f741aa8cc30b2e430465e43558b1e126c1aa8cbd0b3618e46444355810643045ee429b84e6265211bc5f10bda2462115cb0b1f0506464de90130b5d062e24d849d06e904a6183885e820b3bd424d849f033a1b6429e854b02c6040c88f40d7893e12740178fa4816306ec11586d88107020c644827b1892430c84791ac8107035c2c88c2d020a020c29a818b03963f6c05882c90ba60c1c2e890e921d60cc409484350535062e06b91ac81631384275849b03963f6c05882c11ee2057c3d587550e6a318c0c48730820b04fc0a18b99073e32fa06bd0a1189209f40c54083832230b406b8617183204145cc813301060d0c63c4083814a08dc0414191983204145cc80d70c2e3f4431382370bd63262082c92906aa4284624810507ee06b40d88a42820b126c24e8105048e330c1be8373197504160178cbd16e206441bd8cc3020a32ec0e58f8a9253) (q (ReplayFast.packedGroup 6 0x125c0e78031001e00cc02d86d10c96141c1ef886902f20bf4062866d0aca35a439184b90436138c0cc8dd48b97073c2dd87510e82125c27b83df0e8a1cf428386b522da1d222d8c031005e210c40c80c5060e0bf467c459d8316016402d85550f1a1f342f887d520ae0c1c39787bf0f86062c3e88561018a0a0c1ef87c88aab0954260c30b228d12ce13e827b1a99024613b8090895b15947e443c58a1212ca1b6c55b08e62d3a1b4c3151f59063e2f785ed137a1724012418b83161724012836c831b093c190818e83171e140c5905906d9062e3b8818b0b760da440c8821092e157c0c6879502f212b43f0857304b61ce417e80c5050a198c1ef8615075e203a1b4c77106d21d6c06284c10eb600c401981eb061a429c446436986d2172c1e282ef0ee213bc25c84ad0fe61ccc2af84f7233112b6127836d00b20c8425642538ac613dc12943c586da063402c879106420b0412783c286d30db42ce8369078a415c3da43c58ee215542af8497031615cc018803303a2172c17881790fa616c41e28dda8b97415c1b6455586da415c446436983160c4c130857305121dc41b685bb00b20034007805b05de155488d86810d0a3fbc31a871b06d222342b2826f10ea1d441ee856308ae031444284fd0df217741d683af08c2122c42a886522b240b21b4c18b06260da4277455583160c4c2ce85730ee21ed42aa844707be1e643d083af168516c63da911b231a3d5a2cec18d0f0915561b687f7116e1ed2268c03b0c410f7626284ee86db062c1b685ed0efd08ce119884286db0db426883dd031a1eba1eec4d106da06343ce818b0ad216ec1ee83df0f421e543f5872a89a30db4260c7f70f690db60c5836d226a227a1efc02f006a0e3422e83a286db0f7c1b688888897016401880330842329c6f08ee104f23b621efc36d006200bc01988490abe05e41ef82ef060e1d5c40f80c50506427c6788869027611746f143df86fa0bf43ab437d909200c4019837d1bb50f7618383d99c460e9e29c85d286fb03143ab436da26a062a1b1c03b06c50dae6e68d2d026639a20c5c18b1eee088a1b4c4b917590cae83884288653373c8af8e6a8607213c8b7875f111e158c018803300b605e4890888108ae378c22e886f05060c1c412428385fa046484f422380b60164876418b850646bc141884f1146088c104818b104a097459c82ef0aaa0c2c447916f0f7213dc377919722ba226a0c5c28300b6062c8b342cf99f237240968db6851703ec702428384461dc43bf876b065a01e43b342338fe601e440c42238f12088c19581e10a26016402d8ff11ef608cc11f42478ffa0adc44f423380160262111c51306510826400884f114601e441241fb89f217a20f8c1d10e45078e24b86090c8e1c8a0c7c2c106950636185818b83ae43220b2c76f08e61dca03bc0391af200f4726860d1812059404b801b00ea01dc258837282cb00e46bc803d1c9a302460381e30131043e5e28f8f0331041606a82370bde24aa06ad14d11fd02b60fd8e5e812309ec70b404f8aee0a0a004c4d108bd001e003839f00123014024c5350ba2444a004c00700920e7c0358009009e3e0c270910f009714d42e880b68013001c024839f1f06005c59080910012012c041849f040a146c1148a092252425472d818b059e16741118c8b191e02b45ea4049801244a406a90df01220024003853d093e14d484a818b2226333c66387310092081428d85b119b242a41ec8b088093002402484eb1552082a024c0d521be02440048007040e082402480b718fe02848138bc0816f23f42258b12809342540c585350a7a13a42a580b7020a3bd41568921066a16bc02440d5873e001a048c5910011013e63f80a11781013629e84e10bc601cc04183592156176c8568cd080930b3c1d383df0dd10026063810f181a02bc06a85c9000e15242a580090026005c0618f83009230940508ba7009e01345248091042a42da048c0c7000e03540878c0d015e00242a4854b0186005c7c185c9009230940508ba7009e3084009804d0122308c0b29189185e309c0f887e70c8a18b4119901318610136063808306b231d40264091837e3e5c118404f873e30cc10485ca809b031c003854909d20e7c2218c33009a116c2298b14809b30cc2e4890e809315242748017073e110c6198c0d01060d6424f82050a36023463a8c29027a243a004c0c7181a001c017808306b2127c0278ba70142019c61282050a36308463a80490012011c0c590951ffe08a40f889648093127c102808306b2146c63a8c0d005e138424e804514123ff4011900b12f222ec08c910f1361002604180c7185e0d3c61c8049009a00b461191b502ca00242fd86970c7e0dac048818c821f001c063808306b2126c24f810f01ae013c0228047174e028461282050a3631d48da8886821f031c003849f0166327c5d380a1184a0814041839f18662f341e683591166146c6148c75029e240206ac007021e2c8486f80c701060d641cf8c33031e02cc5e683cd01aa2ca4482814f1852082463a824703a5063e063849b01ae013c022804711322e9c8da80a10a363092087c007018e020c1ac849f0a6a043c0278ba701423094102851b18ea271c1cf85d0821f031c00385490a96005c0618f83073e437c619901301ab020c6189095078e062c58783dd185d) (ReplayFast.packedGroup 6 0x2c02f411f8b72047a2fdc5bd1c3d0c6618c903c85071584141400d84ba00322f4c2412359179e1398f3a8b9b156c5a745cb89ee2dba1d4c457075116c619e8c448aaf17643d544cf8622133a225c2f1089509a6134916880ef00ec03b4555821604342d2450784aa0c148a044f18aae1bba260c5610bcd112e2b0909e883b16f428343e18aae410a1eac5571cf5014601680508393002c0e48c9a879f4544512892d214e2de214dc29b13790ea62b19006823b002c08e887687071e2c3ba85ef0be21e1c45b878086fb0f3405580ed0c450d96298853707fd0d4e0238043076e449218ccf7f098a05d4836430387da3bfa13fc27f194e26f420389a884ff26544c8840d1335091e1e28c43093601a452b822706a6418a122c4c7110508ce0058f7080eb1fb404d809900ea143427942238f5645f423289b6841f002c8794209834e00ec0798383048907d60698689063106d603684350245063e1538f990555062e014802719dd05ae005811d1f3d03660d48291057619ec06c40e5843a086c78240e19b26363c10c8d9c8123092c7c7823517f6244202dc25b056e0ea2012c12d004901661ea8521079d00d6109820f02d605f2019c00b22463ffc2d640318016010c1b2402f87de039400f8374804b009c05190e6801f014c6558822801b157417a89e480170244012800d05de02440c7802f060a002c00788a7114620043dc875f2032213c27c825b056e031422d83e0801f0034177802f060a002c02d80590596062c00781990122142c18f905d0d8e3fc429e85cb006600d4018844708be0fd40e684cb0a3a090407087d90ffa091c446889703121ada070cf530e121c1c32586650e461d444448a110fe500d604888490be6212a018c059083a016c1658091006200d42b18e03048e16e427c84550b9a1c1c2f987f910b63f8c449403381221ed42f987ae8017063c8a7884f051206d4006802f060a063c8a787b9039e1d7c04888a706360bbc0c580590062002c019805b22de2cec384864b012e22440bc87231bba08746b4402f831e00bc070914f111d03860178233111100be00682ef012203840fa914f005e1ff20dac18f03161f748a787bc81c3062c07087bf0faa01e43e140e1801a0bbc048818f01c2228c44f802f805e0c32070c289031e08240488785056e016c0c5800f0512066412d856109ea00bc07081790bce12e425d84a3096a208c4bd40e184b61e5441180790b6100be27a802f006600d402d82550db6083426581cd09e23fc418783a3088e3f9c3b5400d801a0244012400d805e00cc0da8091031e062c02c800d001e016c11188a30f5e227c8a782ff03320b2c3fc888902f203845da427582f22ed2111c1f5229e20f411185f300b2108402d82cb012200c4123884b0896329c13e8e048447016c02c82cb012220f421082230be6091a111c091006200d478c8dff1e3617cc1e5884a83eb063c11140918606415c1be809100b200bc0198035084207d413a827d1db23b5c69b83cb02961d020fac1f500b2016c13f427580b210841be8091006200bc0198e051bb233dc0f98275194e15543ce437d81220164018803304ee09e426084210b96378424981631b81024626080910bd209ec1818059006610841be859b1dc117a6048830300b200c40198ddb084238442cd827481230c0c0fa80590062016c0488dff098209fa048c09109830c0c82b409183ea016402d809104ff453c1654091860600cc769809104eb22240bc85550f5d024601983031da609fc13a80351e32016401884211e360f2c2cb80911086179c260879c8123165c28d80908b9720f443d442f827e04ac68a43df83aa3fd21d4c5611f090c0e0fa8eef06160c0c2b2857b07520c3c19885ad09721dac3bb8bad0ec10ea65f481f4860707d477783030eae1d0439c8079229e1cca181c059061610840fa8eef006200cc18188191026202c40f8c6b0f290c0e21780590606111c21081f51dde003400583df0b9604841d445cb907a1dc40628059006200bc2088cff025a058c6e643df87be21a21d4c25d06160ea402c842105de00c416b86850c6a16c406281551b76329c24989bc8b63210c4248b370f3910be18583a905de046412e82d70d0a18142d8883d0d5a10ba2d8c88910921ebc2cec561018a0a0a217c1f51dde062c8a782330fc61f0479387988753062c0ea81d10f190c0e18581f51dde016421085d10a62453c28587a3061e0ccc28e84b907520c0c39243a99112207c5d687ae860700c441e823306061f943ce83e310150c0e0628457082238a2048c0911e3e09f470541f5831e223c0fa88a3110215543dc817900b200c4019884f084210448b78de083eb063c18184ad0f71078e285851c831f063c3c281e30aaa1d820f1c59d039e16ec01885cb03c6210c1ef8863105e0bf406283af070e11cc30686b5075220640fa830717ae18ea1d4c315085d07d642180c505fa00c401988190b620c1c0fa8dda83c716742e581cf0a0a16ec24b84f70bd20f7c41c882905fa0e1c23985071eaa184c0f187170d361a44120866d0972147428488450752087437145e98b3a172c2af8031006617a406283df214e20ac1838283100d17a62dd91350bd2199c35a860d07be17ea306c451106117ee2af886902f20bf40629057050a0c1c12e880e8bd3002c0c5809709ee))))) (q (q (q (ReplayFast.packedGroup 6 0xf4e28182d302a629141ee82d485a7023c0a984670e3212943428aa70ae6177426b82d3124d023e16a815300fe119c38c84a507a60e1c3628503092a12c45328321165a2dd48b687db0d6a287c34e808e89630a241e284c518861ea45298a4d058211241a88a6122323e841f485b4892b0f4c28182d50caa075457482d887a70b540a984670e32129432a8b010a12131462187a90306291452d8bb91f750b660a984670e3212944e642d58be2054c2f789d085a7098408c82d882a701fc2e885510baa0bbc45b84670e3217c433486850d923e3418384b1089a0b4c55e89f515a6054c062817909720a142778527146a1772169c11905a5064e08c8eb280ff064c03f844708ce0b52169c7190d0a0b4a16ac4ad0e321294342905705de0c1c1d0897b092a0b4e169852d05a90e861e9905680ff01fc126c5f11335064e2f8819300fe065e2f78b30832701fc0cb824d032615f42f78509098a456c5878a810a3a0b0431f84172231064e2338719094a15c436281930bb909362338719094a15cc2ee8ae7032714142f78192832f17bc03f84670e3212945964193960201a40cb8a4480ff108c22f82270ba6154403f85f10326134c1d081170499134e1d784670a650e86113905708ce1c642f884a5154a29c41ec83a0849b415c7f0897c8327089c82b807f075e119c38c85f1094a1a141668119049a15cc25888e1124a09540c984c7873e00d2126c5d30aa21c642dd85dd09a6097434c422780fe119c38c85f1094a089c34286c90846117c12686850b760c2c24a83d30962046451f8ad3156e27d451a81cf092e0e1c26f44b1919e40fc478424d8b820bbc18584ef09720e54126849592f6046481f88cc849b143424d819709e607340a9825d05a1054e569866d13e901fe211845f00fe119c126830702a5089e2118fcc82a70bbc2f781530e3212944bd85f10cd21b241138495147e23c4282830b0bba27d4569851f0a4e280224ac4a512f60f4e2be84c514ae0cf44384227844e0c2c27789f5097219b456942278b82065e1e28c430f52295c1ca82270961054e38c84a512f617c456b83dd0e3212944bd85f10caa17bc56b85ef02a501fe12685f10caa131c2f781970a4601fc56b8153948201a41e28c430a0a2ba41ca81cd096101fe291824d08ce17c426384471f6e1af434f8631075e415c569855f0a6629c40c988f1018a0f4c1e88493092a054c17e807f13ea095401a45238be2131c0cb8f8120ae111c1d09117063616542918a191426247a291c4670be2415c18d8595209e07340c981811e921ad42ec8523115a3d7c4ee45238b2a064c0c090570846148c46780c508fe3872291c49709ee05e420e8edf05fa23da1d0c4670e3217c41d790570ba6154429986690742148a299c7190b7615cc2ee84d304b61a62291ca31153e23844f38505018a05e417e85dd0a4e0a121d0c1db0741065e12685f1098e17bc1d784470d92148c5a18573032e0c9c1ec83dd1555065e2f7853320ae29c45698197206227d425c866c8a672b5c3d48a728a4709342f884230bde148c1ec845e8a472ae482b8ab6898f131c211905708bd131e23387191396129627e8fde849b1a1412684d704ba0b62126c447075e119c38c868505aa0bbc21185dd0a4e15bc2b4857305b21bf40e681d1049a117c1d0c49b072a0e82126c45f20ae2a9450e8a630642093216ac32b05aa149c7f6438b88c20e2c7228465131106e60dc91568743170428484f28327064c26385b687171194233898e86af154c339859e82ab0f447a4848902a9055e1c5835680b3055c177802b0052016418285230f6614cc1d087fb04b6222c252856110290e860168027005600a4160858104ca1b7418d906d055621f46f18cf10742377a299c4f71115148e291853309f21e9a299c6a50cd615746c687070a6620ea352c7291ea6157438385330e7d19ae2ae8d8d0e0e14cc2f7884d0c7b15ec82e405982ae0bbc3c180590e6e157431e8d8d0e0e14cc404463d89ea205a02cc1570f06016431e86670da21adc3a7405982ae1e0c1778027005218f433386690da218d435186b702b221cc016802909260164420463d8aba1b4a0abc2ef060e12b42b28c730cd618f4408874702ae20ea335c02b005a00a43cf880d106e09742b182850cce1b447ab88608c7b009c014866b0e7e1e6c40481d10232097431e466b805a00ac01483af0ac614cc1e986b30d4a45b4335828504ba201235bc02b005a13d435b46bb8af616ba319c06d024114ce01580290d75148e27a85330c25055e01380290232148c319815689ff0c5c27f46d3805600a417a919a894b00ac0168561094918ce31983af0d424552291c5230a42009c014811902ae424c31846bb8d4219948aa852d050914ce299802b005a1ade2ac84a4889f0684010837281e703cc07c8daa8017002c227469b8016424234bc00b1f151a560058f6284cf002c13346918016461a1b7c00b06dd1a360058ecc8827002c20946898016445233fc00b1ffd19ee00590608ce3002c83b464780161b4a322c00b1065094600582508c87002c64d43bf80160efa31fc00b1ff118ee005867e8c5f002c376462d80163e42011c00b0045188e2a085ae89ff062427f462196ca0c5c18a8a708c27156437f44ff89fe3f0436240e98a9214fc2a2853701d118361968fca80bf) (q (ReplayFast.packedGroup 6 0xe240f6416798e62d4205ec3af023200145b384990ade09740fb4065a0ae0c1c4bc9057060e0a044ac8225097212b482b83070502019405e866d0d921a8c16c855f116e111c1778fa7229e101447980c522e6172a05ec9e3229e27e2032c281044a12b482282d920ae0c1c1d0897b116e111c02c82ef0aca17041c58fa7031a089c1d284fd0ade16ec2af84b90932163c33684f702f21b0436486cb0d261a8c3268acf0dca060c05e852d07620ecc26085cb050617fc07b81cf02ce0aec30481f90cea01942fc40bd880a0b042c0861507a2096413882a9055a30fc05e42278502089416c838b1f4e101482b83070abe12e413288b7088e12b41d782270cda1b2435183d1018a22c2113c3af088e231406283d113e61a8c113428185b2157c11284b920ae0c1c1d0897b0932099445b8447095a15dc12d82810b760d5c1d78b430c2a1b041614357a0ae0c1c256856506ae0e9663989f086af415c12d822509720b6417785cb018a0d5a140c25b044a12e416c9057060e0e844bd82ef095a0a041d2866d0b961b04062869311e6014c7bb8282874b41444f8428184b615dc2af84990b7a0ebc30a804f0d8219b44ec8f7713f1089616c9057060e0e844bd849905de12b42b284e307a641441128ac9079e29d44fc88f30b7a0ebc2bb8563018a2b5430a81790cc60a12112d05109de159427182d920ae0c1c1d0897b0932099417784ad0b7615bc27e838b07ba0f842af825b050223ac51c89f1018a06240e784f7050a199c55886531fd21b5c11283a50d710a062dd83af0bf6185438a86630bba0a04142847105660314438857f11d10f862b7849920ae0bbc12d8ac50ac616ec1d786150cc60a1406288ee87bb159427182d920a20e2c82b830704ca0f74562808f15950f762b284e305b241441c59057060e0e844bd856f0932099425683dd10e215fc12d817913e227bc2fd84710e2a12921eec2ef0566096c0bc88c50b2627c21ecc4a10702130a1e9d05703c60ccc5f443cf84b629d20c6c4c91f4e0c840c642c393da19b455a42658742159418782651f4e160416084e3058606340c780430c921a6a141c8ad04a628f20c6c2c1031a104c08882a7008a1a6a132c26505060c4c4ae826505060c4c18a830f074212b42e083cf12ca41444b083d307aa167446943d58a1a093c5aa87df00e90f4e1898932879f415c17783a1095a159427788d313ae28bc0e884990ade09740fb8c7314550a0e141838ba0ae0c1c4ac4283a0ae0c1c25682d906ae0a0c49a4357a0ae0c1c45842d9a0ae0c1c4b8428384b6099418b9057060e0e844bd84fd0ade16ec45b844705de0a0c0629057060e0bbc2b28c7314722b1427784b90b950a0e062856304b612641d785930cc21854159828d0d9e1a7c2558c8107a109961878be920ae0c1c17788b7095a09944fc88f314ea2b04062825b0ac62b540bc828508ba198c5688ac919662aea132c30f17d222dc256826513d623945418aa3018a0a0c22e8a9284cb0c3c5f4905705de12b4130826509722724461894304a6267a132c31104c20c3c5f4905705de0e84256856509de293c4f088db14ce074424c857703ee31cc52c41f7823217ec792417f8ac61e92091cedf1e2e09ec70640df886e048a02dc30720ae016c0ed83070e16175202dd0091dde0c1c16c80df16b62d8c0bc84f712260bf42e985391c462c6c52c80c5039e05fc549825b056e016c26084f10cce12e45af864b0a122ee40fb417f860e413c18d81e50b2a464206fc2d91dde037c12d817f16f20adc2b68eef060e248c17e8923165603142c98bd720fe320a0bfc2d9092e037c2de8eef02fe0ebc58c826507aa0f84359866322da016c17e88f884cb0b640bf8eef01be2c640bc856104b63bbc496915105fa0a1433186af22da2c0a0bfc30707b20b647778a4f039e037c599849706ae199c02d82fd120d037e16c90091dde0c1c0bf85210a5214b41da83af165605e45418b11209e0c6c7f08265064e16340e68a4f06ae199c483902905fa037c7d4828086af13dc1c5417f9dde05fc595817f1dde2a0c16c84f7092e0d442238eef060e413c7f08327039a045c52783570d6a0e2e20e8ae286af10b41c38ae282ff3bbc0bf8aad0ac62a6c65388e50f4a29e20bfc2d9060e3bbc1a8831b1fc2413c0f2817f022e272427b84971632073419385630b7a111c2ca83cf194e0d5c1c584290d6a1acc35083d1018a22b420e88f886af13dc0bc84970ac615ac25d877b06ae1b0436486150d4631821a8c3070ba90b66777894285ab0c4400642d383ae2f920ffc1ff055d024e226912c800b01fc2338dec8007069c314861d0126000c002862a82a70c547fb408f8ae601fc30284670b7611241d7842709aa13642ee86410e2501fe2f7815305aa01fc16c83dd12a901fe04782d502a601fc2338719094a108c28285dd0ae615c41698aa712f61b7488b831b16ea0fdc50f906d02f23b92169c4670bb20b4c2118a7715722b8418d844915150b4e62184670bb216ec16983c51886131421182c106a244647d083d307de11242da89c687df2c3c55f83ef063641aa1e9c3e908f10b4e1c3821514e640f4540850722da2a8485989e8811f0b540a984670e32129432a808f05a614140ea85dd0ae62ba455342d385a6142416a84c5011e054c38c846707a617742b984ed1465) (ReplayFast.packedGroup 6 0xebc002427184be051437042658b120ffa131c135027233ba12fc86d059d000e10d800284b322b4062894881b303c406c423d9dea0d32117c73b05f21d72113c04100bd03e607c80fd01fe371a112c1110835087e00e801703d1085e2a7815982b213ca0fbcee51e4209ec70d41f3893215d420383ad06ce087c3538faa83db36e4733813f1a35069606281791bc5064e49d8bad137106365108980830704c40958e2a8237097408d4173826604b46e541719172276c4bb416780860114153415982e207a400b826e8237096c53740d3808a06fc02f404f84b6013a04ac1f3094224f2047c08f15a22a6c1888a5e811f023c51d831714dd023e18a831314590226189895681030c54188896c80ef15ec5f483310b5d019623684a480b33324236846b130500be08c8004804b17041d0905702b2009416085c90b1e22dc223805904ca02042569045218a0cfc198833d00ee019422e84b907aa2fa4044847f1e7e3ad47738f151e0e03f40538493035a00f42fb871f0e42183c308837b11790096256826500ca020445b845d02b212e40128461225e00ba044cbad0112023c506846d13f5023e233847313f902260b389ff08ca285a017cbad005d00de2ab8467130900be8be89430aae119c4fd4025895a056482284c9116e117482b844700b20c1c2b285c1004a00bc04780cf01a6046c0448333012a11fc23d857b0a1616bc1f48395073e017c8748015006e07a42798083184e2f546378c8b000e30fc60f80f5035a0de438840d3866a046a044c025011209ec069411b97d211fa069c089035e22dc22e81590aca023c82b8095019e00bc264844700b20c1c25685c1024a11fc23d857b0a1616bc1f48395073e017c874801503d213cc0418bdf000e2f245c28b3d179a0de4873409580861a6a044d057116e159422e808f019e12b40ac904504ca022407b80fb1bba0cd46e04089805e12b40ac9045116e117482b8307074215942e0808f0992017c00a8515072a0222047c47f08f615ec20b85ae811313242c7902308fe11ec8a7857b07ae16bc20b830321d207a42798bf101b230ea017c8b708ba3ddc23f4025916e0e6c2568159208a099482b88b70aca00942bf85af202600bc76e8f231c120ccc19a8f0f1d5206b4053839f1aaa07bc124904b011100be82b82650aca00942bf85af2026023c2568159208a00bc04a833504f63b9a04ac1590aca00942bf85af20ae0994809808f005e12b48228603010212b40ac9045097222dc032826520ae09ec77383331da206cc0538bad0492196c30b8089073e34ea017c8b720ae404c04084ad208a12e403282650b1e0e8422380590b82379470e8e21035e0ccc19a8dfd1ba2029c04a82bb05122eb403b82491be2197401e82910c1e36b41bc802f1c4d025633c865f16f607bc1cf8d02811f023c07b80fb1c3a0cd46e8408f9e46382419a80f51d5101de264808f033d009625683a104ca019404088b708ba056425c912f004a3e9c03b8094811f0f541ca811a80ef2eb44a18933126e023c49d402582b20e841bb8081095a411426484b9116e117403282650b1e415c22380590b821684809841b01d6041c0888025031a41e40c7833301a605cc03b8bad127101de45b845d20ae0c1c092806504ca163c82b88b7088e016403b40d383360a84010801d07820ee203bc0d31dfa3ca47548f2b1ca63c3c74381a506f2029c08c90e6804b22dc0ac841b0222041c075905720260e841bb912f010212b482284c90972117403282650b1e111c02c83070b8201dc1ea8395073e049404a811b004a05ca08dc50d081208ba012c0d31dfa3ca47548f2b1ca6355474381a506f2009204ac095175a283a03bc19f02e601dc04a816680ef01dc0698efd1e523c8c7548f2b034a0ccc1bc8f0f02f24262069c2ef035e046c069827b1be1046e13d8dac81a70a44877829101b2034c1da826302360caa0b9c0771dce3b747748e991dd63b1c723833306f206a41488fa31da1056645b845d0102099482b8307095a159427184ef07a605640b9819310e216942bf847908c640ac0c0832f0305064e16382c90662060402f847f0306059487641839e723d142508ee682e70f4c277856509c622dc22e808100ca099482b82ef074212b40b380950afe21c415982c702e60b2402f41738f961fa42678866812b02540c184a502e62bba0c1c7150e261a847ad903f141a280c46483a9140d05ce28185dd0d8a12942b98a8682cf16fc5078a5916be2a4c57981d109ee2bec81f4095812a085c5ab4159873622da05ec25f047902060328265074212b449e808102b2248c48e914f1eee0f4c81f88df017a23520acc4ad127a019413288b7088e41440ac811903261a143028167225e11847a4842b070e2b7a0b3c4ad127a0194132905102b2064c342860501022dac3568afe82b30204256893d00ca09941d08b5b16b2453c7bb83d3207e2a4452a80bd89722aca040c4ad127a019413288b70742020448080bd08ba2c5205ecb2503263fbc38d84a508ce2c72040c8bb00ca12b449e81d104ca22dc223905705de0e842b280bd010231cc5ac40818742415c17788b7088e099403284ad127a07442b280bd00b213f42b784990b7e097481f8563018a1a0c34086851fde3fa433286eb0c6a1c6c567828502e60ec41d984a502ce122c23681590102))) (q (ReplayFast.packedGroup 6 0x89c1f6834b04720a9216dc5a92005059623b912e802b059400a84170eea18fa161c5ef21d909be65682d103a224c20b2c1650afe1e8c199801482cb009400a841702ca069631f85ef0f0d059600a841704ae43b2032c4f50b99005603285c3082e15fc285870320ba453c28e83e509920ee434d90eb002a09ba032c4ef00ca0fac012899c80cb019418284ef20260094177816505862a540d283c3016e0b6c2f7847f22fa1fba16dc5ef119623d4291890c834b0b0c28e84fb152a059452b8065060a13bc012841705de117c1db81630a4e15840d287010e1e17bc16d834b0eea08ca16dc30f05ba111423084a50bba15cc54b42c38aae05920d2c45b1676184c49e416582ca00944df416580ca13bc8098025034a2a5428984570586059416d83c3879e130c82f42db88fe1fba161c41709de01941828a57034a2a5428984570afe0094177840508be0edc0b182c30aa2169c1a5830f05ba111423089cd094a1c543508665138e14cc4a042c3804a16b43c38232834b01941829013082e13242d183e705b6144c22b81a50a1a0c741138656834b41142648a57004a067c0d28a1f13be27a406281891bdd069652b84c9033e00941e180c5034a37bc1618a60878706945ba42db80ca168c2d4857f004a105c22f8f9f05b60f0a0b2c4610e0a16ca032c165132a01942f784ee87d717bc4ca41539eba054a0b2c06509de15fc0349013004a105c186855f02ea15842b2833f0b4e0b1c1608233006243ac34b801504de0fac7cf8403024a05940c145658ac244a41a5830f0bde25dc4a7845b001a13d44dc45618bde22e22afc0650aaf13bc20b869b0bde1dd2032ca5709de009420b85530f0e1a6c0ba802505de1e1c119912906960c3c4aa89bf12fe1b7c7f7898d139a1c6c0324553804a0c32277c99f004a13bc4ea88c3060a009448d82ef080a250c2ad8b3b0e0e1a8433289c90a6703140bc83d10a5a3ed2294c4f51279148600c8f7289df105c012891b0a52260429984ef02c614844ab800d09ea2722299c4170f161a6a294c02513a90f9e2bf910907ce4052293c2c11fb9148618785210695148e27c836c8a4316a4160823309de32e228fc089062e251a1c9c3930d211456012845e8807100c1db845e8a27009446041598a8e0562236c95b08da25b21e7c3b71ec10a2e13382aa844722fc4618af5115d00de111917d006e263a07ac0f505150016224800485bf09741e7408986220222104c0bf05bd00ae01582088987171435582dd07d6130a281c9bd0bce2c62278c4af089d13b666f814d1acd137e147828d1c95136610d8d3e89af3abc75e814f1ba112b631084ad15b20c4455644ad8c4229aa216c4d7085a04c40a38d20885b39b409d8d3088531364214842d1b9e04bc6de442d885a04f46d7442989b212b40a0842889b313646e4842d1c2513662568ead02563a320c1c4d9030639b409b8dd08307060c0a18dbe89b33a54715812b1d79135e6b18e95025a3af2269cb2101dd10be3388c3884e309c421784d31a2205346d744d3827604dc677442b892a2c8220ec13708550f4e00c816f1f0d0ece1e98ebf0766374a161c18915410276161809c87631074096812b19ed09f613e83b0898744a41a544c1886a3b12258c34711660d2a16fc06d05be0482256c14f085a04dc73243a5917e22d4457807911610cb67f8832d074912ae0b7819889430e3423d4495840213ca213c4271609047e2ad811e84fb09f46f982771bad11ce29a854b0a921912238d149174d118e612861918fd10be33782710262051c67642c3814e0b0a215c14d029e3462169c2d3207a08321f0c3ef07c23ab220fc32d06ad0ca602a841e85ab107c089834a84e309c419440e5915a22c445782d51181038607280e108563c4a216c143029204c46db43f3895e0ab21dec3bd0cf90b3e07882ce87df0fbc1f98d5b025a3a320a8c13d02a234421f7c12f02920fba1e9c3d31c5a04fc6b243b5876a10b40a3814319e9109e213842f025a33d21e0c3c11ae510b66a5813f1bf510ae1108ef0845f08bc396432b8a9615241954429826a39aa13ec3b104fa09e476442cf8522000a01dc03b059d09c63378dbd025a3402131c1130595097e138825f04c645c46d74427885e36ca20ecd17027e36d21fbcb3d17162f2c5c2812b17110fce0a381311a310fbe0a28d1e87c334bc09c8e6a87bb343c09f8daa81cb039407043b59d460ed46e243d589d60842077c3dd01de0f5467781511b9d0f761ee81450282052468043dda28a050c0a38cf887ab053c3668d2e81df34a43668dc881db03bc07641fd83fa13ca1e9c143028e34121e0c13f028633aa1dac14d1a490ece0a68d3287633b2c785827b1be90e9628981de8743393c78b82931de50e2e49a82f5128100a64be82f1127d009e014802d004e33f2181c17d02da0c0a167c03f059d03b60768d9f01e2371a1c4c28f05263bea1abc587031d0cae061863a807b00ec01e40ef81ea03ba181c49f0a9d00f601e80391ae90b6613c827b1c850a2e07c828a81db03dc07a80ed1c75027616c8d87013a3492077c0fb01de369216cc0a3013e338a167c0391aed0b0e05080a519bd0aa610c821d1ad50a862e185c508f90a1669681391cd106be0d78f0d035a3b6a0d7c1af03663b3a141c27904fa3b52074c3f301d10a060dd8198800b) (q (ReplayFast.packedGroup 6 0xdca09ec58d051504de1f08137027a053c6da43a183b6397a1b5c667074239541488f0081f303e41b5447188e230922a2c5370a8a14fc2a48f9a8b1316641d944f18afe0fec1ff44b38a760bf42b941f7955e286c556401589be005425681f6848b09140cc40f1896603c453444b38be217cc536444f8c2e194c25981331a1233941678d3c81e317bc53540a38bf206cc0518655049203c45a9865c85a71744298853707fe13c4441844e82df05bc1698245848a0682095c12d1ac1027e04f848d025510562e790950b82033c7cd805d0b12132a1bdc493082a0dec1bf8eb6827319a409c814b1b6919a667b81351a2d199e1d0828f051a39220b7c16f22d5198e34780cc89bf023c0fb43898712137c728414d9bfe35340a68f1c8cbf051c0a18cdc837b06f4087465b82a23a1232bcc551cbe3fca32ace411a1e04b471b46539b4e37a46b682cf1be919366d28de70526380211acf011e22086c6cc406b846a2d04035418f8b1a063a1f8c10b1f890f4e6e1903d07a505668c4815907e1192684791028c33069c0d98ef88777171c8ba40f781ee2bb2061c3bb04da030a308ce131dc63c722a7c5310a6e0ff21f7cd5b0c323a321f0cf1d1c0e04d474241519c6e361473f82cf1ced03ce1bc837b1e8d000e30880f307060aa400182a4827f0f841f781510a9d04ae6c58e9f1c823a9c1678ea281f303e467f812d1b7503e609f812b1a3903de07b8cf3025a36c207bc13f0256344a07ac0f501f203da315ceab0c563a2a07bcea501ee03ec6e64645882e017a320ce8b1ab204cc70840a7814e04b47488e75052638d231dc2f305fa278a318d0cd185118ae0968d58896738c46bf82cf1ce10a0e1418ddd04ee38020f7c4b303de39ba0b4c16907a518a67718e128283050479b46219e063cbc1108d9a81b7033c066901301b504de78e8e81026e37fa30ed13b0e0502b605683988c3304cc709442b872e10aa30bcdf51a8a04cc73c41f982f213dc0fc4615891a1244696814d1b9918467148eb9027e3582304c459089a2d8222bc30108ad180e17e82f3060227da2ffc63f068917e62fc85ff028e04c468a45ff9cfe04b46a545f99cc23a8c09d8d248bdb348c2f681470262345a2f6c5ed1cc517de2fb8e071d4e04fc6a945f7903a050c0a38cf68bdb04ec69345e7a14a03ba2e5c305231d16f628d85a48b6f083418645a385e6054a0c8c191137910fe004843e87630ec42d145b580f6460a2cac5ed0b2916ce05e83b88b4f2df46194315961a30a20a9c31502a61b7a0f6cc3517ce04fc5d0417383da05cc695812b19f5168e6e38d270266398a2d0c38d07450b3e05082ce8b3f14dc29f85ac8b3b3a2470681331aad165618a8a5c8b2735346ff81331d01161e0d28d468afb410425f441184aa1472155c2ab08222d32155cb691661059e0b382ab051615340ab44b399f212cc69c43dd87ba254a2bac1d720f515ce2b98a270be628922b9c5f10bde288a1c5c4930715019e03383548adb1314811456b9f42084a2afc5810b5e14e41564547849e335a1c5c4871cd9018e033806319d10bc61c582f105fe25fa229c9bf08a626ba29dc53b0abe151a2b4c1db1509159617c893a87930f24799456180b227022afc3010a75155e52f85ed14b9153e694813b1cc9151e17f88ca8a77285417e89188a67160488443c99e620f1c1e48e0e8a53053c6e6409f813e3a846c48ea51c7e0b3c74e45279cbe0aba291c53b0a8e0aaa277ce5d05263c2226bc4ef1d71100e2f788c28283135c0a08e2a87db100c1f64513925e0bfc46844fb8b02063a006c455001910364ab80811301029e6a88d0d0522350204fc40d014e027c6c8440d9d4202846c44407881a10442038a50881b292c2068a4689f30b042d241e183c20c7488844ef828238a226cc4f90a51130e80785a48917159c2a742bf857e0af402f44839e8225fa22bc8d905e629021e1c3c313a110162498cce87b3101422b848709163ae20d8c1b107b1008e0ec8022880b120c20244579e96124c75e4405891a124475d4403891a124475543ed9e6a124c75643eb8be222fa1f3c9d3130225b403c899e87bb25244a28079128d0f0e57a896a878329b43548ada877314ac590818287070f74720435384020aba154c3c11b1500562f88014854b350c6f7813f1d3d00562f9801484730c8c7f8841f22f20a9a0cbc1971ba234c40998e6c834b069411c8219043a338211cc4d919cd06960d281330472086410e8d7c8473360410d8e72834b0aa46f5821b1add065e0b58dbf025a340a0b5c13f0256348208ecbad11e1036606c85f10be62cd206cc1971665028e0518ea3014a34ba051c0a70146352a00acadb14da2abc5bf82b7099d002e012800b0eea005420b857f0a6a00cc270903b0a39002e00a854b0a6a105c2bf82db0b5a1324005863d01b205ac1f681a5070604720d2d0130a9213ac2a585430a6a10d41768335044e0e7c1fb87270c8905ae2bf835302d61bc206cd013002a15fc29a82db0b5a423c22f80b7191e313c13d8be2801715fc00a853505b616b4264840909c213ac20b80d902ca01cc0d282270472058c1a5832f21ae002a06cc01505b610242c783d7054a44bc1f6845f016e31a464780d918090a962bf80150a6a0b6c2d684c908121384275854b082e01cc22f80b70bde06942d98cd502c6) (ReplayFast.packedGroup 6 0x347205fce911aba04cc70c407d9b0633a40998d7080d743e40d24035883a33e409d8db6803f01ac01a802700fa007c30181630222190477a86030c2e04e42cd89bd0ae606040f74099a2260fba035c07d1dea00d42fe8f930c8e009c00f80150b8a1bcc7c9856b052643dc06c80c500d6227417983010be22b5a035c6171bd2086c6b64035804e01f477a801f002a17141778335061a191c0358433028e02640fe85090902026c77a841302c6063c088816f006902662e281471dea191c10684e703ba076420986f30736120405f8099052502fe134858d031e0dbc0b3409982de023c2c34035811e00d41f0406b879e1202015c05502c5009e00a80f1164246540788633017e01f459091291486148400a843908763ebc77a801f0b8a00ac863806b22061424013834480d7005421d85c500fa03c459086331dea007c01590c71f1202fc8948a430a4210e47d78911068a10442408027065e042c1f98264805718cc009912914862c840368521087210d47d78ef50b8a0cd4563806b0902026409e810f164207ac84a91130182023c015414fa22643dc79680d881e300547d7835f087610d41d140c18ace132c06084850b16038407884de80fb005403e8435029e3ebc0d2c35f0b41056626d85f313a9053e03e8633003a0d2c1a686c30412409c00a8faf09020edc2e28b210216054419782ad0812053c21583ff0a123d3c04f41518a1a45fc2048acc80fb0d2c1a6801509020edc00f85c502b209c4219845d084e0ec40d983f704e2120418681eb1f120e6c197809b0512027403e82490cba19dc0a883e90842055c02a85670d29056600a8481073e0f3a0a8c3b101ea03e42cd82ba828f14345a085570fe104de1ee83e701c211641e1410b8a7a16347a640b593a217bc4e9401f802a4294240854510fa3d8485480cd019e404c22e834d0696007c00e80b500ba0c340138567057101ae0358657046245fa074c0b30c65009e1b9848107fe027c29e917e802b009c00a81c7066e0cf41a1847f01d244f409b40e990fa34d4085801d016a03a41654145865625f2098c0a71d4904be1038662814718ac1428145025e347200ac125004e04c400a845300df0cec199825e802b04c4051802704aa04947c1814702a20d0452180150b820e0a00ac341049e095430180150b86148c0478c96802b09547c1801910d6093c037845f093624a411491130029054612a8f8301460d1c18685c100de0e7c839414784aa028c19d83330852051c29385c108bd051e29a85d30b2504c601381310666114a098c131229e11fa098c125004e42a412a80a30cc604fc1a3824f065e170c09885d30a6a033400e801703d20e542794131824a117c09f412b84fe03e2045ca0504c5009e0958027011604942c8865304bd04ae83f802681d30af423d858d0c1a0ac2051c50b08fd027e197819b0b1a0ab201ac03512a6272c4b4897d034a0f7a01ac59b00ea069401a40759bf239f40998d48806b0adc4a24027804e44a45218ef508fe170c04f8035011604948a7850b0a3a2d1423d8fdb066a0c9403a81390146174c2658365095e03a409c8029089d03a62cd8641056e18ea051c1250272180c320859b137a18241f7839509e612ac22740278116027c09283f708fe0d2c2f08035069a0c3413885c3064a1bcc04e85c90b9e109c1d881b30bbe0c8c2ec847b072a0e6c1eb8159042e009c07483e501da00ec07c859b137a17d41bd871f081e183a04fd0a9069611fc192887d047200d41a6830d011604940f1834d10fa404c23d809b082a0b4c2f6829b013e1244249812b02a100d623f808b0262107c04580a3006a049422f8270826317f4057c2950a39028e43e847f011600d4854834b04720c9443e81eb024a05bc04d847b07ae117c2f69013014602bc2cd848d137902be0578d1d028e39a2057c131027634b2051c655014602bc0a84035861608f401a408b859e022c329c33108a72d1423f408b859e11fc045841f866a2d12195c1191365022e23f834b0bc2022c167830d0b860e7c8398526859f022c167847f024a0cac2c883d38b860d2421485e11cbe0e6429a83150ba6180a195c5c3069a0d147c185e106560e0e2e9853500dd0cae77a8f83003205ec301845f222618420ffc51d1fb6149a045c65308fe022c0ff8331168907fe045847f03fe3bd419a8a43204e3fc4196841f033e114a0ffc08b059e11fc2e1834b0bc2080409281ff01ce0aba0ffc1250b260e62045c08b0b220b3c09bc12508be10a2045c34d08fe0d1452185e1059e117c0928137069a058c02a808b06560d1419290b70646170c28e81ff07a6444c30881250cb604d413b8de2859f198c85482cf0616199a167d07f0cd242a423f834b0bc242a443e820106960c9485b85c30a3a0abc1cf84091fb6015c1c1846318d230145e082cf191d19a68548667a0fe0d32329c39f1f19169e1cf84288b27117c073c0b70b4d038e07180e7003a02ec82642a18542128424a45578aea41b2229d11308be0f0607083dc827304e42c9438388a6113422c89b4854b0cc40774003813a109400183b4852703c42ab89bc811f0f04047402b81c23c4c7828ee51e8639646ce8f3d014200aa001c38300060a4c15245f980260afa1e0c4ad0be217cc1e0416982d2066a1f0ce011a9e04cc741428b994e45420a7c3530a12)))) (q (q (ReplayFast.packedGroup 6 0xfc428e408b90fa0054001826b0342022c809808d04fe04c2046d013002a21f413f80a71c7e0a3c758407d800600ec00a8fc7063e41748a7858304d6068417485851dde03dc0b9807d067a0ec4146808b92d2258c2f9896a8077022c85484810006005401d808b011a000c00a90351dea0cec20980c3003e44a42e9853906ca11fc1758fd306de132c7a8408d85ce14e42e9801e811700ec00a825f20fe120401d801504be404c0018fd7206a3f642be900f1bee007c43e85d3019a35ec1b240879c7a342c0968e3280e342d45c58c2902962f32033c5f1202d005603380150a9613ac00182e5060e01c429e843520ba11fa038c0711dea0d047ed91130bd231fa038d0a500d72e7c31340678006018c00182dd002a13842f38ef50676454a031c43500c5005600a8003086a114c031c31f08fd00560318ef52266005400182cd0ad21754035906900e2093c2a38343148644a40b1807501d6066403386c72226357c0438e571c260dac31080ab03e9021e29d8301055613bc1558feb1501019e00185d50ad244cc033407180d6018c00a807080eb0a9c835819a80e316441a2406b802a1754001856900c644cc18f80678966053a031c5e7002b000c16e8015086a114a00ac01506823bd4899800305ba0c1c01d905d229e3fc42c29033193e444c11d819f01c2064420382591c5100ee0018307003f43dc0ac80b4802b000c00a82dd08a50056852800305c2005428583f4802b0b7421a842508760b8418385c7193e418c0f083b505260874154865f09d9000e00a801f00c600ec33180670b8a000c12790a9027e10cc03885d3019a14d40354071802a00ec033801f00c6198c00190a9027e10cc12785c50c0618c4066806b803a005c0f4906280cf007c00a8003025e018c033830c80c70954001403ba14a007e00a801f000600ec03182551cbe02fc285892907e9018e001801f068200ec894833b002a0954031913d08ee180c13f864080c7000c00f8341002a46040018255049e007c1a18341007604e4894833b0c0619042ce859b016a01aa01dc00300c6217c00f8003068214841a18ef504aa1754301817b029a444c314401f80e2007c00a85a7007501c60018015003e00ec031c255164100ee12f843501dd007e001801504aa0c3400f88b3011a01c401d401f802a000c12a830d003e1174138401f802a000c12a830d0b8a10ec21a8521003e093c28580c0803f000c00a8435067a17dc19984250a4210ec12a830d0b8a007c12780c1095a145c2c4401f8006005421a8255061a148421d85c506660cf412b824f0182174428485310a724132001c01f0b2241fc001801500c6021c03a803d0bae0f4c28183e70bde0f0a01ec38d007901d600180630b4e007c00a807508ee000c198850b0f4614f41504087a29e01d600a8003017e018e0018015086a10ec00f806308ee409c2908faf056617148a7850b01162c840a8851d0972458c1ce849506e20d24833830f00ea09fc26b81490a5101d61e483ed03222c7c53d811b1ed5018e00186330026005421d801f0b8a018c1a482bf065e2c8428681d702ea19241054063800618cc2908015086a007c1988b21061617e481381bd18aa409c09b85028007007c83f801f00ea453c2c8801508ee022c0958591229e11dc21a8521201a327c0318ff120de0a6c30a800280eb007c2c8801f20fe0054078825f04e201d422e830c80fb0b540954075803e41fc078801f002a171413883f7084e097c21984311f120cc4185829302e6086404780f705320a7c245406b937a32c42ca89c080c70ce4152403d861a00ee22e916118e5009e08180e2803f00ec77a8027002a007c285803d02c601541cf85c5071a0efc0ff403d803e142c01d8ef5007a3fc4265851c807b005400f8027007611dc01e850b229e0cd419285df013610cc80290331dea17140b18055021211cc27991810956018c30181810c8201ac14d406383d60f7413f807500fa186405082492096018a01ec03d0f4614fc7b0403d866a175401e86032152026201ec50b015d00ee00f850b0a3a007c1a6834b0bbe0c94285914f004e005423b803b08660e7c01e403b8b8a21dc01d83530a4d00f62e2809b083200f428890bd06e23f6c27984ab096d018e04e8063010e33a410d8d40813b360c8858d1c807b02741fb8427076213cc0d980f501f2166c4de849303160e1401c803d043603dc0df84aa807b332c2058a50807709c425088770b8a110c29b8f9a804f03a400a801f08ee3ebc01e8371193e1b6481991331dea148421a843b0b8a453c28584cd0baa06640b1802701d607fc1ce851d03d6192488981af0c22115c13e803b1df6086c6cb403b807603b40508ee31ae503b680e871101e63b8c71240278a42171428e822d07ea0a5401340e9802a007c23b803d193e1b6477a84350876171419a832d1fe20d5c77a8335065a14847f881a10a16030488983c0807b0d342908015086a10ec7d7801f08ee17148a7850b06962be41928cd701820c340f5841101e209140748633092a192401e837101da004c0418463000e3f6c591841903461c4406cc37906fe3312060c30b20e616d2013c07b03d1007e00a8027003e02fe1cb839f223901ae34582fd03de09f200fc01f002a019e22e806a80c309fc03a807d017e01840d981ad1db101861aa806700c2) (q (ReplayFast.packedGroup 6 0x468c0c488e080b30304052918900fa00c400090c1015214f4270849b21420e7c05083370bca01cc11b8409137a2494249901a800302a429a85d300fa02a423a807d015203041cf9189014a00c4275854b0cfe018c05390fb21120bac03580852346000416281eb011630e461880590b2e240a045c0d90356124c669400189360f5405087c70116000480d40c18062000a054c07d068201f4101803100060294041802d06b202a419e90c1231201dc01c80c081cf01dc0188083005a0d64060cc93137a247c63a80c70926334c0d88c4c815302a409480a5231201f41cf8031000614f42a1833d04ae093c20480c100be041c04d8472818300c4041849b19260354492890321120f2c80d40a980fa02a487d80e68153095403e40a7806243ec05380d4814b146c03ed1ad00fa45dc0188fdb00ba058c01890df000600ec1878307097222ec4558bad116101f605490a900f902360608c530366315a045c97b119a0be4493407d80fa00c4045834c80fb02a40188003235a022c84790c11fb618048c4807d00ee01745ae808d007603bc1cf80a5010600b418680cb063a22b400b809702b611c2077c4eb073e0832054d1ad006202a4076cf4f1fb5000604183cb06fe031c249800081d313ac2db40a989c2147401880031fb601741cf81632312029401880631fb607140d186010116020c016808d16ba074c054908923661c4460f849304f6313206bc0c9088902d609283f6816307b42ed882c8153020c01680c70c35013617c81fa8063013402a8163006101360189129046646c201fc0b5010500ce54282c4806302a429e8535056a02a40e3803102260acc120803f009a14f427084eb0a96126c29a862d0066089c160833705ca08fc3b687350e5e209c3aa40a989c2147401f9127006100fe01f853d0a6a146c800403f8062002c1518031016222dc01f849b093a002c1ba804d01060d64846841b01d6070405b88771172035c0548491179a438c617403f816231fc018800b1866138428e8083093612741ba8cc706f200fc063858f005a16a464780fb18ba0a240b08c691dfe0a4460240b18062002c05882a3006102c629e853501620ad429e8535016216b484780b10062002c012834b01d213842a484eb073e423422f8009041a1a3418640e981620d2c018800b09820e7c878853d0a86106c846810708e5039e275854b061a0ccc17640b185b600c601891b0807300e40588b5c818306a40d38c6e81430f540508082806341fc018403d99b2123c66940318062038c026874d046500c6012803d0a7a14d42d581cb009a138487d8c91006246244d68073030e24242f7890a807b030401e80e381c630c42468c3281c7124420240e18926328206cc0c7010600b41ac8b81011a182c327861f21162e1431b8b88814b031c61280a5171500f6012839f009a13ac2a5845f05920b1c01e82eb010a434c117820f0fe900f6275854b06620cf41768647007902160418c2919422f6460b8b9507960212060c063009a020c016849b11fe24543a5891700b20d6c063815f0582186c85088dd030a05dc61d40b5878e0f345f0408d81b2020a03ec0b5169606b461f407781822cbc6184039807e00e45de406b8a7a150c02280b1053a11ca031d0cf21a101660418359195d01360269129009a404c02c8071014e01f4590405980b241cc026800b00b2411c0358063158e2c840f5908d011a118c041849b093a0dd406183790836041c84b800701d6020c016840900ee1c42061cc2f17be050c6634059873e030c0f684e1192201cc026800b00b1030e012839f21f60fda050cc2118522e2c04a8c38809b14f429a804d0b5d01de05080b4809b41fc026853d0a6a16442d7404d810614f4274854900ee030c026843d00d602bc32c8b2107fa437c05b8be319aa30cc60283cb09120f6c583404d8a7a14d42d585af03960e7c03880770099030e03b853d0a92152c29a8fe50a2a038203bc0c300d6038432c9095164214f429a85ab0a36038c29a80770901038e275908f041503860128062818714f42708535073e01c41fb84c1086a16ac2d785e5039600c484a8478818303fc07e8c26817f30d460e812d174102d65a58c6e809b26b48c48031030e14d429e85af066208cc0268834815f2dc461840a7862a2c346068135179902860d681a7187502764de8273162d01b6009806c8133129c42c408f8202010c128408d80d622cc031408b89c2458c28e408780ae3f6a036c055019500ee270851d22c60d2a00ac1f70bde17c45554003802a00ec2a584eb000601b41758b21007601b403ec4e11f660954847851c80db000c183803b0a7a13840019053003d018e43b80e6807701b401d8063002a000c1d383a105d501b601d8307000500ee0368063000600ec00f406d8006171c00a8305003e142c2934063802a01b400185c700c63bd459083a1060a01f41848435036a0e64898826d1f7205f419d8f8680fb000c00a8b21060a0e84373801e80c70054001807d05ba018c18f85d5003d01f62e58b2080c30184147828d1a0e38bc0968e3880c3021c1488d3f1d3604b4739403b863e0ba200ac03b002a000c82e831f0a8216141748fc71d2e09ac17681e7012e01f477a8341067e40cc0bd90a900c101f6001803b002a3f1c18f905d229e160c17485851dde142c03e808b067a) (ReplayFast.packedGroup 6 0x3e84566402d8af61e8c014c255001b003401d833706660c94191831f06760904024802d07ba146c0148f79097e160c883802106e100a625a80a707be209c15b8028805b0124006803b064a0c8c18f830f0a160094130824105e209bc3418fef0c961c3401680b7048e019405281cd009a1c8c4a08455126d01364e38455132d00b60168099138e013449e40998c2607c44a04049801a00ec050833706660c94191831f06760c3c12b9049230a118404c829b009202a44cd893707c6265a054c3dd0b7e01e422483af131624fc40d83870d6a30dc4e240a7939601e44cc404d8ab60132052c09d0aca26fa04ec94f07be26ea04cc64509850036192809900760c8c187825509b2258c4a2800d12b902661918333013a0264191896a813b00944b5403b86460c7c01d89588133174c29880990e0500ee12a80a100762bdc18f832306660cdc0528f7d04ae0094054809d1eda029a04ec03b01420cdc2d2869b0af616bc19d811500760cdc2d284b9063e0c8c19280a1014a25ec12a850b004a170c18780d1013a2be403e88b0813b059412d82971482027451c40a9804a191477f80a7926a25e41788274814b095c88c8645048d01f6199833b085201f403740998006021a01dc31f007625ec7228003116100ee192831f128e0c7c4be850103120cdc199831f067625e489b86d50c0e026412a803a81430c7c3b6833706660c94191833b01421da428780a50152029c055c7d700f21f12054c89500f2211a053c1d50312140404c86511f7a1e0489b8778814b009417a878681430c9412080a501421d92052c3230ed1028628783df0ef9027689784611452276412d857705fe047c51b4099868e0d341878ae480e307843f68070812b239c4808bad118d021e7778086811f002c20b85fe811b07440bc825d09463b02011c1dd0045012602489928117018c3f68c54810f00948a783a4810b009449f408392fe27447b4899c80373ebc00d40018002282a03ec001015901ee00083ba80ef00042934073800214ba038c0010df501b6000917e80d7000403d406580020fd2031c0011f110166000906280a30004157404b800213ca024cf671365011e4b7806512f100fe5bb8053154500f618082fd1281006e00d8021072218ba01dc1d5039e24d201cc0f90b360ec2017c02f13a900ce1c98444806314e4311402f931a26ac4aa896b09fe2732016c9970c262672015c4d30851001e226802e800300c400380550842001c01580010091001e0008049006600b400384e10a3a095c3214033807a00b6003802d21520004667808317c60f2c66c8359038200c4270849f0a3a08142cb917b164d00b60358007800200c404183590936127c0038057008a011c043802d186646d461c8879110e42740bd90df113211643aa402d800e01b40038055000200c4210802b006600fc057848f107d001e01c80312182020c01d804b18720e0401c8001005a00c424d849d179a10841e680eb0226041c613800717de06dc028837301861342025c039007b00c4076403b806200f401c80310a7a15242a185351e9e1084089803b0606435201dc001005a00ec025800101060d6425c81c109c221dc459851c807700e4016803b006200f686080388077031c000803101063d3c210803b020e19c45f58c0b079a05741be8cdb210a3332016c0011866031c01c803108323d3c1eb805f0106000401d8cd9070200b424d849f01d60434089810717c6323c60280ab036e0d8c1448291033a31a201dc0311fb500e60008031093600e4071809c807300e40008031085e30e401e80d48073000401880830936127428d91630c020dcc0718077011a26f41398b1f15ba00e41a7805106ce031c1ae8c30807333142cd8c8a805717ac0188087008e01140218001093633646348cc7167e0262000c0390056000201cc00100aa00c42108001006200e40018032807300c40438047008a010c29e8549093640dc194818710ba214c42b88590976436c8da40338bd600c404380470086126c3a187590ea61d5425d8b0a80030164854800100fa018c01d8059006213ac1cf8a8f192626f40198038800300ec1a0803b067a01f40318001006214f427085e3192601cc4de8333049e16c480b807080fb146c01dc059215200ec8d6406380b200c4860403b80fa14d42e9807d073e000429e80310e0601cc25c90df1fb60174183803b010a0c3c031408580b2000429e85490a9614d406d80c91fca021203ec07d2359021605e80be80fb117c0188fdb00ba000402c84e90a92035a02cc05900fa0d0c861834121a901f68d6805900d700c477a8fda80b314d402c85d300d501c665a8c2a80d70e7c02c800100e2138429e85e300e600c4082405980b200041cf853d09c2178c19985b100d6138429e85e3016201ca035c0310445016627080590a3a00c48b1900e80b3138428e803100760c3c00084b909c214f42f1807300b2437c183839f00c6070c05a406380c617c448a88cb097a23b2031c031123e04744674059806200ec0008fdb038a15241cf80e905ba002201cc08307aa0284070849319a62e7404a8c4c800301f48618001068602a485490d4800302a429a85d3018201f48c480390062000486080a9014a016407382c5006243048c4803901ce127c10280310936324c4de89251f26023c7fe88d70452))) (q (q (ReplayFast.packedGroup 6 0x44f41278343009e12b452180a480eb0cec00f80c7188d005600a8a9921ea2a6a033d069064e01d200bd0a9002e0d041a1833b04aa013e57b80c2807b44641e281110d2d005e144824f0686013c19d834101120034033803d002d019e012806700b5022619d83430682013c127801701120d0419d8255227a0bc204bc02512a9024e4be802512fd02261448088802f024c00b836a81270a241408f7920d23fc4044c51f0819005e1448093200a3b0c00e801701760a0404b82e71de6365411089470d8e022203cc0310a72150403c85ac809f093c02740c780060282027c28f009e0a241a08343067609e452182d9207a0daa027ca4301420cec1a180c7009e0cec1a183411f42030a027c33b06860d0406480c7009e36947d082771b41013e19d8343068203240638289051e44a4702804f004a000c70484870019013e1a0833b009e41a41278280809f0cec301824b1ef23fc402740c99bfe38341478da6818f19340638deb052236a2063c28f051a368a01ec255007a0282061c283024500d601a83ee809f1034241851f05f62562023c047009e0c0405040478ab616e42e4893505e2011c4b983ad018e453c4bc8959092e05e412d90550e39011e2e482f112ee030c897816508c2011a027c55b0b72095452b897b018e142c897914f1eee10442308959128e12e412d8577009e047c1d6897502ca25ca063c9810bde25da061c5ef130103061ec800c809b0894088804c817f11ec22184e522721202023c04712e902de0bc8942816b108c05a80a1133e11440c680b700062c6409283af0ac600dc7a48e950d661a8405f838b1cda0e7c0b583d0817f42a48948dbf05163a4a05bc125004a117c23f80371d2902d605b8423016a24bc27a899f21ca23e42e682ef0a2644fc283825502fa11a411e40b78846001205ac05b133e1144211847f08be00dc05a80b721524294331842c816f3dd44cf40b583b6141c1828fb1227e2a340a040b19faa3d4a002c02505360284183805b004a3bbc2e98531000600dc12680b101b617c40628e1505fa016c01289b3000a24fa058c5f1131609fc0bf89b2815f161400187028023010400840ab84020142053c87d202603346bd83fe814b14c4886407f9f2a06e410840558a661b74160831b00aa01fc1a581bb012216f203fc10301a601fc27c40558dba0b0418d83450a3606ec02a4091820e010a02ac4f9058201541a34049863a092c04890270091028600680a11182023c20140a1811e230c006802507d5023e006850b116a021c4608455229e023c8328f77117613d4072408f810e23042f988be8023004404740238022008a00dc011003500ce0088032813b0044322407980220722037c0110d350186008826680bf00443444057802219ea02ac0110c85012e008863e8087004402f40418466004600680110082015402b82c28083010c02080030e4d010e8a780110e4e2fa4187809d0c7a1d9400687690eda075413086b10ef101068978011001a17cc3c040138a16012a008c01100821e1c012830706a2010c2e98f830a6214e4030805700aa0c6c16587270026032c2e3816304be0d3412182e3086e0162030c307004a015402b83ab0596058c1a3404181621e1c020914f0f02015402b90ed008b17c40504041808601e439380410f1e02943cb87930f62143c17982b7099e1eb2021c0571f1a0c2c12a84c680831da4393801103d63e0c3b682f700ae015416580130242032c0228041008601bc1b580610682029c2c380aa814f0c443b240618e4e01140218061076101be393801103d63e0c02b801302420154065806f065e143c26581e280f301e43b640a58f761edc3c98025014d01e60528321013a02bc4548803004a229403c8850815f02bc058c0250f0d02be0528321015e02842f88780815f1ffc57a88a0814f2bd43d840a5808a01048c5409da29e142c287804100ae093c19281de8133158c8b24005a022045c312830f000a26f203dc07b00e5003605289c11172142c007894f001a25dc83280030801003e7bb800318ed003605289c1229e258c45c800f12760bf410a80990972029c120800d1fe20272053c0a503c6270204cc0a51382453c4b1800f0622064a007c0a51382142c45c8255229e14744b1912b12ee003c13087a310fe0c3c4a780990d060bcc656409989723fa402989bb098a0a6a007c0a5138214c47e489bf0b0626ec28582550a3a12e48a78963117225dc17d809900da003c4a74099814a27044bb85831376142c12a851d0972453c4b1809902e22b0c4a740a5814a0a6c05389af117200944df8987137213d4180836d1329029e05389a3015e261c12a911714ae258c4dd806d09fe253a057c9771172029c4d185710bb201b44a785610b45029e01289bf11720c0405381db1172095418291170a0e295c4b18319137601b44a78189132a02b67d880a9818a37a2053c025137e22e4180897704aa295c4dd806d0ade253c1b481531fde1184386905f088e184c4dc40a5853626e445c893b05fa009405287090e0e1b443508665132a00944df85591172116c0bc866d018a0a1c7da84b9056614b42bc85a4814b26fc45c8b3b13290286012829a81330c942298c76812702e4761407f80160892026c00b0841012610985fd0ae9001e08c800700fe149429686050126137426a86868077) (ReplayFast.packedGroup 6 0xb342f7800105be02046568fef0e1a1a0c7f48215065e17bc0128041004201342d240258b9212e48898613007d006e009801714ad004e2e4801e8003453c10a85c90002007a002c005008a004c01280bb1246006c5ad4025804e004e04380130a16147401280af000a170420c80031c8a187462381c3099618e41858ec5066a017403b80cf0071009e01280b50142000c0e189b68037009400d4005804a00f40148005137a02840018145024a26cc4be82f31d1e11944c5400581420c2c014803d004a17240a28005088e26f4013809303a226cc177825d05ae1a1431a86050d021a844cd8563018a0ebc0aa4005807a00a40128145000a0314042897d08962712014c03d004a46040e18c7308ba0e34177830b0a6e3d8408b80031162233c48f81d104ba0b5c34186d10c963d5c37a81f8804f0c2c04240238c26271200ac0a10027005c0018027002600ac19e83330052008c12a8257002e005428d9101084a17dc1dc83b30bb616644e9401384aa397c7c1838f0026008c014802d164200540198441006e060a019c0170005004e2e18012805b0434115402b8052008c12a8257002a44040154029802e000c0118017002a0f6414d402380520e7c01683070046005400b8003004e11740928037032d00b60169181007a0492016c023002a0e7c12f4023802a005c00182550046404c43e80290cc600b405185d30a9e09fa016c029049e095418385c1072a033410f80588053005c001801f004f00a46234023804617047fd402395d6005428c80b300460d1c03580df00f5008e28c8023072a0162011c2e30095008600b834a800b22dc002801b8006070a002c8b70baa0bbc00289931f1a265c4cd8971126e13dc046400980120004006400980aa0b0401283210036009a000c055004a008400480010619008604b85ef0032255a00dc0690642022a000c0090582005c10a8a570042000419a8a4309f500060048021002e085401682c10696295c02a802500020fec019801b087e14840be819b0abe1b0c05c8023041900ce16080010012085400c8017004200cc2d2848101ba01ba019ca570abe066c02384808003002400c800b090201a416080090042005c10a802d004a015452b800b0836041c2c0801b006a00cc156819b0a4210fc2cf838d000100ce0b680330412083201acf9503ba0184156402d80aa0064012812508be00b423f80c0805b404c005847d017a060c050402180ba015c005841a8013005c160834d001244a401840098582005c1a6802f1dea015400c8025042a00b488c83fb004200d400484810086157c04f8047832a13c2021ca43069900d677a803480430b0400b834d22323bd402a8215004200d6290819b1486157a010c2c10b4a12e488c8017069a42a40178ef5061e015401284130abe066c0b4807f00420bc41af83c9006a0252016c2c1002e0076894834c803318f40128019003a25fa00cc02d03aa2fa4187914f004a003400c896b12ca156427a808f04ba3d9200cc02d003200340ea8be9066a0ce4187914f0af61c0c2858f77002e009428e8a57097211bc894808f21521aec2a88043133a27340c482f30151010e13084611eca3bb417d84f5008611dc4d8402d8af61c0c2308be9061e453c2858f77004a00344aa894512a2156427a8261011e3bb47b2894d039a019200cc57b0e0611845f4830f229e142c7bb8017004a147452b84b900820d34177802d230a01940e6808f001a00642df804312d625744af896712b609742ae81f28087098416886830d023fa435080430752269c029894a808726640298948805b005c285851d00820d342bd84c90086295c034870317d218f40128ec508be11ec20b83fb061a029c055805a803318f4012801912fd007631e8019808e25c200bc02d04aa093c0128017003a00641978027861a00ba00cc0690032005c00e8481048e009c012851b07360e542cf805906ee07940f3815700be117a025c12700e5001e2338006807b402400240338a9a00ca017c345002a0d1a013c027202600bc12a8015007900be01382570122013c0258333002a005c00e8019049e0094240805b077a0dc41e28f790142003401784250a5611641c4846c80b709c4050404f80960ccc00a801d003201a412a84b100ee145c2cf8f61017e16cc050404b804e095c88040278b7a0076164804a8033010412b809d0b79005e1608581004e005c15685390a36138a00bc24f0582095400b8333004e007402a801504ae00640cd8509009e04945788064809f093c1608255002e0ccc013801d04ae005402a801903361424034807d0141006600c85211f06097c050403d8056028200ec0cf019a404c2aa801d0ada157a013c2570122005416080170666130a00bc2c1002a0d1c02a82550aa5005619d8343049e095c00a8079007a005c2c0905b020601bc2d28011004d005e19d801517d2009412a80170686013c89485a5097200344b585ef08b22a8c05889ea809f239446e85ef11c5005600b833b009e00548a78c470006237447185f311c1013e03a824f04aa0d041a1833b0ba6016c14d90a90be2290c02780a5202d005603a8257002e0d041a1833b002a019c081804a80eb0a6c1a080752152095457b833b049e0d0c04485f10186174c89e8163081a040c05240bb816a2722044c34100ea42a412a85d30676)) (q (ReplayFast.packedGroup 4 0x2c01b857108d6008418280a10052001c2d1801300da00d2010c00d00420c740124021807a00ac01b846b0ae20c3c01a85050bba028438a86a1075200b2008c017002200148238225069500460088005807a00ac002802100520c4c0134021808a0084002830f005e0bbc01685a5097200c402a8e970066008c050825b04a50116002803d00560b040198313062e00a40388034800b0014013c00900650016020804b006e00f401585bb04b601140138005008e1292002c03d000a00aa025c5a509720fec01e802b008a009c27e856f093215fc37b85af005a03442a8825b052e008401a804d0bba11841fc836109521b3c35f86610095013601e802b0ade126438b87150da217ec025c66d002601b401140478e2a02640164045898a01042d2403d8086453c00c803c8087417418f8c470af6031a01fc50d03ae01443f84005800a1d8a01ec005010500e6002891a806f00144d54035800a2552019c00512d500b6002899c805700144ea4029800a25fa013c00513990096002830c804700144a04021800a271a00fc005003d006e17f8942802700144da4001802600042f989690142116400d80130be6208c7f7870d0045006e17d80a0802700642f782cd0b9222740008081059a0854197801b0026005c010802f1dee026c11a40218036) (ReplayFast.packedGroup 3 0x1001e002400f40018002003400280a10006010c63b8010800b0064000c005002a007c4b6801314ae273c00089810a0e076c00583050632255c0c4800701420c04056899e8027001c002825b1286006c4cf803919461c1c33280a1002602dc4e4401386023ed2000c005001a001c00f800100d2255c2868063007e1fb401d4011800e17cc4be800112a5003e00c8043001a001c2f9897d0002254c00780a0800f0014003400ba22e0c1402440058bb2003400f85ef0009001e01e802a800b001c002801700820072003c00d00220c3c002803d0056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24612 : (runProg 6 (evenMask 217) (s24612,get4 s24612 0) p24612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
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
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h26 h64 h78 h79 h90 h96 h102 h104 h106 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u102 Z2782 102) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24612 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4366,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,(R Z5148 u106 106),Z1110,Z1110⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,⟨Z3331,Z7119,Z3331,Z3331⟩⟩,⟨⟨Z236,(R Z4670 u112 112),Z236,Z236⟩,⟨(R u26 Z1310 26),(R Z5471 u106 106),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6484,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3593,Z7343,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4862 u78 78) u106 106) u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u26 Z1519 26),(R Z5745 u103 103),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u53 Z2819 53),Z6744,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3873,Z7588,Z3873,Z3873⟩⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R (R Z4978 u15 15) u79 79),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨(R u4 Z1834 4),Z5872,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z3029 121),Z6923,(R u121 Z3029 121),(R u121 Z3029 121)⟩,(R (R Z4112 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4414,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1146,Z5186,Z1146,Z1146⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),Z6294,(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨Z3417,Z7149,Z3417,Z3417⟩⟩,⟨⟨(R u4 Z340 4),Z4724,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1378,(R Z5497 u114 114),Z1378,Z1378⟩,⟨Z2576,Z6550,Z2576,Z2576⟩,⟨Z3710,Z7429,Z3710,Z3710⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4892 u78 78) u114 114),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u96 Z1584 96),(R (R Z5772 u106 106) u112 112),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u57 Z2917 57),Z6776,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3890,Z7701,Z3890,Z3890⟩⟩,⟨⟨Z969,(R (R Z5021 u15 15) u79 79),Z969,Z969⟩,⟨(R u102 Z1968 102),Z6018,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z3086,Z7039,Z3086,Z3086⟩,Z4158⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4565 u106 106) u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1182,Z5233,Z1182,Z1182⟩,⟨Z2345,Z6362,Z2345,Z2345⟩,⟨Z3501,Z7198,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4749 u15 15) u78 78) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1427 96),(R Z5550 u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2690,Z6618,Z2690,Z2690⟩,⟨Z3775,Z7490,Z3775,Z3775⟩⟩,⟨⟨Z664,(R (R Z4919 u15 15) u79 79),Z664,Z664⟩,⟨(R u96 Z1646 96),(R Z5797 u112 112),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u121 Z2938 121),Z6813,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R (R Z4010 u78 78) u106 106),Z7791,(R (R Z4010 u78 78) u106 106),(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z5041 u15 15) u79 79) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2131 u106 106),Z6086,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7068,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4210 u103 103)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4625 u114 114),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),(R Z5301 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,Z6416,Z2401,Z2401⟩,⟨Z3550,Z7295,Z3550,Z3550⟩⟩,⟨⟨(R Z540 u79 79),(R Z4810 u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1481,(R (R Z5715 u103 103) u106 106),Z1481,Z1481⟩,⟨(R u117 Z2742 117),Z6718,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3808,Z7526,Z3808,Z3808⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4958 u15 15) u79 79),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1765,Z5835,Z1765,Z1765⟩,⟨(R u57 (R u26 Z2955 26) 57),Z6874,(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩,(R (R Z4050 u15 15) u79 79)⟩,⟨⟨(R u117 Z1064 117),Z5072,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2210,Z6150,Z2210,Z2210⟩,⟨Z3257,Z7090,Z3257,Z3257⟩,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4381 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R Z5158 u112 112),Z1119,Z1119⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,⟨Z3341,Z7125,Z3341,Z3341⟩⟩,⟨⟨(R Z254 u38 38),(R Z4682 u114 114),(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1341,Z5478,Z1341,Z1341⟩,⟨Z2461,Z6502,Z2461,Z2461⟩,⟨Z3611,Z7353,Z3611,Z3611⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4869 u78 78) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1535,(R (R Z5755 u106 106) u114 114),Z1535,Z1535⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6754,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3877,Z7623,Z3877,Z3877⟩⟩,⟨⟨Z935,(R (R (R Z5007 u15 15) u79 79) u103 103),Z935,Z935⟩,⟨(R Z1893 u38 38),Z5966,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z3039 121),Z6941,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R (R Z4118 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4514 u103 103) u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1160,Z5208,Z1160,Z1160⟩,⟨Z2318,Z6310,Z2318,Z2318⟩,⟨Z3425,Z7163,Z3425,Z3425⟩⟩,⟨⟨Z387,Z4732,Z387,Z387⟩,⟨Z1389,Z5502,Z1389,Z1389⟩,⟨Z2634,Z6570,Z2634,Z2634⟩,⟨Z3721,Z7441,Z3721,Z3721⟩⟩,⟨⟨(R Z650 u78 78),(R Z4897 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1592,(R (R Z5777 u106 106) u114 114),Z1592,Z1592⟩,⟨(R u57 Z2926 57),Z6783,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z3977 u78 78),Z7709,(R Z3977 u78 78),(R Z3977 u78 78)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5026 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2001 u40 40),Z6046,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3098,Z7044,Z3098,Z3098⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4578 u106 106),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5270 u106 106) u112 112),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2349,Z6370,Z2349,Z2349⟩,⟨Z3530,Z7217,Z3530,Z3530⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4760 u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),Z5565,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u120 Z2710 120),Z6642,(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3782,Z7501,Z3782,Z3782⟩⟩,⟨⟨Z668,(R (R (R Z4927 u15 15) u79 79) u106 106),Z668,Z668⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5804 u114 114),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u121 Z2942 121),Z6824,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R (R Z4022 u78 78) u112 112),Z7812,(R (R Z4022 u78 78) u112 112),(R (R Z4022 u78 78) u112 112)⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z5046 u15 15) u79 79) u114 114),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2149,Z6102,Z2149,Z2149⟩,⟨Z3158,Z7072,Z3158,Z3158⟩,Z4222⟩⟩,⟨⟨⟨(R u1 Z188 1),Z4638,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2406,Z6434,Z2406,Z2406⟩,⟨Z3569,Z7302,Z3569,Z3569⟩⟩,⟨⟨(R Z545 u79 79),(R Z4817 u78 78),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1497,(R Z5723 u103 103),Z1497,Z1497⟩,⟨(R u117 Z2747 117),Z6726,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3835,Z7543,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4963 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R (R Z5841 u112 112) u114 114),Z1787,Z1787⟩,⟨(R u57 Z3000 57),Z6887,(R u57 Z3000 57),(R u57 Z3000 57)⟩,(R (R Z4064 u15 15) u79 79)⟩,⟨⟨Z1070,Z5100,Z1070,Z1070⟩,⟨Z2220,Z6160,Z2220,Z2220⟩,⟨(R Z3261 u128 128),Z7097,(R Z3261 u128 128),(R Z3261 u128 128)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4393 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1127 u118 118),(R (R Z5172 u112 112) u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2254,Z6242,Z2254,Z2254⟩,⟨Z3355,Z7132,Z3355,Z3355⟩⟩,⟨⟨Z291,(R Z4692 u114 114),Z291,Z291⟩,⟨Z1349,(R Z5482 u114 114),Z1349,Z1349⟩,⟨(R u64 Z2470 64),Z6524,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3641,Z7365,Z3641,Z3641⟩⟩,⟨⟨(R u68 Z590 68),(R Z4881 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1564,(R Z5760 u106 106),Z1564,Z1564⟩,⟨(R u117 Z2845 117),Z6764,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3881,Z7643,Z3881,Z3881⟩⟩,⟨⟨Z942,(R (R (R Z5012 u15 15) u79 79) u106 106),Z942,Z942⟩,⟨(R u117 Z1914 117),Z5982,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u64 Z3058 64),Z6977,(R u64 Z3058 64),(R u64 Z3058 64)⟩,Z4130⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4546 u103 103),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1172,Z5219,Z1172,Z1172⟩,⟨Z2322,Z6330,Z2322,Z2322⟩,⟨Z3451,Z7178,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4737 u15 15) u78 78) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z5534 u103 103),Z1393,Z1393⟩,⟨Z2658,Z6585,Z2658,Z2658⟩,⟨Z3735,Z7456,Z3735,Z3735⟩⟩,⟨⟨Z656,(R (R Z4904 u15 15) u79 79),Z656,Z656⟩,⟨(R u96 Z1633 96),(R Z5786 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u121 Z2930 121),Z6790,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z3984 u78 78),Z7743,(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z5030 u15 15) u79 79) u114 114),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2091 57),Z6058,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3102,Z7055,Z3102,Z3102⟩,Z4180⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4588 u106 106),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u96 Z1219 96),Z5282,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2355,Z6394,Z2355,Z2355⟩,⟨Z3539,Z7244,Z3539,Z3539⟩⟩,⟨⟨Z493,(R Z4767 u78 78),Z493,Z493⟩,⟨Z1469,(R Z5571 u112 112),Z1469,Z1469⟩,⟨(R u53 Z2725 53),Z6678,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3787,Z7509,Z3787,Z3787⟩⟩,⟨⟨Z672,(R (R (R Z4931 u15 15) u79 79) u114 114),Z672,Z672⟩,⟨(R u65 Z1689 65),(R (R Z5817 u112 112) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2946,Z6834,Z2946,Z2946⟩,(R (R Z4026 u78 78) u114 114)⟩,⟨⟨(R u53 Z1032 53),(R (R Z5054 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2159,Z6118,Z2159,Z2159⟩,⟨(R (R Z3205 u118 118) u128 128),Z7079,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z4648,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u26 Z1291 26),Z5428,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2413,Z6454,Z2413,Z2413⟩,⟨Z3577,Z7322,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z554 4),(R Z4823 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u26 Z1505 26),(R Z5730 u103 103),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u117 Z2751 117),Z6734,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3841,Z7574,Z3841,Z3841⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5852 u112 112),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u57 Z3011 57),Z6896,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R (R Z4082 u15 15) u79 79) u106 106)⟩,⟨⟨Z1090,Z5107,Z1090,Z1090⟩,⟨Z2226,Z6178,Z2226,Z2226⟩,⟨(R u64 Z3270 64),Z7104,(R u64 Z3270 64),(R u64 Z3270 64)⟩,(R Z4344 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4398 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R Z5180 u114 114),Z1134,Z1134⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6262,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3376,Z7140,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z329 u72 72) u79 79) u103 103),Z4704,(R (R (R Z329 u72 72) u79 79) u103 103),(R (R (R Z329 u72 72) u79 79) u103 103)⟩,⟨Z1369,(R Z5492 u112 112),Z1369,Z1369⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6538,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3665,Z7408,Z3665,Z3665⟩⟩,⟨⟨Z609,(R (R Z4887 u78 78) u112 112),Z609,Z609⟩,⟨(R (R Z1574 u15 15) u32 32),(R Z5766 u106 106),(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z6769,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,⟨Z3885,Z7689,Z3885,Z3885⟩⟩,⟨⟨Z964,(R (R (R Z5016 u15 15) u79 79) u106 106),Z964,Z964⟩,⟨(R u102 Z1959 102),Z5998,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u64 Z3070 64),Z6992,(R u64 Z3070 64),(R u64 Z3070 64)⟩,(R Z4146 u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4558 u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1178,Z5227,Z1178,Z1178⟩,⟨Z2334,Z6342,Z2334,Z2334⟩,⟨Z3471,Z7189,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4744 u15 15) u78 78) u79 79) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u26 Z1410 26),(R Z5540 u103 103),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2666,Z6596,Z2666,Z2666⟩,⟨Z3741,Z7479,Z3741,Z3741⟩⟩,⟨⟨Z660,(R (R Z4913 u15 15) u79 79),Z660,Z660⟩,⟨(R u96 Z1638 96),(R Z5790 u114 114),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u121 Z2934 121),Z6796,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R Z3994 u78 78),Z7773,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩,⟨⟨(R u68 Z999 68),(R (R (R (R Z5036 u15 15) u79 79) u112 112) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2123 121),Z6068,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7059,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4186⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4604,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1235,Z5291,Z1235,Z1235⟩,⟨Z2364,Z6408,Z2364,Z2364⟩,⟨Z3545,Z7261,Z3545,Z3545⟩⟩,⟨⟨(R Z518 u15 15),(R Z4782 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1473,Z5585,Z1473,Z1473⟩,⟨(R u53 Z2731 53),Z6694,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3801,Z7517,Z3801,Z3801⟩⟩,⟨⟨Z678,(R (R Z4952 u15 15) u79 79),Z678,Z678⟩,⟨Z1712,(R Z5823 u114 114),Z1712,Z1712⟩,⟨(R u57 Z2951 57),Z6843,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4040 u78 78)⟩,⟨⟨(R u117 Z1056 117),Z5059,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2194,Z6130,Z2194,Z2194⟩,⟨Z3211,Z7084,Z3211,Z3211⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z4656 u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u26 Z1300 26),(R Z5463 u103 103),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R (R Z2448 u103 103) u112 112),Z6462,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3585,Z7333,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4858 u78 78) u103 103),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,(R (R Z5736 u103 103) u112 112),Z1509,Z1509⟩,⟨(R u53 Z2762 53),Z6738,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3861,Z7583,Z3861,Z3861⟩⟩,⟨⟨(R u26 Z882 26),(R (R (R Z4973 u15 15) u79 79) u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u4 Z1822 4),(R Z5861 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 Z3015 57),Z6914,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R (R (R Z4100 u15 15) u79 79) u114 114)⟩,⟨⟨Z1101,Z5114,Z1101,Z1101⟩,⟨Z2236,Z6194,Z2236,Z2236⟩,⟨Z3317,Z7113,Z3317,Z3317⟩,Z4358⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4368,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1113,(R Z5149 u106 106),Z1113,Z1113⟩,⟨Z2241,Z6214,Z2241,Z2241⟩,⟨Z3335,Z7120,Z3335,Z3335⟩⟩,⟨⟨Z249,(R Z4672 u112 112),Z249,Z249⟩,⟨(R u26 Z1311 26),(R Z5472 u106 106),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u64 Z2457 64),Z6493,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3594,Z7344,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4865 u78 78) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1520,(R Z5751 u103 103),Z1520,Z1520⟩,⟨(R u53 Z2820 53),Z6745,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3874,Z7593,Z3874,Z3874⟩⟩,⟨⟨Z917,(R (R (R Z5003 u15 15) u79 79) u103 103),Z917,Z917⟩,⟨(R u4 Z1838 4),Z5954,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u121 Z3036 121),Z6927,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R (R Z4113 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1151,Z5190,Z1151,Z1151⟩,⟨Z2295,Z6298,Z2295,Z2295⟩,⟨Z3420,Z7150,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z345 4),Z4726,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1379,(R Z5498 u114 114),Z1379,Z1379⟩,⟨Z2582,Z6552,Z2582,Z2582⟩,⟨Z3713,Z7430,Z3713,Z3713⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R Z4893 u78 78) u114 114),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R u96 Z1586 96),(R (R Z5773 u106 106) u112 112),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u57 Z2918 57),Z6780,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3915,Z7702,Z3915,Z3915⟩⟩,⟨⟨Z970,(R (R (R Z5022 u15 15) u79 79) u112 112),Z970,Z970⟩,⟨(R (R u102 Z1975 102) u118 118),Z6022,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3092,Z7040,Z3092,Z3092⟩,(R Z4162 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4566 u106 106) u114 114),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1185,Z5234,Z1185,Z1185⟩,⟨Z2346,Z6364,Z2346,Z2346⟩,⟨Z3503,Z7205,Z3503,Z3503⟩⟩,⟨⟨Z436,(R (R (R Z4750 u15 15) u78 78) u79 79),Z436,Z436⟩,⟨Z1429,(R Z5552 u112 112),Z1429,Z1429⟩,⟨(R Z2692 u56 56),Z6622,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3776,Z7491,Z3776,Z3776⟩⟩,⟨⟨Z665,(R (R Z4920 u15 15) u79 79),Z665,Z665⟩,⟨(R u96 Z1649 96),(R Z5800 u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2939 121),Z6814,(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨(R Z4016 u78 78),Z7792,(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z5042 u15 15) u79 79) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2141,Z6090,Z2141,Z2141⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7069,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4626 u114 114),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u57 Z1254 57),Z5304,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2402,Z6418,Z2402,Z2402⟩,⟨Z3563,Z7296,Z3563,Z3563⟩⟩,⟨⟨(R Z541 u79 79),(R Z4811 u78 78),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,(R (R Z5716 u103 103) u106 106),Z1487,Z1487⟩,⟨(R u117 Z2743 117),Z6719,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3823,Z7527,Z3823,Z3823⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u78 78) u79 79) u112 112),(R (R (R Z4959 u15 15) u79 79) u112 112),(R (R (R (R Z806 u72 72) u78 78) u79 79) u112 112),(R (R (R (R Z806 u72 72) u78 78) u79 79) u112 112)⟩,⟨Z1770,Z5836,Z1770,Z1770⟩,⟨(R u57 (R u26 Z2956 26) 57),Z6878,(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩,(R (R Z4054 u15 15) u79 79)⟩,⟨⟨(R u117 Z1065 117),Z5088,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2215,Z6154,Z2215,Z2215⟩,⟨(R Z3258 u128 128),Z7091,(R Z3258 u128 128),(R Z3258 u128 128)⟩,(R Z4326 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4382 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1124 u118 118),Z5162,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2247,Z6226,Z2247,Z2247⟩,⟨Z3351,Z7126,Z3351,Z3351⟩⟩,⟨⟨(R u102 Z264 102),(R Z4685 u114 114),(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1344,Z5479,Z1344,Z1344⟩,⟨(R u64 Z2464 64),Z6506,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3613,Z7357,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z586 68),(R Z4874 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1541 96),(R Z5756 u106 106),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6755,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3878,Z7633,Z3878,Z3878⟩⟩,⟨⟨Z938,(R (R (R Z5009 u15 15) u79 79) u103 103),Z938,Z938⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5970,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u121 Z3040 121),Z6942,(R u121 Z3040 121),(R u121 Z3040 121)⟩,(R (R Z4120 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4522 u103 103),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1161,Z5214,Z1161,Z1161⟩,⟨Z2319,Z6314,Z2319,Z2319⟩,⟨Z3427,Z7167,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4733 u15 15) u78 78) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1390,Z5506,Z1390,Z1390⟩,⟨Z2635,Z6576,Z2635,Z2635⟩,⟨Z3722,Z7448,Z3722,Z3722⟩⟩,⟨⟨Z653,(R Z4901 u78 78),Z653,Z653⟩,⟨Z1594,(R (R Z5778 u106 106) u114 114),Z1594,Z1594⟩,⟨(R u57 Z2927 57),Z6784,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z3978 u78 78),Z7715,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5027 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2083,Z6050,Z2083,Z2083⟩,⟨(R Z3099 u128 128),Z7049,(R Z3099 u128 128),(R Z3099 u128 128)⟩,Z4170⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4582 u106 106),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u96 Z1210 96),(R Z5274 u106 106),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2351,Z6374,Z2351,Z2351⟩,⟨Z3531,Z7223,Z3531,Z3531⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4761 u78 78) u112 112),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1444 u90 90),(R (R Z5566 u112 112) u114 114),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6644,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z3783,Z7502,Z3783,Z3783⟩⟩,⟨⟨Z669,(R (R Z4928 u15 15) u79 79),Z669,Z669⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5806 u114 114),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2943 121),Z6825,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z4023 u78 78) u112 112),Z7843,(R (R Z4023 u78 78) u112 112),(R (R Z4023 u78 78) u112 112)⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5048 u15 15) u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2151,Z6106,Z2151,Z2151⟩,⟨(R u64 Z3174 64),Z7073,(R u64 Z3174 64),(R u64 Z3174 64)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4642,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1279 121),Z5311,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2407,Z6440,Z2407,Z2407⟩,⟨Z3570,Z7303,Z3570,Z3570⟩⟩,⟨⟨Z546,(R Z4818 u78 78),Z546,Z546⟩,⟨Z1498,(R Z5724 u103 103),Z1498,Z1498⟩,⟨(R u117 Z2748 117),Z6727,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3837,Z7549,Z3837,Z3837⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4964 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R (R Z5842 u112 112) u114 114),Z1788,Z1788⟩,⟨(R u57 Z3001 57),Z6888,(R u57 Z3001 57),(R u57 Z3001 57)⟩,(R (R Z4066 u15 15) u79 79)⟩,⟨⟨Z1076,Z5101,Z1076,Z1076⟩,⟨Z2221,Z6162,Z2221,Z2221⟩,⟨Z3263,Z7098,Z3263,Z3263⟩,(R Z4341 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4394 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1128 u118 118),(R Z5173 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2264,Z6246,Z2264,Z2264⟩,⟨Z3357,Z7133,Z3357,Z3357⟩⟩,⟨⟨(R Z302 u15 15),Z4698,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1358,Z5487,Z1358,Z1358⟩,⟨(R u64 Z2473 64),Z6526,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3647,Z7389,Z3647,Z3647⟩⟩,⟨⟨(R u68 Z592 68),(R Z4882 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1566,(R (R Z5761 u106 106) u112 112),Z1566,Z1566⟩,⟨(R u117 Z2847 117),Z6766,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3882,Z7656,Z3882,Z3882⟩⟩,⟨⟨Z952,(R (R (R Z5013 u15 15) u79 79) u106 106),Z952,Z952⟩,⟨(R u117 Z1917 117),Z5986,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u64 Z3059 64),Z6978,(R u64 Z3059 64),(R u64 Z3059 64)⟩,Z4132⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4552 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1174,Z5220,Z1174,Z1174⟩,⟨Z2323,Z6334,Z2323,Z2323⟩,⟨Z3454,Z7179,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4740 u15 15) u78 78) u79 79) u103 103),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1394,(R (R Z5535 u103 103) u112 112),Z1394,Z1394⟩,⟨Z2660,Z6589,Z2660,Z2660⟩,⟨Z3737,Z7457,Z3737,Z3737⟩⟩,⟨⟨Z657,(R (R Z4906 u15 15) u79 79),Z657,Z657⟩,⟨(R u96 Z1634 96),(R Z5787 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 Z2931 121),Z6791,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z3990 u78 78),Z7744,(R Z3990 u78 78),(R Z3990 u78 78)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5033 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2093 57),Z6062,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3103 u128 128),Z7056,(R Z3103 u128 128),(R Z3103 u128 128)⟩,Z4181⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4596 u112 112),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u120 Z1221 120),Z5283,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2358,Z6402,Z2358,Z2358⟩,⟨Z3540,Z7245,Z3540,Z3540⟩⟩,⟨⟨(R Z514 u15 15),(R Z4769 u78 78),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1470,(R Z5574 u114 114),Z1470,Z1470⟩,⟨(R u53 Z2726 53),Z6682,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3789,Z7512,Z3789,Z3789⟩⟩,⟨⟨Z674,(R (R Z4934 u15 15) u79 79),Z674,Z674⟩,⟨(R u65 Z1698 65),(R Z5818 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2948 57),Z6835,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4028 u78 78) u114 114)⟩,⟨⟨(R u53 Z1036 53),(R (R Z5055 u15 15) u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2161,Z6122,Z2161,Z2161⟩,⟨(R (R Z3206 u118 118) u128 128),Z7080,(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z4649 u112 112) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u26 Z1293 26),Z5429,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2415,Z6456,Z2415,Z2415⟩,⟨Z3579,Z7323,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z555 4),(R Z4825 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u26 Z1506 26),(R Z5731 u103 103),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R (R u117 Z2752 117) u118 118),Z6735,(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨Z3854,Z7578,Z3854,Z3854⟩⟩,⟨⟨(R u26 Z869 26),(R (R Z4970 u15 15) u79 79),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5854 u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z3012 57),Z6897,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4092 u15 15) u79 79)⟩,⟨⟨Z1093,(R Z5108 u112 112),Z1093,Z1093⟩,⟨Z2228,Z6182,Z2228,Z2228⟩,⟨(R u64 Z3276 64),Z7107,(R u64 Z3276 64),(R u64 Z3276 64)⟩,(R Z4346 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4402,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z5182 u114 114),Z1135,Z1135⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),Z6278,(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3382,Z7141,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z332 u72 72) u79 79) u103 103),Z4706,(R (R (R Z332 u72 72) u79 79) u103 103),(R (R (R Z332 u72 72) u79 79) u103 103)⟩,⟨Z1373,(R Z5493 u112 112),Z1373,Z1373⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6540,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3682,Z7414,Z3682,Z3682⟩⟩,⟨⟨Z618,(R (R Z4888 u78 78) u112 112),Z618,Z618⟩,⟨(R u96 Z1580 96),(R Z5767 u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z6770,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,⟨Z3886,Z7692,Z3886,Z3886⟩⟩,⟨⟨Z966,(R (R (R Z5018 u15 15) u79 79) u106 106),Z966,Z966⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6002,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u64 Z3071 64),Z6997,(R u64 Z3071 64),(R u64 Z3071 64)⟩,(R Z4149 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4561 u106 106) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1179,(R Z5228 u112 112),Z1179,Z1179⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3472,Z7191,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4745 u15 15) u78 78) u79 79) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1419 u32 32),(R Z5541 u103 103),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2668,Z6602,Z2668,Z2668⟩,⟨Z3756,Z7480,Z3756,Z3756⟩⟩,⟨⟨Z661,(R (R (R Z4914 u15 15) u79 79) u112 112),Z661,Z661⟩,⟨(R u96 Z1640 96),Z5794,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u121 Z2935 121),Z6803,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R Z3996 u78 78),Z7779,(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z5037 u15 15) u79 79) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2125 121),Z6070,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7063,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,Z4188⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4610,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5292 u112 112) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2367,Z6410,Z2367,Z2367⟩,⟨Z3546,Z7275,Z3546,Z3546⟩⟩,⟨⟨Z523,(R Z4783 u78 78),Z523,Z523⟩,⟨Z1474,Z5586,Z1474,Z1474⟩,⟨(R u53 Z2732 53),Z6702,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3803,Z7518,Z3803,Z3803⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4955 u15 15) u79 79) u103 103),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1726,(R Z5827 u114 114),Z1726,Z1726⟩,⟨(R u57 Z2952 57),Z6844,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4042 u78 78)⟩,⟨⟨(R u117 Z1058 117),(R Z5066 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2196,Z6134,Z2196,Z2196⟩,⟨(R u64 Z3221 64),Z7085,(R u64 Z3221 64),(R u64 Z3221 64)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z4662 u112 112),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u26 Z1302 26),(R (R Z5466 u106 106) u112 112),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6466,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3586,Z7334,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4859 u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1510,(R (R Z5737 u103 103) u112 112),Z1510,Z1510⟩,⟨Z2806,Z6739,Z2806,Z2806⟩,⟨Z3864,Z7584,Z3864,Z3864⟩⟩,⟨⟨(R Z911 u90 90),(R (R Z4974 u15 15) u79 79),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u4 Z1827 4),(R Z5862 u114 114),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z3026 121),Z6917,(R u121 Z3026 121),(R u121 Z3026 121)⟩,(R (R Z4102 u15 15) u79 79)⟩,⟨⟨Z1105,(R Z5140 u103 103),Z1105,Z1105⟩,⟨Z2237,Z6196,Z2237,Z2237⟩,⟨Z3319,Z7114,Z3319,Z3319⟩,Z4361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4377 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,(R Z5154 u106 106),Z1114,Z1114⟩,⟨Z2242,Z6218,Z2242,Z2242⟩,⟨Z3337,Z7123,Z3337,Z3337⟩⟩,⟨⟨(R Z250 u38 38),(R Z4674 u114 114),(R Z250 u38 38),(R Z250 u38 38)⟩,⟨(R u26 Z1313 26),(R Z5474 u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2458,Z6494,Z2458,Z2458⟩,⟨Z3595,Z7349,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4866 u78 78) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1528 96),(R Z5752 u103 103),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R u53 Z2821 53),Z6746,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3875,Z7601,Z3875,Z3875⟩⟩,⟨⟨Z926,(R (R (R Z5004 u15 15) u79 79) u103 103),Z926,Z926⟩,⟨Z1871,Z5958,Z1871,Z1871⟩,⟨(R u121 Z3037 121),Z6928,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R (R Z4114 u15 15) u79 79)⟩⟩,⟨⟨⟨Z35,Z4418,Z35,Z35⟩,⟨Z1155,Z5191,Z1155,Z1155⟩,⟨Z2302,Z6302,Z2302,Z2302⟩,⟨Z3422,Z7154,Z3422,Z3422⟩⟩,⟨⟨(R u4 Z346 4),Z4728,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1384,Z5500,Z1384,Z1384⟩,⟨Z2585,Z6562,Z2585,Z2585⟩,⟨Z3715,Z7439,Z3715,Z3715⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R Z4895 u78 78),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨(R u96 Z1588 96),(R (R Z5774 u106 106) u114 114),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 Z2921 57),Z6781,(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R (R Z3974 u15 15) u78 78) u79 79),Z7707,(R (R (R Z3974 u15 15) u78 78) u79 79),(R (R (R Z3974 u15 15) u78 78) u79 79)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5023 u15 15) u79 79) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1990,Z6034,Z1990,Z1990⟩,⟨Z3093,Z7042,Z3093,Z3093⟩,(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4570 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1205 u56 56),(R Z5266 u103 103),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2347,Z6366,Z2347,Z2347⟩,⟨Z3505,Z7206,Z3505,Z3505⟩⟩,⟨⟨(R u26 Z459 26),(R Z4754 u78 78),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1430,(R Z5560 u114 114),Z1430,Z1430⟩,⟨(R u120 Z2697 120),Z6634,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3778,Z7492,Z3778,Z3778⟩⟩,⟨⟨Z666,(R (R Z4922 u15 15) u79 79),Z666,Z666⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5801 u112 112),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R u121 Z2940 121),Z6819,(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨(R Z4018 u78 78),Z7794,(R Z4018 u78 78),(R Z4018 u78 78)⟩⟩,⟨⟨(R u68 Z1012 68),(R (R (R Z5044 u15 15) u79 79) u114 114),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2145,Z6092,Z2145,Z2145⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7070,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u1 Z182 1),(R Z4628 u114 114),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1274 121),Z5305,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2403,Z6422,Z2403,Z2403⟩,⟨Z3566,Z7297,Z3566,Z3566⟩⟩,⟨⟨Z543,(R Z4812 u78 78),Z543,Z543⟩,⟨Z1495,(R Z5717 u103 103),Z1495,Z1495⟩,⟨(R u117 Z2744 117),Z6721,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3830,Z7535,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4960 u15 15) u79 79) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,Z5837,Z1773,Z1773⟩,⟨(R u121 Z2973 121),Z6879,(R u121 Z2973 121),(R u121 Z2973 121)⟩,(R (R Z4056 u15 15) u79 79)⟩,⟨⟨(R u117 Z1067 117),(R Z5095 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2216,Z6157,Z2216,Z2216⟩,⟨(R Z3259 u128 128),Z7092,(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4389,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1125 u118 118),(R Z5165 u112 112),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2248,Z6234,Z2248,Z2248⟩,⟨Z3352,Z7128,Z3352,Z3352⟩⟩,⟨⟨(R (R Z275 u72 72) u78 78),(R Z4686 u114 114),(R (R Z275 u72 72) u78 78),(R (R Z275 u72 72) u78 78)⟩,⟨Z1346,Z5480,Z1346,Z1346⟩,⟨(R u64 Z2466 64),Z6514,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3620,Z7358,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4876 u78 78) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1551 u78 78) u90 90),(R Z5758 u106 106),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6759,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3879,Z7639,Z3879,Z3879⟩⟩,⟨⟨Z940,(R (R (R Z5010 u15 15) u79 79) u103 103),Z940,Z940⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5974,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u121 Z3041 121),Z6950,(R u121 Z3041 121),(R u121 Z3041 121)⟩,Z4122⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4528 u103 103) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1163,(R Z5215 u112 112),Z1163,Z1163⟩,⟨Z2320,Z6318,Z2320,Z2320⟩,⟨Z3428,Z7168,Z3428,Z3428⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4734 u15 15) u78 78) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1391,Z5507,Z1391,Z1391⟩,⟨Z2639,Z6581,Z2639,Z2639⟩,⟨Z3729,Z7449,Z3729,Z3729⟩⟩,⟨⟨Z654,(R Z4902 u78 78),Z654,Z654⟩,⟨Z1597,(R Z5781 u106 106),Z1597,Z1597⟩,⟨(R u57 Z2928 57),Z6788,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3980 u78 78),Z7723,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5028 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u57 Z2086 57),Z6052,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3100 u128 128),Z7050,(R Z3100 u128 128),(R Z3100 u128 128)⟩,Z4172⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4585 u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u120 Z1212 120),(R Z5275 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2352,Z6382,Z2352,Z2352⟩,⟨Z3534,Z7224,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R Z4763 u78 78),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1447,(R Z5567 u112 112),Z1447,Z1447⟩,⟨(R u53 Z2722 53),Z6646,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3784,Z7503,Z3784,Z3784⟩⟩,⟨⟨Z670,(R (R Z4929 u15 15) u79 79),Z670,Z670⟩,⟨(R (R u96 Z1658 96) u128 128),Z5814,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 Z2944 121),Z6829,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z4024 u78 78) u112 112),Z7849,(R (R Z4024 u78 78) u112 112),(R (R Z4024 u78 78) u112 112)⟩⟩,⟨⟨Z1023,(R (R Z5049 u15 15) u79 79),Z1023,Z1023⟩,⟨Z2154,Z6110,Z2154,Z2154⟩,⟨Z3183,Z7077,Z3183,Z3183⟩,(R Z4226 u112 112)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4644,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2409,Z6442,Z2409,Z2409⟩,⟨Z3574,Z7304,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4819 u78 78) u112 112),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,(R (R Z5725 u103 103) u112 112),Z1499,Z1499⟩,⟨(R u117 Z2749 117),Z6732,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3839,Z7561,Z3839,Z3839⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4965 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z5845 u112 112),Z1789,Z1789⟩,⟨(R u57 Z3003 57),Z6891,(R u57 Z3003 57),(R u57 Z3003 57)⟩,(R (R Z4068 u15 15) u79 79)⟩,⟨⟨Z1082,(R Z5104 u103 103),Z1082,Z1082⟩,⟨Z2222,Z6170,Z2222,Z2222⟩,⟨(R u64 Z3265 64),Z7099,(R u64 Z3265 64),(R u64 Z3265 64)⟩,(R Z4342 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4396 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5176 u112 112),Z1129,Z1129⟩,⟨Z2266,Z6250,Z2266,Z2266⟩,⟨Z3359,Z7134,Z3359,Z3359⟩⟩,⟨⟨(R Z303 u15 15),Z4700,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1363,(R (R Z5488 u112 112) u114 114),Z1363,Z1363⟩,⟨(R Z2476 u40 40),Z6534,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3649,Z7392,Z3649,Z3649⟩⟩,⟨⟨Z595,(R (R (R Z4883 u78 78) u112 112) u114 114),Z595,Z595⟩,⟨Z1568,(R (R Z5762 u106 106) u114 114),Z1568,Z1568⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6767,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,⟨Z3883,Z7657,Z3883,Z3883⟩⟩,⟨⟨Z958,(R (R (R (R Z5014 u15 15) u79 79) u106 106) u112 112),Z958,Z958⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5990,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z3062,Z6982,Z3062,Z3062⟩,Z4134⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4556 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1176,(R Z5224 u103 103),Z1176,Z1176⟩,⟨Z2325,Z6338,Z2325,Z2325⟩,⟨Z3456,Z7183,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4741 u15 15) u78 78) u79 79) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u26 Z1396 26),(R (R Z5536 u103 103) u114 114),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2661,Z6590,Z2661,Z2661⟩,⟨Z3738,Z7458,Z3738,Z3738⟩⟩,⟨⟨Z658,(R (R Z4907 u15 15) u79 79),Z658,Z658⟩,⟨(R u96 Z1635 96),(R Z5788 u106 106),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u121 Z2932 121),Z6793,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z3992 u78 78),Z7759,(R Z3992 u78 78),(R Z3992 u78 78)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5034 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2095 57),Z6064,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3104 u128 128),Z7057,(R Z3104 u128 128),(R Z3104 u128 128)⟩,Z4182⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4598 u114 114),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5286 u114 114),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2360,Z6404,Z2360,Z2360⟩,⟨Z3542,Z7248,Z3542,Z3542⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4778 u78 78) u114 114),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1471,(R Z5576 u114 114),Z1471,Z1471⟩,⟨(R u53 Z2728 53),Z6690,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3792,Z7513,Z3792,Z3792⟩⟩,⟨⟨Z675,(R (R Z4935 u15 15) u79 79),Z675,Z675⟩,⟨(R u65 Z1700 65),(R Z5821 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2949 57),Z6836,(R u57 Z2949 57),(R u57 Z2949 57)⟩,(R Z4032 u78 78)⟩,⟨⟨(R u53 Z1038 53),(R (R Z5056 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2162,Z6126,Z2162,Z2162⟩,⟨(R (R Z3208 u118 118) u128 128),Z7082,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z4650 u112 112) u114 114),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u26 Z1296 26),Z5430,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2418,Z6458,Z2418,Z2418⟩,⟨Z3581,Z7327,Z3581,Z3581⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4852 u78 78) u103 103) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u26 Z1507 26),(R (R (R Z5732 u103 103) u112 112) u114 114),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u53 Z2758 53),Z6736,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3859,Z7579,Z3859,Z3859⟩⟩,⟨⟨(R u26 Z873 26),(R (R Z4971 u15 15) u79 79),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1815 u100 100),(R Z5855 u114 114),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u57 Z3013 57),Z6904,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R (R (R Z4096 u15 15) u79 79) u112 112)⟩,⟨⟨Z1095,Z5112,Z1095,Z1095⟩,⟨Z2232,Z6186,Z2232,Z2232⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7108,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1137,Z5184,Z1137,Z1137⟩,⟨(R (R Z2292 u100 100) u106 106),Z6282,(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3385,Z7142,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z335 4),Z4708,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1375,(R Z5494 u114 114),Z1375,Z1375⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6542,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3684,Z7418,Z3684,Z3684⟩⟩,⟨⟨Z644,(R (R Z4889 u78 78) u114 114),Z644,Z644⟩,⟨(R u96 Z1581 96),(R (R (R Z5768 u106 106) u112 112) u114 114),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z6774,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩,⟨Z3887,Z7693,Z3887,Z3887⟩⟩,⟨⟨Z967,(R (R (R Z5019 u15 15) u79 79) u106 106),Z967,Z967⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6010,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z3072,Z7005,Z3072,Z3072⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4562 u106 106) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1180,(R Z5229 u114 114),Z1180,Z1180⟩,⟨Z2342,Z6354,Z2342,Z2342⟩,⟨Z3486,Z7193,Z3486,Z3486⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4746 u15 15) u78 78) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1425 96),(R Z5548 u106 106),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2680,Z6610,Z2680,Z2680⟩,⟨Z3758,Z7483,Z3758,Z3758⟩⟩,⟨⟨Z662,(R (R (R Z4915 u15 15) u79 79) u114 114),Z662,Z662⟩,⟨(R u96 Z1643 96),Z5795,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 Z2936 121),Z6808,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R (R Z4006 u78 78) u103 103),Z7787,(R (R Z4006 u78 78) u103 103),(R (R Z4006 u78 78) u103 103)⟩⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z5039 u15 15) u79 79) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2126 121),Z6074,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7064,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,Z4194⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4612,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5296 u112 112),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u102 Z2382 102),Z6412,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3547,Z7283,Z3547,Z3547⟩⟩,⟨⟨Z529,(R (R Z4806 u78 78) u112 112),Z529,Z529⟩,⟨Z1476,(R (R (R Z5710 u103 103) u106 106) u112 112),Z1476,Z1476⟩,⟨(R u53 Z2735 53),Z6713,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3805,Z7519,Z3805,Z3805⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4956 u15 15) u79 79) u106 106),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R Z1734 u38 38),Z5830,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u57 (R u26 Z2953 26) 57),Z6851,(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩,(R Z4044 u78 78)⟩,⟨⟨(R u117 Z1059 117),Z5070,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2198,Z6138,Z2198,Z2198⟩,⟨Z3237,Z7086,Z3237,Z3237⟩,Z4250⟩⟩,⟨⟨⟨Z225,(R Z4666 u112 112),Z225,Z225⟩,⟨(R u26 Z1305 26),(R (R Z5467 u106 106) u114 114),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R (R Z2450 u79 79) u112 112),Z6474,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3589,Z7338,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4860 u78 78) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u26 Z1517 26),(R (R Z5738 u103 103) u114 114),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u53 Z2817 53),Z6740,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3866,Z7585,Z3866,Z3866⟩⟩,⟨⟨(R (R Z914 u90 90) u114 114),(R (R Z4976 u15 15) u79 79),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R u4 Z1828 4),Z5867,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z3027 121),Z6919,(R u121 Z3027 121),(R u121 Z3027 121)⟩,(R (R Z4104 u15 15) u79 79)⟩,⟨⟨Z1107,(R (R Z5141 u103 103) u112 112),Z1107,Z1107⟩,⟨Z2238,Z6198,Z2238,Z2238⟩,⟨Z3321,Z7115,Z3321,Z3321⟩,Z4362⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4378 u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1116,Z5157,Z1116,Z1116⟩,⟨Z2243,Z6222,Z2243,Z2243⟩,⟨Z3339,Z7124,Z3339,Z3339⟩⟩,⟨⟨(R Z251 u38 38),(R Z4676 u114 114),(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R u26 Z1314 26),Z5476,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u64 Z2460 64),Z6498,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3596,Z7350,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4867 u78 78) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1530 96),(R (R Z5754 u106 106) u112 112),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u53 Z2822 53),Z6751,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3876,Z7602,Z3876,Z3876⟩⟩,⟨⟨Z930,(R (R (R (R Z5005 u15 15) u79 79) u103 103) u112 112),Z930,Z930⟩,⟨(R u53 Z1885 53),Z5962,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z3038 121),Z6934,(R u121 Z3038 121),(R u121 Z3038 121)⟩,(R (R Z4116 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4420,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1156,Z5192,Z1156,Z1156⟩,⟨Z2316,Z6306,Z2316,Z2316⟩,⟨Z3424,Z7155,Z3424,Z3424⟩⟩,⟨⟨(R u4 Z351 4),Z4730,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨Z2623,Z6564,Z2623,Z2623⟩,⟨Z3718,Z7440,Z3718,Z3718⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R Z4896 u78 78),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1590,(R (R Z5776 u106 106) u114 114),Z1590,Z1590⟩,⟨(R u57 Z2922 57),Z6782,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨(R (R (R Z3976 u15 15) u78 78) u79 79),Z7708,(R (R (R Z3976 u15 15) u78 78) u79 79),(R (R (R Z3976 u15 15) u78 78) u79 79)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5024 u15 15) u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1995,Z6042,Z1995,Z1995⟩,⟨Z3094,Z7043,Z3094,Z3094⟩,(R Z4165 u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4572 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5268 u106 106),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2348,Z6368,Z2348,Z2348⟩,⟨Z3527,Z7212,Z3527,Z3527⟩⟩,⟨⟨Z462,(R (R Z4758 u78 78) u106 106),Z462,Z462⟩,⟨(R u96 Z1438 96),Z5564,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u120 Z2699 120),Z6638,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3780,Z7498,Z3780,Z3780⟩⟩,⟨⟨Z667,(R (R Z4923 u15 15) u79 79),Z667,Z667⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5802 u114 114),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u121 Z2941 121),Z6820,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R (R Z4021 u78 78) u112 112),Z7808,(R (R Z4021 u78 78) u112 112),(R (R Z4021 u78 78) u112 112)⟩⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z5045 u15 15) u79 79) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2147,Z6094,Z2147,Z2147⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7071,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,Z4220⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4632,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1276 121),Z5306,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2404,Z6430,Z2404,Z2404⟩,⟨Z3568,Z7298,Z3568,Z3568⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4816 u78 78) u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1496,(R (R Z5718 u103 103) u112 112),Z1496,Z1496⟩,⟨(R u117 Z2745 117),Z6722,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3833,Z7536,Z3833,Z3833⟩⟩,⟨⟨Z833,(R (R Z4961 u15 15) u79 79),Z833,Z833⟩,⟨Z1782,(R (R Z5838 u112 112) u114 114),Z1782,Z1782⟩,⟨(R (R (R Z2998 u90 90) u106 106) u114 114),Z6886,(R (R (R Z2998 u90 90) u106 106) u114 114),(R (R (R Z2998 u90 90) u106 106) u114 114)⟩,(R (R Z4062 u15 15) u79 79)⟩,⟨⟨(R u117 Z1069 117),Z5099,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2219,Z6158,Z2219,Z2219⟩,⟨(R Z3260 u128 128),Z7096,(R Z3260 u128 128),(R Z3260 u128 128)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u118 118),Z5171,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2253,Z6238,Z2253,Z2253⟩,⟨Z3353,Z7129,Z3353,Z3353⟩⟩,⟨⟨Z281,(R Z4690 u114 114),Z281,Z281⟩,⟨Z1347,(R Z5481 u112 112),Z1347,Z1347⟩,⟨Z2467,Z6518,Z2467,Z2467⟩,⟨Z3637,Z7359,Z3637,Z3637⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4877 u78 78) u114 114),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,(R Z5759 u106 106),Z1553,Z1553⟩,⟨(R u117 Z2843 117),Z6760,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3880,Z7640,Z3880,Z3880⟩⟩,⟨⟨Z941,(R (R (R Z5011 u15 15) u79 79) u103 103),Z941,Z941⟩,⟨(R u117 (R u102 Z1907 102) 117),Z5978,(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨Z3052,Z6967,Z3052,Z3052⟩,Z4124⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4530 u103 103) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1166,Z5217,Z1166,Z1166⟩,⟨Z2321,Z6322,Z2321,Z2321⟩,⟨Z3430,Z7175,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4736 u15 15) u78 78) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,Z5508,Z1392,Z1392⟩,⟨Z2649,Z6582,Z2649,Z2649⟩,⟨Z3733,Z7450,Z3733,Z3733⟩⟩,⟨⟨Z655,(R Z4903 u78 78),Z655,Z655⟩,⟨(R Z1605 u79 79),(R Z5782 u106 106),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u57 Z2929 57),Z6789,(R u57 Z2929 57),(R u57 Z2929 57)⟩,⟨(R Z3982 u78 78),Z7737,(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z5029 u15 15) u79 79) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2089 57),Z6054,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3101 u128 128),Z7053,(R Z3101 u128 128),(R Z3101 u128 128)⟩,Z4178⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4586 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5276 u106 106),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2354,Z6386,Z2354,Z2354⟩,⟨Z3538,Z7238,Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4765 u78 78),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1450,(R Z5570 u112 112),Z1450,Z1450⟩,⟨(R u53 Z2724 53),Z6674,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3786,Z7508,Z3786,Z3786⟩⟩,⟨⟨Z671,(R (R (R Z4930 u15 15) u79 79) u112 112),Z671,Z671⟩,⟨(R u1 Z1663 1),Z5816,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2945 121),Z6830,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R (R Z4025 u78 78) u114 114)⟩,⟨⟨(R u53 Z1027 53),(R (R Z5050 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2158,Z6114,Z2158,Z2158⟩,⟨Z3203,Z7078,Z3203,Z3203⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4646,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1282 u90 90),(R Z5424 u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨Z3575,Z7310,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4820 u78 78) u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R Z5727 u103 103),Z1500,Z1500⟩,⟨(R u117 Z2750 117),Z6733,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3840,Z7569,Z3840,Z3840⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4968 u15 15) u79 79) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,(R Z5846 u112 112),Z1805,Z1805⟩,⟨(R u57 Z3010 57),Z6892,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R (R Z4080 u15 15) u79 79) u103 103)⟩,⟨⟨Z1088,Z5106,Z1088,Z1088⟩,⟨Z2224,Z6174,Z2224,Z2224⟩,⟨(R u64 Z3267 64),Z7103,(R u64 Z3267 64),(R u64 Z3267 64)⟩,(R Z4343 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4397 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1132,(R Z5177 u112 112),Z1132,Z1132⟩,⟨Z2278,Z6254,Z2278,Z2278⟩,⟨Z3373,Z7135,Z3373,Z3373⟩⟩,⟨⟨(R (R Z328 u72 72) u79 79),Z4702,(R (R Z328 u72 72) u79 79),(R (R Z328 u72 72) u79 79)⟩,⟨Z1367,(R Z5489 u112 112),Z1367,Z1367⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6536,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3651,Z7398,Z3651,Z3651⟩⟩,⟨⟨Z599,(R (R Z4884 u78 78) u112 112),Z599,Z599⟩,⟨Z1571,(R Z5763 u106 106),Z1571,Z1571⟩,⟨(R u120 Z2892 120),Z6768,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3884,Z7688,Z3884,Z3884⟩⟩,⟨⟨Z961,(R (R (R (R Z5015 u15 15) u79 79) u106 106) u114 114),Z961,Z961⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5994,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u64 Z3069 64),Z6988,(R u64 Z3069 64),(R u64 Z3069 64)⟩,Z4136⟩⟩,⟨⟨⟨Z88,(R Z4557 u106 106),Z88,Z88⟩,⟨Z1177,(R Z5225 u106 106),Z1177,Z1177⟩,⟨Z2330,Z6340,Z2330,Z2330⟩,⟨Z3470,Z7184,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4743 u15 15) u78 78) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u26 Z1398 26),(R Z5539 u103 103),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2665,Z6594,Z2665,Z2665⟩,⟨Z3739,Z7461,Z3739,Z3739⟩⟩,⟨⟨Z659,(R (R (R Z4911 u15 15) u79 79) u106 106),Z659,Z659⟩,⟨(R u96 Z1637 96),(R Z5789 u112 112),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u121 Z2933 121),Z6795,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z3993 u78 78),Z7763,(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5035 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2121 121),Z6066,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3105,Z7058,Z3105,Z3105⟩,Z4184⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4600 u114 114),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u120 (R u96 Z1226 96) 120),Z5290,(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨Z2361,Z6406,Z2361,Z2361⟩,⟨Z3543,Z7253,Z3543,Z3543⟩⟩,⟨⟨Z517,(R Z4781 u78 78),Z517,Z517⟩,⟨Z1472,Z5584,Z1472,Z1472⟩,⟨(R u53 Z2729 53),Z6692,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3799,Z7514,Z3799,Z3799⟩⟩,⟨⟨Z677,(R (R Z4936 u15 15) u79 79),Z677,Z677⟩,⟨Z1706,(R Z5822 u112 112),Z1706,Z1706⟩,⟨(R u57 (R u26 Z2950 26) 57),Z6839,(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩,(R Z4038 u78 78)⟩,⟨⟨(R u117 Z1053 117),Z5058,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2189,Z6129,Z2189,Z2189⟩,⟨(R Z3209 u118 118),Z7083,(R Z3209 u118 118),(R Z3209 u118 118)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4654 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u26 Z1299 26),(R Z5462 u103 103),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2439,Z6460,Z2439,Z2439⟩,⟨Z3583,Z7328,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4856 u78 78) u103 103),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1508,(R (R Z5733 u103 103) u112 112),Z1508,Z1508⟩,⟨(R u53 Z2760 53),Z6737,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3860,Z7580,Z3860,Z3860⟩⟩,⟨⟨(R u26 Z879 26),(R (R (R Z4972 u15 15) u79 79) u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5856 u114 114),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u57 Z3014 57),Z6910,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R (R (R Z4098 u15 15) u79 79) u114 114)⟩,⟨⟨Z1098,Z5113,Z1098,Z1098⟩,⟨Z2233,Z6190,Z2233,Z2233⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z7109,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4410,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,Z5185,Z1139,Z1139⟩,⟨(R (R Z2293 u100 100) u112 112),Z6286,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3413,Z7145,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z339 4),Z4722,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1376,(R Z5496 u114 114),Z1376,Z1376⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6544,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3707,Z7419,Z3707,Z3707⟩⟩,⟨⟨Z645,(R (R Z4891 u78 78) u114 114),Z645,Z645⟩,⟨(R u96 Z1583 96),(R (R Z5769 u106 106) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 Z2914 57),Z6775,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3889,Z7695,Z3889,Z3889⟩⟩,⟨⟨Z968,(R (R (R Z5020 u15 15) u79 79) u106 106),Z968,Z968⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6014,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z3076,Z7038,Z3076,Z3076⟩,Z4157⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4564 u106 106) u112 112),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1181,Z5232,Z1181,Z1181⟩,⟨Z2344,Z6358,Z2344,Z2344⟩,⟨Z3500,Z7197,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4748 u15 15) u78 78) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1426 96),(R Z5549 u106 106),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2681,Z6614,Z2681,Z2681⟩,⟨Z3763,Z7484,Z3763,Z3763⟩⟩,⟨⟨Z663,(R (R Z4918 u15 15) u79 79),Z663,Z663⟩,⟨(R u96 Z1644 96),(R (R Z5796 u112 112) u114 114),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u121 Z2937 121),Z6809,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R (R Z4009 u78 78) u106 106),Z7788,(R (R Z4009 u78 78) u106 106),(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z5040 u15 15) u79 79) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u121 Z2128 121),Z6082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7065,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4198⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u72 72) u100 100),(R Z4624 u112 112),(R (R (R u68 Z174 68) u72 72) u100 100),(R (R (R u68 Z174 68) u72 72) u100 100)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5297 u112 112),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),Z6414,(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨Z3548,Z7294,Z3548,Z3548⟩⟩,⟨⟨Z535,(R (R Z4807 u78 78) u114 114),Z535,Z535⟩,⟨Z1479,(R (R (R Z5711 u103 103) u106 106) u114 114),Z1479,Z1479⟩,⟨(R u53 Z2736 53),Z6716,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3806,Z7522,Z3806,Z3806⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4957 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),Z5831,(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u57 Z2954 57),Z6852,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4046 u78 78)⟩,⟨⟨(R u117 Z1062 117),Z5071,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2207,Z6142,Z2207,Z2207⟩,⟨Z3256,Z7087,Z3256,Z3256⟩,Z4252⟩⟩,⟨⟨⟨Z228,(R Z4668 u112 112),Z228,Z228⟩,⟨(R u26 Z1308 26),(R Z5468 u106 106),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6478,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3591,Z7339,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4861 u78 78) u106 106) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u26 Z1518 26),(R (R Z5742 u103 103) u114 114),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u53 Z2818 53),Z6743,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3868,Z7586,Z3868,Z3868⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R Z4977 u15 15) u79 79),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u4 Z1833 4),Z5868,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z3028 121),Z6922,(R u121 Z3028 121),(R u121 Z3028 121)⟩,(R (R Z4110 u15 15) u79 79)⟩,⟨⟨Z1108,(R Z5147 u103 103),Z1108,Z1108⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨Z3327,Z7118,Z3327,Z3327⟩,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24612 ok24612)
