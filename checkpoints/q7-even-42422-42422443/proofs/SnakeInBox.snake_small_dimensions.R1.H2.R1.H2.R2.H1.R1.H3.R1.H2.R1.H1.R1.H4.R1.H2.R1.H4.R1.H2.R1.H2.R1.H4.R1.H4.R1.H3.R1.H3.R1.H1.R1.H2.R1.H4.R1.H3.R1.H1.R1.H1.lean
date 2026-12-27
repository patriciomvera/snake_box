import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s28570 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211577) (lf 8191201136722760400934) (lf 286725)) (node (lf 12013838499) (lf 98966650126366) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 9298122882434240004148) (lf 56630687948871) (lf 56630687948871)) (node (lf 8781695141208057757862) (lf 1022420481854636088) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (node (lf 12550791339) (lf 113262180548666) (lf 12550791339) (lf 12550791339)) (node (lf 100949364644900102929432590) (lf 9298239979323086733370) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 8191201122429109239820) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161191059) (lf 927828393717252126) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 6641602572536254922782) (lf 16174686353) (lf 16174686353)) (node (lf 122610110881991) (lf 1035953266674679908) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007157) (lf 855771900062990356) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868947) (lf 139646903238710) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150619963546) (lf 8412553061706957799468) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451407) (lf 1022407285433204758) (lf 69825364451407) (lf 69825364451407)) (node (lf 17047716080) (lf 8560289133987883630618) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 1204363) (lf 3342661) (lf 999903582692818992) (lf 1204363)) (node (lf 8412490009117514285188) (lf 102266124582956) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 1144013269855305780) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659625) (lf 124807724646468) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 11611021453) (lf 3359103) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 126457662455886) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125265038) (lf 9298239990318203011150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 855766402102116366) (lf 17114718439) (lf 17114718439))) (node (node (lf 98966046916740) (lf 1080958477495304236) (lf 98966046916740) (lf 98966046916740)) (node (lf 33538930286613) (lf 8855274911780210950174) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 1022399588180606988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147479) (lf 7231970434992514236436) (lf 8121147479) (lf 8121147479))) (node (node (lf 52228882915351) (lf 1080977169192976462) (lf 52228882915351) (lf 52228882915351)) (node (lf 16980091061) (lf 9371981911925203976236) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579551) (lf 1022418280818081818) (lf 140202699579551) (lf 140202699579551)) (node (lf 3162383) (lf 6936804522011184791584) (lf 3162383) (lf 3162383)))) (node (node (node (lf 188423) (lf 3211609) (lf 7969930291925018607676) (lf 188423)) (node (lf 1035923583082487942) (lf 119858445107246) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 125351037239350) (lf 14564335817) (lf 14564335817)) (node (lf 909355) (lf 1022435875957178438) (lf 909355) (lf 909355))) (node (node (lf 7600842263877932630150) (lf 1089590) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11142328842871013425166) (lf 131955757547606) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 1728595) (lf 138546787582036) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 7969732108252646506510) (lf 16175194289) (lf 16175194289))) (node (node (lf 963857191810515078) (lf 927840488210939956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9002857885867424645268) (lf 8855401012569777553438) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 1022399588314824718) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466033208) (lf 8560009908611962896406) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 122608365609119) (lf 138547525812308) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564861) (lf 1135002771931168814) (lf 1564861) (lf 1564861)) (node (lf 1859683) (lf 1022431475360464928) (lf 1859683) (lf 1859683)) (node (lf 3490079) (lf 8191246169420499304480) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1384583) (lf 3424615) (lf 1384583) (lf 1384583)) (node (lf 15637749927) (lf 131953475846196) (lf 15637749927) (lf 15637749927)) (node (lf 14027415749) (lf 102261024522298) (lf 14027415749) (lf 14027415749)) (node (lf 1663147) (lf 6493974566855176880140) (lf 1663147) (lf 1663147))) (node (node (lf 11879456911) (lf 786439) (lf 11879456911) (lf 11879456911)) (node (lf 1450033) (lf 17046683744) (lf 1450033) (lf 1450033)) (node (lf 5973385285) (lf 1026940568519573594) (lf 5973385285) (lf 5973385285)) (node (lf 111830139851395718072385586) (lf 936853185627815950) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780629) (lf 1144013269854748679) (lf 10805780629) (lf 10805780629)) (node (lf 12416622745) (lf 9298239963929923944478) (lf 12416622745) (lf 12416622745)) (node (lf 8389353557) (lf 1022401787740766228) (lf 8389353557) (lf 8389353557)) (node (lf 16980484285) (lf 8191246163922941165590) (lf 16980484285) (lf 16980484285))) (node (node (lf 1318945) (lf 1035953267681312868) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1144009971320422446) (lf 13356277955) (lf 13356277955)) (node (lf 9003074085041039229092) (lf 1022420480646676518) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457325) (lf 7969822192339821985828) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 286731) (lf 3359035) (lf 7969930279830390702118) (lf 286731)) (node (lf 1351717) (lf 10603888670) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 1026919677798645812) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454243941) (lf 1022425979412856888) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 6862972516324592599178) (lf 12483035194) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 114912858300559) (lf 963883576398102606) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523751535) (lf 7969930265536739541004) (lf 8523751535) (lf 8523751535))) (node (node (lf 12013756563) (lf 1134993976442454046) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 810734797969588254) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 9372026978707803340900) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 7674584206371291693076) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983952621714) (lf 963872580610506757) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 33539064504365) (lf 963864884029325356) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232641437727) (lf 1022420479572934678) (lf 52232641437727) (lf 52232641437727)) (node (lf 3547567) (lf 8560027928508030550048) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3342663) (lf 7674692312553558081592) (lf 1597587)) (node (lf 1368103) (lf 119858310889516) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 1135009369000722486) (lf 5973286981) (lf 5973286981)) (node (lf 1080992019110461608) (lf 114361960980560) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 6936768500368374268044) (lf 139651802185806) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 119853210615892) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718383) (lf 8559964868217642598414) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327059) (lf 95666437537838) (lf 30238650327059) (lf 30238650327059)) (node (lf 93091568025198314593337364) (lf 927828391100006430) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 1022408384273760268) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 972881983049498644) (lf 8523800631) (lf 8523800631))) (node (node (lf 10551960966121102983182) (lf 1135020364855738446) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 12819325103) (lf 8412526041208705155118) (lf 12819325103) (lf 12819325103)) (node (lf 1144036915261587614) (lf 1022424877887946778) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3195157) (lf 8560118000500578123808) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1237127) (lf 3539291) (lf 999913479236993104) (lf 1237127)) (node (lf 3288670247) (lf 11677925422) (lf 3288670247) (lf 3288670247)) (node (lf 6107553867) (lf 1144039658134208566) (lf 6107553867) (lf 6107553867)) (node (lf 109412288176133264657432618) (lf 1044959922079203408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1140973581) (lf 12483354682) (lf 1140973581) (lf 1140973581)) (node (lf 105015240155303) (lf 14630518874) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704933395) (lf 1026938369496318038) (lf 5704933395) (lf 5704933395)) (node (lf 16175145137) (lf 7674638246268285353998) (lf 16175145137) (lf 16175145137))) (node (node (lf 3825410071) (lf 963869282075574277) (lf 3825410071) (lf 3825410071)) (node (lf 11437512781245968695318) (lf 9298140884738121613342) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6107586587) (lf 1022408384407977998) (lf 6107586587) (lf 6107586587)) (node (lf 1024123) (lf 8191147084731138834454) (lf 1024123) (lf 1024123))) (node (node (lf 105014032031887) (lf 1135024762768031830) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 8855419035764380090414) (lf 1564833) (lf 1564833)) (node (lf 1892579) (lf 1022408385884373028) (lf 1892579) (lf 1892579)) (node (lf 3244321) (lf 8191327234213792120864) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1384581) (lf 3391851) (lf 1384581) (lf 1384581)) (node (lf 12416589993) (lf 12482723894) (lf 12416589993) (lf 12416589993)) (node (lf 14027366541) (lf 9298122885732774887482) (lf 14027366541) (lf 14027366541)) (node (lf 8389533805) (lf 7969714092754625363980) (lf 8389533805) (lf 8389533805))) (node (node (lf 14026940557) (lf 15436144742) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 138553766936676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974708232082422267924) (lf 8486529214475047567450) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007251) (lf 7969876223440722624526) (lf 2007251) (lf 2007251))) (node (node (lf 14563942553) (lf 8926167094) (lf 14563942553) (lf 14563942553)) (node (lf 11585104750433446281242) (lf 9297942734051098345516) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690034767) (lf 1022413882368851988) (lf 53332690034767) (lf 53332690034767)) (node (lf 1720444884832141422) (lf 8560289131788860375062) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10625756950164884619280) (lf 1080990363332509798) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613893) (lf 8412553066105004310580) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 1022431475763118118) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 8191201135623248773156) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506491) (lf 7231952435987167510576) (lf 77978150488493595035746308)) (node (lf 99517413499043) (lf 125354929586206) (lf 99517413499043) (lf 99517413499043)) (node (lf 127008023109831) (lf 8486529193584326639668) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500755017) (lf 1022439173552586808) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11476885643) (lf 3473785) (lf 11476885643) (lf 11476885643)) (node (lf 26941055082509) (lf 12483231802) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 9371909873022863589454) (lf 122609573945487) (lf 122609573945487)) (node (lf 7449927759) (lf 855765302590472206) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182836929063844724740) (lf 810742494416699399) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 9371756724247253647390) (lf 12148170899) (lf 12148170899)) (node (lf 118211661586583) (lf 9372026979807314968678) (lf 118211661586583) (lf 118211661586583)) (node (lf 7852564533) (lf 6789194534027151147028) (lf 7852564533) (lf 7852564533))) (node (node (lf 1302559) (lf 102263642062906) (lf 1302559) (lf 1302559)) (node (lf 1423205656064114732) (lf 8855401020266358947884) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 122610245099727) (lf 1022431474689376278) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227913) (lf 7969741125347505913888) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3178833) (lf 972881985465417784) (lf 172037)) (node (lf 88859811084653856798556166) (lf 11543707692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 126450682986550) (lf 7047159881) (lf 7047159881)) (node (lf 1080992018976014504) (lf 138003609010270) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 81605370651179753903570950) (lf 11543814188) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8707709974640019669132) (lf 15301640276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716473473078722576) (lf 126450683084884) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13577312605488510992464) (lf 6936696425724523053070) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84023517546404981246148614) (lf 963865986695086126) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 963857187447930910) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865737) (lf 124807321583628) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 6493947550754970746902) (lf 17114783975) (lf 17114783975))) (node (node (lf 88521357615247) (lf 9060483156) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114325167) (lf 1080959575597170734) (lf 17114325167) (lf 17114325167)) (node (lf 53332690018385) (lf 1022408385615937568) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326229) (lf 7969840204539308245024) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3490145) (lf 8191327254005001420868) (lf 204817)) (node (lf 3825541157) (lf 102266661453876) (lf 3825541157) (lf 3825541157)) (node (lf 1663171) (lf 1135039055815114806) (lf 1663171) (lf 1663171)) (node (lf 1941707) (lf 5903597691702104670220) (lf 1941707) (lf 1941707))) (node (node (lf 2214731789) (lf 1089620) (lf 2214731789) (lf 2214731789)) (node (lf 105015105872015) (lf 14630715482) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 1144031961552781398) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 855785093800067086) (lf 974965) (lf 974965))) (node (node (lf 5972893717) (lf 1026919680013271092) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813337) (lf 1134993975838244894) (lf 31339772813337) (lf 31339772813337)) (node (lf 122610245001371) (lf 124807321600014) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072827) (lf 855787293360226326) (lf 2072827) (lf 2072827))) (node (node (lf 122606218043535) (lf 1135026961791287386) (lf 122606218043535) (lf 122606218043535)) (node (lf 1548449) (lf 1026916380605972526) (lf 1548449) (lf 1548449)) (node (lf 57731139018789) (lf 1022424878559035428) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227941) (lf 6936768495413189017636) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1646737) (lf 3375473) (lf 1646737) (lf 1646737)) (node (lf 3154485291) (lf 14630469686) (lf 3154485291) (lf 3154485291)) (node (lf 1062963874826322060) (lf 9298140900131284402234) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 8389500973) (lf 7969732107153134878732) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 1089656) (lf 1543675923) (lf 1543675923)) (node (lf 11879702701) (lf 138553901154406) (lf 11879702701) (lf 11879702701)) (node (lf 48934106488855) (lf 9298239996915272777818) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 8560289127390813863950) (lf 2023603) (lf 2023603))) (node (node (lf 50031738740763) (lf 8926265398) (lf 50031738740763) (lf 50031738740763)) (node (lf 105016045559979) (lf 7896017206044386557996) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701911) (lf 1022424877485293588) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783967) (lf 855775199000576026) (lf 17114783967) (lf 17114783967))) (node (node (lf 10805829785) (lf 1135039055815114757) (lf 10805829785) (lf 10805829785)) (node (lf 11953940565910847266820) (lf 8855364995867386429492) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 108203214782563297027211302) (lf 1022420481317765168) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309873) (lf 8560172045895129923620) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 7969840213335401267248) (lf 1138823)) (node (lf 125905692598437) (lf 138549069316126) (lf 125905692598437) (lf 125905692598437)) (node (lf 8486466157489772093574) (lf 8855473082258443518004) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66527500738633) (lf 1022425979681292348) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390292645) (lf 117661569302606) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 1080977167783559246) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449731119) (lf 6124994650483552600078) (lf 7449731119) (lf 7449731119))) (node (node (lf 99516071190675) (lf 963864884028997637) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 1134993975837900830) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 1135039055815180400) (lf 135804116066455) (lf 135804116066455)) (node (lf 138554908639412) (lf 7231952420594004721684) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 18144022421519) (lf 113258758045774) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399665325) (lf 8855464070661142249516) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610245034143) (lf 1022405086678351898) (lf 122610245034143) (lf 122610245034143)) (node (lf 3195149) (lf 7674638256163890004000) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1220741) (lf 3424599) (lf 936853188714823740) (lf 1220741)) (node (lf 127005338427555) (lf 102266258800686) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 117655797940278) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 1022435875822960708) (lf 893003) (lf 893003))) (node (node (lf 113810124955787) (lf 12080685108) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189316623) (lf 16912449620) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595529) (lf 1135032458745249876) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312604388730732592) (lf 8191075022739054264334) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 711652314142883974) (lf 1135002772535476270) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9002857885867424759972) (lf 1144001175227105310) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297449857048) (lf 1022435872064864268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66528306077753) (lf 6789122477532624715798) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 105014166282391) (lf 8926462036) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 9297996778346138517550) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510288929) (lf 124807321747488) (lf 6510288929) (lf 6510288929)) (node (lf 3277079) (lf 936853186835775520) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598057) (lf 3424613) (lf 8560262136579375169606) (lf 598057)) (node (lf 7046897705) (lf 119858847760436) (lf 7046897705) (lf 7046897705)) (node (lf 14698537163) (lf 8855364999165921312826) (lf 14698537163) (lf 14698537163)) (node (lf 1958091) (lf 6051207673089068548108) (lf 1958091) (lf 1958091))) (node (node (lf 5436088337) (lf 14630821978) (lf 5436088337) (lf 5436088337)) (node (lf 8781442908838841073806) (lf 15435874400) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 1035945570093285462) (lf 48933972369477) (lf 48933972369477)) (node (lf 974931) (lf 855787292823355406) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 1135006071070359604) (lf 10268893333) (lf 10268893333)) (node (lf 11511025036863824265240) (lf 9298185920734395400222) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1126020317460381850) (lf 1022435872199081998) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2072701) (lf 972881983183716374) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843104918) (lf 131950321729632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855787295642878112) (lf 9371981913024715604014) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 134705812644037) (lf 1022439172210409508) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211559) (lf 6936804524210208047140) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7379454317793767374980) (lf 3482023) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11611234467) (lf 16107044918) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 8486529196882861523002) (lf 1695823) (lf 1695823)) (node (lf 16980484325) (lf 8191147079233580695564) (lf 16980484325) (lf 16980484325))) (node (node (lf 1812127763) (lf 16912539772) (lf 1812127763) (lf 1812127763)) (node (lf 11879686313) (lf 139654083887216) (lf 11879686313) (lf 11879686313)) (node (lf 103367511432038389123694614) (lf 1080989262411497568) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1859795) (lf 8191029990041315360788) (lf 1859795) (lf 1859795))) (node (node (lf 120407194820755) (lf 138546787041285) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 8486313016404165951532) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 1022439171136667668) (lf 69825498701855) (lf 69825498701855)) (node (lf 9408965512754617893054) (lf 972881983452151834) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2617548835) (lf 139646903238776) (lf 2617548835) (lf 2617548835)) (node (lf 15369576645) (lf 98964100251700) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1022431476434206768) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424567) (lf 8560081975002093977638) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155655) (lf 3227961) (lf 972881984257458214) (lf 155655)) (node (lf 11476983971) (lf 10603642910) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 8855419039062914973748) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076843046387410583718) (lf 124807321944120) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9597722763) (lf 3506547) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 12482936890) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644899552838074382) (lf 1135009369001230394) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941677) (lf 8560136003903971360780) (lf 1941677) (lf 1941677))) (node (node (lf 10403111059) (lf 981871589245796382) (lf 10403111059) (lf 10403111059)) (node (lf 8855234388183685070992) (lf 6862963501421172195358) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 135804653084887) (lf 9298194966416557129828) (lf 135804653084887) (lf 135804653084887)) (node (lf 8389599349) (lf 8191075026037589147668) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073868939) (lf 139647037456438) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224218816401005428890) (lf 8855274919476792344620) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909873183) (lf 1022408384944848918) (lf 52232909873183) (lf 52232909873183)) (node (lf 3195139) (lf 6789140497428692369440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3162439) (lf 7969930285327948841008) (lf 1335435)) (node (lf 8412526037914533249156) (lf 113261241024556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 9372080995515052818484) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 124807858864198) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 774698310208405636) (lf 3383707) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304007577765) (lf 131955220676686) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092016033906830) (lf 117655797940308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 7305586271203111387150) (lf 16040911055) (lf 16040911055))) (node (node (lf 98966248267908) (lf 94566926450732) (lf 98966248267908) (lf 98966248267908)) (node (lf 31339638464533) (lf 837756400163045406) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 1022401787203895308) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147447) (lf 7674692292762348781588) (lf 8121147447) (lf 8121147447))) (node (node (lf 52228882915343) (lf 1080977169327194190) (lf 52228882915343) (lf 52228882915343)) (node (lf 16980091053) (lf 9298239971626505338924) (lf 16980091053) (lf 16980091053)) (node (lf 140202699514015) (lf 1022420479841370138) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211535) (lf 855785095008026656) (lf 3211535) (lf 3211535)))) (node (node (node (lf 319495) (lf 3277145) (lf 8191327249606954909756) (lf 319495)) (node (lf 1035923583015338118) (lf 11677728814) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 1035953265466703926) (lf 15638077641) (lf 15638077641)) (node (lf 811083) (lf 1022439174492110918) (lf 811083) (lf 811083))) (node (node (lf 7600842271574581174406) (lf 442375) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11142328842320922066958) (lf 14362280022) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5839167571) (lf 139646433427540) (lf 5839167571) (lf 5839167571)) (node (lf 16175177961) (lf 6789149494732342476814) (lf 16175177961) (lf 16175177961))) (node (node (lf 1253401) (lf 927840488345157684) (lf 1253401) (lf 1253401)) (node (lf 31339772796967) (lf 963857189729648670) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564262040) (lf 1022401787338113038) (lf 14564262040) (lf 14564262040)) (node (lf 113643491687329514818043960) (lf 855774099220496406) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87421577519247) (lf 139646903238740) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819308721) (lf 8855401021365870575662) (lf 12819308721) (lf 12819308721)) (node (lf 827491) (lf 972865487086747680) (lf 827491) (lf 827491)) (node (lf 3522847) (lf 7969930276531855818784) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1646727) (lf 3457383) (lf 1646727) (lf 1646727)) (node (lf 11879653541) (lf 12080578612) (lf 11879653541) (lf 11879653541)) (node (lf 14027415693) (lf 1080966172667183162) (lf 14027415693) (lf 14027415693)) (node (lf 9224444023323630321834) (lf 855771899526119436) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940559) (lf 1106016) (lf 14026940559) (lf 14026940559)) (node (lf 26941189365777) (lf 126459138850916) (lf 26941189365777) (lf 26941189365777)) (node (lf 5973385237) (lf 1035947767908532314) (lf 5973385237) (lf 5973385237)) (node (lf 2023669) (lf 972881982646845454) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 102263507337270) (lf 12416393365) (lf 12416393365)) (node (lf 101716906541208) (lf 1144001175227400222) (lf 101716906541208) (lf 101716906541208)) (node (lf 8389402709) (lf 1022405086275698708) (lf 8389402709) (lf 8389402709)) (node (lf 1139548161054703804) (lf 7969930271034297679894) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 53328528793625) (lf 1080989263820882020) (lf 53328528793625) (lf 53328528793625)) (node (lf 13624729795) (lf 9372080992216517935150) (lf 13624729795) (lf 13624729795)) (node (lf 8707908163813707907236) (lf 124807321796646) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440943) (lf 855787294299750436) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 8191327237512327004198) (lf 548875)) (node (lf 55528894341157) (lf 117658348077086) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023060679) (lf 1035926877187604532) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500755045) (lf 1022431476971077688) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403045515) (lf 3408249) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 125356808634426) (lf 1417261) (lf 1417261)) (node (lf 122609573945543) (lf 8412679181188222074958) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584211023) (lf 8191327223218675843084) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 1134993976576671774) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 810734800788160542) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 1135032458745413732) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389566565) (lf 7969732111551181389844) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983952621706) (lf 1026922978548154426) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 68723570860085) (lf 1026915279752036396) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364418591) (lf 124807321665558) (lf 69825364418591) (lf 69825364418591)) (node (lf 3383707) (lf 6789149504627947126816) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3162443) (lf 7969840217733447778360) (lf 1597603)) (node (lf 30239724199971) (lf 11543511084) (lf 30239724199971) (lf 30239724199971)) (node (lf 7047028805) (lf 113255335444534) (lf 7047028805) (lf 7047028805)) (node (lf 8855486620552901755048) (lf 118760007295064) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 25840603750411) (lf 3506559) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709976289488486564) (lf 14362001492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434513) (lf 1026940568519524436) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040714415) (lf 855768601125404686) (lf 16040714415) (lf 16040714415))) (node (node (lf 47832447049751) (lf 837765197128482862) (lf 47832447049751) (lf 47832447049751)) (node (lf 101716973740197) (lf 8855364983772758523934) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426882133) (lf 1022413881831981068) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 999903580813770772) (lf 7986798679) (lf 7986798679))) (node (node (lf 10551960966121102950414) (lf 119855693643860) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 12819325087) (lf 9297969756748374245422) (lf 12819325087) (lf 12819325087)) (node (lf 6510338137) (lf 1022439171539320858) (lf 6510338137) (lf 6510338137)) (node (lf 3227925) (lf 855787294031314976) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1368199) (lf 3318163) (lf 999917877283504216) (lf 1368199)) (node (lf 3825541159) (lf 138550143057966) (lf 3825541159) (lf 3825541159)) (node (lf 5302214667) (lf 1080990361923141686) (lf 5302214667) (lf 5302214667)) (node (lf 1958125) (lf 1022439175700070488) (lf 1958125) (lf 1958125))) (node (node (lf 2214731791) (lf 13825064965) (lf 2214731791) (lf 2214731791)) (node (lf 97318524477583) (lf 125358956118106) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 1035945568885276758) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 7969786151448175050766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5972893719) (lf 963869285229969460) (lf 5972893719) (lf 5972893719)) (node (lf 11437512780695877238806) (lf 9371927861033094037534) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 1022413881966198798) (lf 52232909905947) (lf 52232909905947)) (node (lf 1040507) (lf 855785094336938006) (lf 1040507) (lf 1040507))) (node (node (lf 122606218076303) (lf 1135024762902249558) (lf 122606218076303) (lf 122606218076303)) (node (lf 12685090993) (lf 9298140893534214635566) (lf 12685090993) (lf 12685090993)) (node (lf 1859779) (lf 1022418281489170468) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 8560262115688654241824) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1646725) (lf 3457387) (lf 1646725) (lf 1646725)) (node (lf 15637815465) (lf 13825065014) (lf 15637815465) (lf 15637815465)) (node (lf 15906513037) (lf 9371909862027747311674) (lf 15906513037) (lf 15906513037)) (node (lf 7584194605) (lf 6789140486433576091660) (lf 7584194605) (lf 7584194605))) (node (node (lf 14027071633) (lf 16107217008) (lf 14027071633) (lf 14027071633)) (node (lf 91882494582086001678942224) (lf 139653278580836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1761367) (lf 9298185953719744233562) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 7969930266636251168782) (lf 2007219) (lf 2007219))) (node (node (lf 14564139161) (lf 9060384822) (lf 14564139161) (lf 14564139161)) (node (lf 11585104750433446215706) (lf 810742494550982700) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 69825498701915) (lf 1022418280415428628) (lf 69825498701915) (lf 69825498701915)) (node (lf 1720444884832141406) (lf 6493974574551758274586) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 1297089471455674392) (lf 1135033558861054054) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 55531042054213) (lf 8855274923874838855732) (lf 55531042054213) (lf 55531042054213)) (node (lf 57731273252903) (lf 972868785621631014) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211569) (lf 936853187104210980) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3522875) (lf 8560118009296671146032) (lf 1138821)) (node (lf 125905692565667) (lf 126454441230366) (lf 125905692565667) (lf 125905692565667)) (node (lf 7896134315035445444742) (lf 8855464075059188760628) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 1044959920468590648) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 33538393350157) (lf 138550948364346) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 981897974907617358) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927727) (lf 7305577264003856629774) (lf 7449927727) (lf 7449927727))) (node (node (lf 10182981044251920580612) (lf 94566925910060) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550824099) (lf 86867056181278) (lf 12550824099) (lf 12550824099)) (node (lf 135804653068487) (lf 1135033558257041510) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980549861) (lf 6936768486617095995412) (lf 16980549861) (lf 16980549861))) (node (node (lf 18144022454295) (lf 1135009369605242938) (lf 18144022454295) (lf 18144022454295)) (node (lf 12685107381) (lf 963864886311043116) (lf 12685107381) (lf 12685107381)) (node (lf 140202699612375) (lf 1022435872735952918) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260681) (lf 8560036935707285307424) (lf 3260681) (lf 3260681)))) (node (node (node (lf 303109) (lf 3244369) (lf 999903583229689912) (lf 303109)) (node (lf 88859811120682653817520134) (lf 138550008840236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 138546787287094) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 127558584090728) (lf 909421) (lf 909421))) (node (node (lf 81605370723237347941498886) (lf 11543830572) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8707709976289488437388) (lf 15435874388) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448521) (lf 138546787385428) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510992432) (lf 855771899660337166) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517546408279848181766) (lf 1026916381478387758) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 134702591025301) (lf 86867861733406) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865689) (lf 1022424876948422668) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114783959) (lf 855768601662275606) (lf 17114783959) (lf 17114783959))) (node (node (lf 105014166282395) (lf 125353251864660) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325151) (lf 1135002771930923054) (lf 17114325151) (lf 17114325151)) (node (lf 53332690018337) (lf 1022413883174158368) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162391) (lf 8191201133424225517600) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3514795) (lf 7969930297422576746566) (lf 335889)) (node (lf 7046766629) (lf 113261777895476) (lf 7046766629) (lf 7046766629)) (node (lf 1794251) (lf 138546787582006) (lf 1794251) (lf 1794251)) (node (lf 1941675) (lf 6051171644292049518604) (lf 1941675) (lf 1941675))) (node (node (lf 3288473613) (lf 688135) (lf 3288473613) (lf 3288473613)) (node (lf 131403384938639) (lf 138553095848026) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698569923) (lf 8486529212276024311894) (lf 14698569923) (lf 14698569923)) (node (lf 958547) (lf 7305739393590442262542) (lf 958547) (lf 958547))) (node (node (lf 3825475609) (lf 1035926879268028468) (lf 3825475609) (lf 3825475609)) (node (lf 66524279136309) (lf 1144001175227203614) (lf 66524279136309) (lf 66524279136309)) (node (lf 1126021967331868874) (lf 1022424877082640398) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2089211) (lf 7969840199041750106134) (lf 2089211) (lf 2089211))) (node (node (lf 122608365592719) (lf 1135026961925505114) (lf 122608365592719) (lf 122608365592719)) (node (lf 1515697) (lf 9371972905825460846638) (lf 1515697) (lf 1515697)) (node (lf 107598678076773038304280644) (lf 1022425978070679588) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260709) (lf 7969786163542802956324) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1384601) (lf 3408241) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 786486) (lf 3959791659) (lf 3959791659)) (node (lf 129756332376204) (lf 1080966172667281466) (lf 129756332376204) (lf 129756332376204)) (node (lf 16175177957) (lf 8191093036038052151308) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 983047) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849709) (lf 139653412798566) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 1135026961187274842) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 5903633724897170210836) (lf 2056419) (lf 2056419))) (node (node (lf 50031738707979) (lf 125353251864630) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559963) (lf 8043591158634331406380) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690001951) (lf 1022425976996937748) (lf 53332690001951) (lf 53332690001951)) (node (lf 17114783935) (lf 855780696558796826) (lf 17114783935) (lf 17114783935))) (node (node (lf 10805829777) (lf 1135039056419192944) (lf 10805829777) (lf 10805829777)) (node (lf 13490495683) (lf 9298086853637220974644) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777095) (lf 124807321878576) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 8560226089090658467876) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 8191201142220318539824) (lf 1204359)) (node (lf 125906229469349) (lf 139648580960286) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 9298194940028278063156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 1022431477239513148) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 97318390292621) (lf 119860592590926) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191291231262545068174) (lf 1135020364117311566) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 6493929531958414721038) (lf 16175194343) (lf 16175194343))) (node (node (lf 810731505810817156) (lf 981879285692973100) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579237) (lf 1144001175226859550) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 124807724097604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023543) (lf 7674674278363839266836) (lf 2023543) (lf 2023543))) (node (node (lf 52229017165847) (lf 981897977524863054) (lf 52229017165847) (lf 52229017165847)) (node (lf 139100906021045) (lf 9298185928430976794668) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612319) (lf 1022407285701640218) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244301) (lf 7969786161343779700768) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1351813) (lf 3473751) (lf 972881985733853244) (lf 1351813)) (node (lf 783718705347707014) (lf 113261375242286) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 1135024762163740726) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 1022439174357893188) (lf 892971) (lf 892971))) (node (node (lf 113811198828687) (lf 12080021511) (lf 113811198828687) (lf 113811198828687)) (node (lf 61026184060967) (lf 17046683732) (lf 61026184060967) (lf 61026184060967)) (node (lf 16174948553) (lf 1080990361923141716) (lf 16174948553) (lf 16174948553)) (node (lf 16175194345) (lf 8560009904213916385294) (lf 16175194345) (lf 16175194345))) (node (node (lf 7895918115861830975622) (lf 1144009971924451374) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9002857885867424759956) (lf 8043744273325080887326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564376776) (lf 1022439170599796748) (lf 14564376776) (lf 14564376776)) (node (lf 66527500640313) (lf 6936696430122569564182) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 122606352326807) (lf 138546787287045) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551768223) (lf 9371783754641110941742) (lf 140200551768223) (lf 140200551768223)) (node (lf 6510223393) (lf 138001461280800) (lf 6510223393) (lf 6510223393)) (node (lf 3293463) (lf 972881983854805024) (lf 3293463) (lf 3293463)))) (node (node (node (lf 79791760605869320014184452) (lf 3457381) (lf 8191327260602071187536) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 12080382004) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 9298086856935755857978) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 6789077436038792790028) (lf 1958059) (lf 1958059))) (node (node (lf 5436219409) (lf 14630838362) (lf 5436219409) (lf 5436219409)) (node (lf 8781505959783715651726) (lf 16107044960) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369429) (lf 9298239994716249522262) (lf 48933972369429) (lf 48933972369429)) (node (lf 974899) (lf 7969840194643703595022) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 1135006071204577332) (lf 10805780631) (lf 10805780631)) (node (lf 11511308765289750265880) (lf 9371972897029367824414) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956382669815962) (lf 1022439170734014478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389500989) (lf 999903580947988502) (lf 8389500989) (lf 8389500989))) (node (node (lf 8191210140627843104910) (lf 8926462048) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4765294659) (lf 9298239972726016966702) (lf 4765294659) (lf 4765294659)) (node (lf 128108474179749) (lf 1044959919126413348) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 855785095276462116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 12550774955) (lf 983094) (lf 12550774955) (lf 12550774955)) (node (lf 44535523106831) (lf 8855464078357723643962) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941733) (lf 8560081960708442816524) (lf 1941733) (lf 1941733))) (node (node (lf 10134659219) (lf 17046741118) (lf 10134659219) (lf 10134659219)) (node (lf 11879686289) (lf 16912449656) (lf 11879686289) (lf 11879686289)) (node (lf 122610110882003) (lf 1080990361923141728) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 102815008776331) (lf 138547391594550) (lf 102815008776331) (lf 102815008776331)) (node (lf 102816351084699) (lf 9371756731943835041836) (lf 102816351084699) (lf 102816351084699)) (node (lf 52232909938767) (lf 1044959918052671508) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089213) (lf 999903581216423962) (lf 2089213) (lf 2089213))) (node (node (lf 2885984291) (lf 1144052852743716988) (lf 2885984291) (lf 2885984291)) (node (lf 1026930679425286276) (lf 1135006070466052148) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 1022435874480783408) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473719) (lf 855785095410679846) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286727) (lf 3277113) (lf 999903582021730342) (lf 286727)) (node (lf 12013887651) (lf 102265185058846) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 9298140896832749518900) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 882806688678707256) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403029131) (lf 3539315) (lf 10403029131) (lf 10403029131)) (node (lf 12550758563) (lf 117660227125306) (lf 12550758563) (lf 12550758563)) (node (lf 114912858300615) (lf 1144016568390189114) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 936853185493598220) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 86870479077406) (lf 12013723795) (lf 12013723795)) (node (lf 1466419) (lf 774706005379743774) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 9371981942711529554020) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121131109) (lf 6493992585651732906004) (lf 8121131109) (lf 8121131109))) (node (node (lf 837756402512576650) (lf 927843786880041018) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 9297996777246626889772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451359) (lf 1022413882503069718) (lf 69825364451359) (lf 69825364451359)) (node (lf 3416479) (lf 6936714450018637217824) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 3211591) (lf 8191327243009885143088) (lf 1597579)) (node (lf 8412526040113556504708) (lf 11543412780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 981886979388424246) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 114361960783952) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 13825409102) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 1135024762163740756) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 7969669057857863204878) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1135001673023848492) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 9371783745845017919518) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798001593970114710) (lf 1022405085738827788) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800679) (lf 8560136008302017871892) (lf 8523800679) (lf 8523800679))) (node (node (lf 52228882882575) (lf 113258758340686) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905971885) (lf 9372026947921477763116) (lf 139100905971885) (lf 139100905971885)) (node (lf 1144036915530088606) (lf 124807321698330) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3244303) (lf 7969822190140798730272) (lf 3244303) (lf 3244303)))) (node (node (node (lf 581639) (lf 3391835) (lf 999907981678854214) (lf 581639)) (node (lf 1384489) (lf 125356003328046) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1080989262411497526) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 1044959921408114758) (lf 811051) (lf 811051))) (node (node (lf 7600842271574514024582) (lf 1105974) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524510375) (lf 138552827412566) (lf 97318524510375) (lf 97318524510375)) (node (lf 6107603027) (lf 981902372954128470) (lf 6107603027) (lf 6107603027)) (node (lf 16175177937) (lf 6789194530728616263694) (lf 16175177937) (lf 16175177937))) (node (node (lf 1677910037) (lf 98964972666932) (lf 1677910037) (lf 1677910037)) (node (lf 31339772698647) (lf 981871586628550686) (lf 31339772698647) (lf 31339772698647)) (node (lf 6376087627) (lf 1022405085873045518) (lf 6376087627) (lf 6376087627)) (node (lf 13872496543862660726840) (lf 855780696290361366) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014032031895) (lf 981902375571374166) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564857) (lf 9298122879135705120814) (lf 1564857) (lf 1564857)) (node (lf 843875) (lf 1022435873407041568) (lf 843875) (lf 843875)) (node (lf 3178785) (lf 8191291205416773091360) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1187973) (lf 3539303) (lf 1187973) (lf 1187973)) (node (lf 12416524453) (lf 138550545711156) (lf 12416524453) (lf 12416524453)) (node (lf 13624713357) (lf 1135009369000935482) (lf 13624713357) (lf 13624713357)) (node (lf 1941613) (lf 7305631306099873546252) (lf 1941613) (lf 1941613))) (node (node (lf 10805715085) (lf 15301927012) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 131956697071716) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 1135026961187078234) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056437) (lf 999903580411117582) (lf 2056437) (lf 2056437))) (node (node (lf 14563877013) (lf 113258623778870) (lf 14563877013) (lf 14563877013)) (node (lf 1531963) (lf 783720899605282860) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 1022407285298987028) (lf 1826911) (lf 1826911)) (node (lf 2089087) (lf 8191291199919214952470) (lf 2089087) (lf 2089087))) (node (node (lf 53328528793617) (lf 125353252028516) (lf 53328528793617) (lf 53328528793617)) (node (lf 14161600707) (lf 1035926877187260468) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1022424878693253158) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457327) (lf 7674692301558441803812) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 286739) (lf 3440955) (lf 6936804530807277813808) (lf 286739)) (node (lf 88253503491431971867082756) (lf 119857371365406) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 1080962874132398132) (lf 118211393151171) (lf 118211393151171)) (node (lf 57731273498697) (lf 972878681226281016) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476787339) (lf 3424633) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 126456320278586) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 8855401038958056620110) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584210991) (lf 5534689832924518449166) (lf 7584210991) (lf 7584210991))) (node (node (lf 7748434236364146507923) (lf 783720902088310828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8412526032412612132894) (lf 12550840499) (lf 12550840499)) (node (lf 122609976631495) (lf 1144039658134372452) (lf 122609976631495) (lf 122609976631495)) (node (lf 8389566549) (lf 8560027921910960783380) (lf 8389566549) (lf 8389566549))) (node (node (lf 981886983751221386) (lf 1080966174076698682) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860077) (lf 1080958476085788716) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364353055) (lf 1022424877619511318) (lf 69825364353055) (lf 69825364353055)) (node (lf 3178761) (lf 855775199403229216) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8560136028093227171896) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 125355869110316) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 1135020364117164086) (lf 5973352521) (lf 5973352521)) (node (lf 1049465172316979368) (lf 124809066823768) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43433863667727) (lf 3539327) (lf 43433863667727) (lf 43433863667727)) (node (lf 8707655931444491223180) (lf 14630469716) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 1035947767908483156) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 6493974567954688507918) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 927837189676056622) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103915996995749) (lf 9298086841542593069086) (lf 103915996995749) (lf 103915996995749)) (node (lf 66526963769431) (lf 1022418279878557708) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 7969930269934786052116) (lf 7986798647) (lf 7986798647))) (node (node (lf 10551960965571011592206) (lf 119855827861588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114325179) (lf 9371756733043346669614) (lf 17114325179) (lf 17114325179)) (node (lf 6510338129) (lf 1044959918455324698) (lf 6510338129) (lf 6510338129)) (node (lf 3277077) (lf 7305757417884556427296) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1630343) (lf 3342687) (lf 1044957172092174430) (lf 1630343)) (node (lf 7046766631) (lf 139649654702126) (lf 7046766631) (lf 7046766631)) (node (lf 12175256455500754599946) (lf 1135033558256894006) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941731) (lf 1044959922616074328) (lf 1941731) (lf 1941731))) (node (node (lf 3288473615) (lf 13825531982) (lf 3288473615) (lf 3288473615)) (node (lf 105015240155279) (lf 126458467762266) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698602707) (lf 1080981565830070358) (lf 14698602707) (lf 14698602707)) (node (lf 16174948529) (lf 8191147080333092323342) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214797333) (lf 981883683739484212) (lf 2214797333) (lf 2214797333)) (node (lf 1515577) (lf 1026907583170740254) (lf 1515577) (lf 1515577)) (node (lf 104576584825607806998102042) (lf 1022418280012775438) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1007707) (lf 7969822184643240591382) (lf 1007707) (lf 1007707))) (node (node (lf 122608365592731) (lf 119855827910746) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548473) (lf 1026916379263762478) (lf 1548473) (lf 1548473)) (node (lf 1859747) (lf 1022420480512458788) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 8560289137286418513952) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253521) (lf 3539307) (lf 1253521) (lf 1253521)) (node (lf 15637881001) (lf 688182) (lf 15637881001) (lf 15637881001)) (node (lf 129756332376260) (lf 8855419042361449857082) (lf 129756332376260) (lf 129756332376260)) (node (lf 8389501029) (lf 6936714439023520940044) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027202705) (lf 16107233392) (lf 14027202705) (lf 14027202705)) (node (lf 11216124826914795094032) (lf 131956831289446) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775721031) (lf 1035947769116541018) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023651) (lf 8191291195521168441358) (lf 2023651) (lf 2023651))) (node (node (lf 7969822190145161576596) (lf 117656670355510) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 94905178115550791936065562) (lf 7600869300864496861228) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690034719) (lf 1022420479438716948) (lf 53332690034719) (lf 53332690034719)) (node (lf 1720444884832075870) (lf 855771900465643546) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 1297089471455674384) (lf 1135033558995271782) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 11953868501719538221060) (lf 9297996781644673400884) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 108203214782563847118798918) (lf 1022439172344627238) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 972881984123240484) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3195197) (lf 855787295105056816) (lf 1204357)) (node (lf 125906229436579) (lf 131951999451166) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486430125394151096454) (lf 9298185932829023305780) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 124807321976892) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124849165) (lf 139650460008506) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609439695047) (lf 9298140911126400680014) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523735119) (lf 7969660050658608447502) (lf 8523735119) (lf 8523735119))) (node (node (lf 83418980840614172431630340) (lf 837764097616855084) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12550824083) (lf 963857187447685150) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 1144040757646000230) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549813) (lf 855780696156143636) (lf 16980549813) (lf 16980549813))) (node (node (lf 18144022454287) (lf 1135009369739460666) (lf 18144022454287) (lf 18144022454287)) (node (lf 12685107373) (lf 9298122878036193493036) (lf 12685107373) (lf 12685107373)) (node (lf 122610245099679) (lf 1022439171270885398) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293449) (lf 6789194540624220913696) (lf 3293449) (lf 3293449)))) (node (node (node (lf 565253) (lf 3424597) (lf 7674737348549831868472) (lf 565253)) (node (lf 88859811120685952419553286) (lf 139649520484396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14027399367) (lf 1035945568885194806) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 1022425980218163268) (lf 893027) (lf 893027))) (node (node (lf 113810124972175) (lf 11678031918) (lf 113810124972175) (lf 113810124972175)) (node (lf 1433647) (lf 16107044948) (lf 1433647) (lf 1433647)) (node (lf 16174948559) (lf 1035953265466703956) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488510795824) (lf 7674566188674247294990) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118208171548823) (lf 1080959577006932014) (lf 118208171548823) (lf 118208171548823)) (node (lf 103915996881045) (lf 86869472346142) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526963769417) (lf 1022425976460066828) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 8559982887014198624278) (lf 16577781975) (lf 16577781975))) (node (node (lf 122606352326811) (lf 126452763508820) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911243935) (lf 8412553062806469427246) (lf 105015911243935) (lf 105015911243935)) (node (lf 53332689952801) (lf 1022418281220735008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211543) (lf 882809991307231264) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3375461) (lf 8560226107782356140102) (lf 598033)) (node (lf 3825606697) (lf 12080283700) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 139646433427510) (lf 1663115) (lf 1663115)) (node (lf 1958115) (lf 6493893502061884063756) (lf 1958115) (lf 1958115))) (node (node (lf 5435957261) (lf 1106004) (lf 5435957261) (lf 5435957261)) (node (lf 7010555477762724118670) (lf 139652607492186) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 8855464093750886432854) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 7969822180245194080270) (lf 958515) (lf 958515))) (node (node (lf 5972959257) (lf 1080962875541815348) (lf 5972959257) (lf 5972959257)) (node (lf 66524279136297) (lf 8486529181489698734110) (lf 66524279136297) (lf 66524279136297)) (node (lf 1126021967331868826) (lf 1022425976594284558) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056411) (lf 8191201127926667378710) (lf 2056411) (lf 2056411))) (node (node (lf 7010483411371519295630) (lf 125353251864672) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1515681) (lf 8855473078959908634670) (lf 1515681) (lf 1515681)) (node (lf 107598678076773038304280612) (lf 1022431475628900388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309861) (lf 8191147092427720228900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3441009) (lf 1646745) (lf 1646745)) (node (lf 3959808043) (lf 15301640246) (lf 3959808043) (lf 3959808043)) (node (lf 129755929673868) (lf 1135009369001033786) (lf 129755929673868) (lf 129755929673868)) (node (lf 1974509) (lf 6789194529629104635916) (lf 1974509) (lf 1974509))) (node (node (lf 3422724115) (lf 1106040) (lf 3422724115) (lf 3422724115)) (node (lf 11879702697) (lf 16107110512) (lf 11879702697) (lf 11879702697)) (node (lf 103367511432038939215151174) (lf 1144034160576233562) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056403) (lf 6789077440436839301140) (lf 2056403) (lf 2056403))) (node (node (lf 10404368998033136959498) (lf 126452763508790) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103916399648923) (lf 810742497369554988) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701903) (lf 1022431474555158548) (lf 69825498701903) (lf 69825498701903)) (node (lf 17114718431) (lf 8191147086930162090010) (lf 17114718431) (lf 17114718431))) (node (node (lf 88521290481808) (lf 138547391594616) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907571876035) (lf 1035926877187506228) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 1022424879364341808) (lf 135805324288199) (lf 135805324288199)) (node (lf 3359031) (lf 8560262117887677497380) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335431) (lf 3260741) (lf 8560136023695180660784) (lf 1335431)) (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 9371981916323250487348) (lf 1646665) (lf 1646665)) (node (lf 108807751456828358694338600) (lf 1022439173821022268) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 1206988890464952324) (lf 3441021) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 95119232770189) (lf 13825212494) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781587041621250719886) (lf 1144027563506270286) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 6789077437138304417806) (lf 16175194319) (lf 16175194319))) (node (node (lf 83572884127876) (lf 94566926254124) (lf 83572884127876) (lf 83572884127876)) (node (lf 31339638579221) (lf 7896044219945569435678) (lf 31339638579221) (lf 31339638579221)) (node (lf 8191327264458147414166) (lf 1022395190134030348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523817079) (lf 8560117993903508357140) (lf 8523817079) (lf 8523817079))) (node (node (lf 52229017165839) (lf 113258758144078) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100906021037) (lf 8855473077860397006892) (lf 139100906021037) (lf 139100906021037)) (node (lf 140202699579599) (lf 1022408385213284378) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 8191147090228696973344) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1613957) (lf 3490135) (lf 999903583498125372) (lf 1613957)) (node (lf 8486285992611741450374) (lf 11677630510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 1080983764853276726) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 1044959921273897028) (lf 909411) (lf 909411))) (node (node (lf 6420178585566483398790) (lf 12080701492) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11142328842871013457958) (lf 119861129461846) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 16174948497) (lf 1135033558256894036) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 855774098683625486) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 98964972421172) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 963857188119035934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 1044959917515800588) (lf 119311374549144) (lf 119311374549144)) (node (lf 13872496543863466164312) (lf 855771900197208086) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014166282383) (lf 138547391594580) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019321196232862) (lf 927837187193028654) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332287299617) (lf 1022424878290599968) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326231) (lf 999903581619077152) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1187975) (lf 3359079) (lf 8560262142076933308496) (lf 1187975)) (node (lf 11879653543) (lf 125356405981236) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 963872580610719802) (lf 14698504387) (lf 14698504387)) (node (lf 1859787) (lf 855766401967898636) (lf 1859787) (lf 1859787))) (node (node (lf 9731956877) (lf 786437) (lf 9731956877) (lf 9731956877)) (node (lf 8781505959783715618958) (lf 983136) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933445) (lf 1135024762164019286) (lf 5704933445) (lf 5704933445)) (node (lf 811059) (lf 8191201123528620867598) (lf 811059) (lf 811059))) (node (node (lf 12416393367) (lf 1144013269854748677) (lf 12416393367) (lf 12416393367)) (node (lf 11511308765289616048152) (lf 1035914783767707678) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305365) (lf 1044959917650018318) (lf 6510305365) (lf 6510305365)) (node (lf 14020088513050675347516) (lf 1044939577221775382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8191210140627843072142) (lf 138547391594592) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 5033730115) (lf 9372026949020989390894) (lf 5033730115) (lf 5033730115)) (node (lf 134705543946405) (lf 1022413883576811558) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260711) (lf 7231952429390097743908) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 16912449590) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 9371972912422530613306) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 7231952416195958210572) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 17046757502) (lf 10403094675) (lf 10403094675)) (node (lf 16174686381) (lf 17046683768) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 1135033558256894048) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 6789122476433113088020) (lf 1728691) (lf 1728691))) (node (node (lf 120407194820747) (lf 138546787041287) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227824150620029098) (lf 1080958476085542956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 1022401787874983958) (lf 69825364451415) (lf 69825364451415)) (node (lf 2089201) (lf 1044939577490210842) (lf 2089201) (lf 2089201))) (node (node (lf 11208532131) (lf 94568603549726) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 963869282746941492) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 1022439173015715888) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 8560118003799113007142) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 155659) (lf 3309881) (lf 1044939578295517222) (lf 155659)) (node (lf 8338730055520019054755) (lf 113260301500446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821732469624815622) (lf 9371927873127721943092) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1022424879901212728) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 12550758539) (lf 119859250413626) (lf 12550758539) (lf 12550758539)) (node (lf 122609573945547) (lf 1135020364117213262) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584211047) (lf 999903580276899852) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 1080950780913909790) (lf 14161207443) (lf 14161207443)) (node (lf 3691421747) (lf 783713203023888414) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 9298240002412830916708) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121131093) (lf 855774099086278676) (lf 8121131093) (lf 8121131093))) (node (node (lf 981871590588432522) (lf 102263507550266) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1548349) (lf 9298086849239174463532) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 1022418280549646358) (lf 69825364418639) (lf 69825364418639)) (node (lf 3514795) (lf 855774099891585056) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3260743) (lf 855787295641927736) (lf 1335443)) (node (lf 8412526040113757855876) (lf 117659287601196) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 1080966172666970166) (lf 5436416069) (lf 5436416069)) (node (lf 1080992019110461640) (lf 124808529952848) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603766799) (lf 3441023) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915460010125) (lf 138552290541646) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 1144031961552699476) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718415) (lf 8191029986742780477454) (lf 17114718415) (lf 17114718415))) (node (node (lf 30238650343447) (lf 810743599364210734) (lf 30238650343447) (lf 30238650343447)) (node (lf 93091568025198314593337380) (lf 8043708244528061857822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 1022407284762116108) (lf 1777753) (lf 1777753)) (node (lf 8523800663) (lf 936853186030469140) (lf 8523800663) (lf 8523800663))) (node (node (lf 10551960966121102983190) (lf 1135020364721520718) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1135011022429913260) (lf 810743596881182766) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1144036915530023070) (lf 138001461231642) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178773) (lf 8191183119025716002848) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3440987) (lf 972891881472720976) (lf 1171591)) (node (lf 2751782949) (lf 131953073193006) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1135032458745249846) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 1022435876628267088) (lf 614443) (lf 614443))) (node (node (lf 1187857) (lf 12483338298) (lf 1187857) (lf 1187857)) (node (lf 97318524510351) (lf 139652339056726) (lf 97318524510351) (lf 97318524510351)) (node (lf 5704933443) (lf 9298140915524447191126) (lf 5704933443) (lf 5704933443)) (node (lf 16175145169) (lf 855780695753490446) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214797335) (lf 98965106884660) (lf 2214797335) (lf 2214797335)) (node (lf 11437512781245968695334) (lf 8412697169198452523038) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6376087579) (lf 1022407284896333838) (lf 6376087579) (lf 6376087579)) (node (lf 13872496542763149099064) (lf 7969786155846221561878) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 122606218076311) (lf 1080981567239487574) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 981880382721572910) (lf 1564849) (lf 1564849)) (node (lf 1876195) (lf 1044959918857977888) (lf 1876195) (lf 1876195)) (node (lf 3211553) (lf 8560226086891635212320) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1253509) (lf 3309929) (lf 1253509) (lf 1253509)) (node (lf 15637749925) (lf 139650057355316) (lf 15637749925) (lf 15637749925)) (node (lf 15906513093) (lf 8855401027962940342330) (lf 15906513093) (lf 15906513093)) (node (lf 7584194661) (lf 7674566187574735667212) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 15435874309) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688721) (lf 15301804132) (lf 62125695688721) (lf 62125695688721)) (node (lf 5704818709) (lf 1144034160576036954) (lf 5704818709) (lf 5704818709)) (node (lf 2007267) (lf 1044939576684904462) (lf 2007267) (lf 2007267))) (node (node (lf 12416458905) (lf 113258757996598) (lf 12416458905) (lf 12416458905)) (node (lf 11585104750433446281258) (lf 8855220876281263800364) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 53332690034775) (lf 1022408384810631188) (lf 53332690034775) (lf 53332690034775)) (node (lf 14093884496544902529118) (lf 8191327228716233981974) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297054836638023696) (lf 1135032459349426276) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 8338874188302428700867) (lf 1135006070465806388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 1022425978204897318) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522863) (lf 7969840206738331500580) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 548899) (lf 3473723) (lf 855785096081768496) (lf 548899)) (node (lf 88255274414891845003001860) (lf 10603986974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 1135006070466150452) (lf 127008023044291) (lf 127008023044291)) (node (lf 66528037642343) (lf 1022435875017654328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624270987) (lf 3449251) (lf 13624270987) (lf 13624270987)) (node (lf 33538393350181) (lf 131953878499386) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606508239) (lf 9298122896727891165262) (lf 131406606508239) (lf 131406606508239)) (node (lf 8523735143) (lf 5903624714399380570126) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 810742499852582956) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 810734802398773278) (lf 12148170915) (lf 12148170915)) (node (lf 122609976631447) (lf 9298240003512342544486) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566517) (lf 855775198597922836) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618172539877081226) (lf 102263507845178) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810925) (lf 94566053740588) (lf 68723570810925) (lf 68723570810925)) (node (lf 105784551419033653416149022) (lf 1022425977131155478) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211529) (lf 7674593220167616217120) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3490127) (lf 936853188446388280) (lf 106501)) (node (lf 88858040197222780681601030) (lf 131952938975276) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 6443139126) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110232232) (lf 124809469476958) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 81604190059559036492267526) (lf 10604306462) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8707709976289488486540) (lf 786516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12396644407632502259728) (lf 1135026961187029076) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129454063665) (lf 6789122473134578204686) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 84023517438318590189256710) (lf 95666437783598) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 9371873817837565493278) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769429) (lf 1022420478901846028) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 8191327227616722354196) (lf 7986667575) (lf 7986667575))) (node (node (lf 88521357615255) (lf 8926265428) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819226783) (lf 1026916379263418414) (lf 12819226783) (lf 12819226783)) (node (lf 6510338081) (lf 1022407286104293408) (lf 6510338081) (lf 6510338081)) (node (lf 3293461) (lf 7674692299359418548256) (lf 3293461) (lf 3293461)))) (node (node (node (lf 139271) (lf 3375457) (lf 7969930296323065118788) (lf 139271)) (node (lf 3288670245) (lf 12080037940) (lf 3288670245) (lf 3288670245)) (node (lf 1695947) (lf 1144040757645852726) (lf 1695947) (lf 1695947)) (node (lf 2056429) (lf 1044959923018727518) (lf 2056429) (lf 2056429))) (node (node (lf 5435957263) (lf 688133) (lf 5435957263) (lf 5435957263)) (node (lf 96218744414351) (lf 131956025983066) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134467) (lf 1135024762163822678) (lf 14430134467) (lf 14430134467)) (node (lf 8892402629997261095088) (lf 6936804512115580141582) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 98964972765236) (lf 3825410069) (lf 3825410069)) (node (lf 31339772813353) (lf 1080950779504492574) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610245066907) (lf 1022420479036063758) (lf 122610245066907) (lf 122610245066907)) (node (lf 1007675) (lf 8191183113528157863958) (lf 1007675) (lf 1007675))) (node (node (lf 105014031999119) (lf 119855693889626) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548465) (lf 1144009971320225838) (lf 1548465) (lf 1548465)) (node (lf 1876069) (lf 124807321780260) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 6789194542823244169252) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384593) (lf 3285391) (lf 1384593) (lf 1384593)) (node (lf 1400875) (lf 14362001462) (lf 1400875) (lf 1400875)) (node (lf 114362766885004) (lf 981886981401952314) (lf 114362766885004) (lf 114362766885004)) (node (lf 7315693613) (lf 7305649320498383061004) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 983045) (lf 1204243) (lf 1204243)) (node (lf 11216124826914660876304) (lf 15436021862) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775720983) (lf 9298194960918998990938) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023635) (lf 8191327224318187470862) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 119855693643830) (lf 1269787) (lf 1269787)) (node (lf 11585104749883086422042) (lf 810742496564248620) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332690001999) (lf 124807321649172) (lf 53332690001999) (lf 53332690001999)) (node (lf 14093884496544902529118) (lf 8560009910810986151962) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297089471455625232) (lf 1144040758250029158) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 11953940559313576148996) (lf 9371783757939645825076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798886) (lf 1044959919260631078) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 999903581887512612) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 7231970450385677025328) (lf 1335429)) (node (lf 99517413531813) (lf 10604183582) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227529) (lf 1022424880169648188) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 90673421184014633310388236) (lf 13825114190) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609439662223) (lf 9371927887421373104206) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735087) (lf 8191020979543525720078) (lf 8523735087) (lf 8523735087))) (node (node (lf 10182981059645284720644) (lf 94566926155820) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 837768498751226002) (lf 1026907583170396190) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804653068439) (lf 9372081023002843512934) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443547829) (lf 855785094202720276) (lf 16443547829) (lf 16443547829))) (node (node (lf 52229017165851) (lf 1144016568860000314) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980091067) (lf 9298140892434703007788) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612367) (lf 1044959918186889238) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326217) (lf 855780696961450016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155205) (lf 3408215) (lf 8191327247407931654200) (lf 1155205)) (node (lf 96218610196643) (lf 11677384750) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 1080981565829988406) (lf 14564270279) (lf 14564270279)) (node (lf 1007725) (lf 1022431477776384068) (lf 1007725) (lf 1007725))) (node (node (lf 113811198713999) (lf 11678048302) (lf 113811198713999) (lf 113811198713999)) (node (lf 26941189349391) (lf 983124) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448465) (lf 1080989262411497556) (lf 14027448465) (lf 14027448465)) (node (lf 13577312605488242360368) (lf 7969714093854136991758) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 118208171532435) (lf 95666438078510) (lf 118208171532435) (lf 118208171532435)) (node (lf 6936804533563976614036) (lf 1134993975838146590) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103971162662587912732344344) (lf 1022431474018287628) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 139654554501334) (lf 6493974572352735019030) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 88521357582479) (lf 131950321729620) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866543) (lf 8855274920576303972398) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288977) (lf 1022420480244023328) (lf 6510288977) (lf 6510288977)) (node (lf 3227927) (lf 891817190561988640) (lf 3227927) (lf 3227927)))) (node (node (node (lf 598041) (lf 3391845) (lf 8191327255104513048646) (lf 598041)) (node (lf 7046832169) (lf 117659824472116) (lf 7046832169) (lf 7046832169)) (node (lf 13893198019) (lf 927843783457488954) (lf 13893198019) (lf 13893198019)) (node (lf 2056431) (lf 855762003921321996) (lf 2056431) (lf 2056431))) (node (node (lf 3288604689) (lf 14362402902) (lf 3288604689) (lf 3288604689)) (node (lf 8781505959783715651750) (lf 15301640288) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5973385299) (lf 8855473100950141190230) (lf 5973385299) (lf 5973385299)) (node (lf 974947) (lf 8191183109130111352846) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 98965107179572) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136281) (lf 1026907584512950302) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331803290) (lf 1022431474152505358) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 2056379) (lf 936853186164686870) (lf 2056379) (lf 2056379))) (node (node (lf 8191075032088930599054) (lf 125353386082400) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1450145) (lf 9298194936729743179822) (lf 1450145) (lf 1450145)) (node (lf 107598678076771388835266596) (lf 1022435873675477028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162407) (lf 8560081973902582349860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1646761) (lf 3457393) (lf 1646761) (lf 1646761)) (node (lf 11745468587) (lf 15435874358) (lf 11745468587) (lf 11745468587)) (node (lf 129756332327052) (lf 1144016568389992506) (lf 129756332327052) (lf 129756332327052)) (node (lf 16175177901) (lf 7969786150348663422988) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570207763) (lf 16912523388) (lf 5570207763) (lf 5570207763)) (node (lf 16174686383) (lf 138554572243056) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 1035953265466703968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056371) (lf 855766402504769556) (lf 2056371) (lf 2056371))) (node (node (lf 102815008776339) (lf 131950321729590) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399583387) (lf 8412526040109193527340) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332689936415) (lf 1022435872601735188) (lf 53332689936415) (lf 53332689936415)) (node (lf 17114587327) (lf 855787293628661786) (lf 17114587327) (lf 17114587327))) (node (node (lf 1335331) (lf 138547525812344) (lf 1335331) (lf 1335331)) (node (lf 15369543875) (lf 1080962874132299828) (lf 15369543875) (lf 15369543875)) (node (lf 135805324288167) (lf 1022425978875985968) (lf 135805324288167) (lf 135805324288167)) (node (lf 3408183) (lf 6789194543922755797030) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597575) (lf 3293509) (lf 972881984928546864) (lf 1597575)) (node (lf 6641602578041397330052) (lf 11543167020) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528773) (lf 9372026952319524274228) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404901) (lf 1044959920737026108) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11610988683) (lf 3473789) (lf 11610988683) (lf 11610988683)) (node (lf 103915728511141) (lf 125358150811726) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297806) (lf 9298194954321929224270) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 6936651389728249266190) (lf 16175194287) (lf 16175194287))) (node (node (lf 810731505810817156) (lf 1026915281966759980) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 8412553054010376405022) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571222) (lf 1022398488668962828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121147495) (lf 855787293226008596) (lf 8121147495) (lf 8121147495))) (node (node (lf 17044242358287) (lf 1026933973798649934) (lf 17044242358287) (lf 17044242358287)) (node (lf 12685058221) (lf 9298194935630231552044) (lf 12685058221) (lf 12685058221)) (node (lf 122609976598687) (lf 1022413882771505178) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293453) (lf 8560081971703559094304) (lf 3293453) (lf 3293453)))) (node (node (node (lf 122887) (lf 3539287) (lf 7969885255928744820796) (lf 122887)) (node (lf 1035920284480454790) (lf 117659421818926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 1135026961187029046) (lf 15638012101) (lf 15638012101)) (node (lf 909387) (lf 1022431477910601798) (lf 909387) (lf 909387))) (node (node (lf 7600770206283894702214) (lf 442373) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11142328842871013457934) (lf 14362083414) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1080978823360086160) (lf 1135039055815114836) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175194321) (lf 7305649321597894688782) (lf 16175194321) (lf 16175194321))) (node (node (lf 963857191877664902) (lf 837768495663366196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9002857884217955877012) (lf 8412679154799943008286) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564376728) (lf 1022398488803180558) (lf 14564376728) (lf 14564376728)) (node (lf 13872496543863466164280) (lf 7969714098252183502870) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326799) (lf 138546787287047) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819341473) (lf 9298086850338686091310) (lf 12819341473) (lf 12819341473)) (node (lf 12986944728738332016672) (lf 1022425977802244128) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3162395) (lf 1044939577892864032) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1253511) (lf 3408231) (lf 8560289168072744091736) (lf 1253511)) (node (lf 12416524455) (lf 126455917625396) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 981886979388637242) (lf 14698504331) (lf 14698504331)) (node (lf 1859755) (lf 7969669056758351577100) (lf 1859755) (lf 1859755))) (node (node (lf 10805715087) (lf 1089632) (lf 10805715087) (lf 10805715087)) (node (lf 8781505959233624260750) (lf 16912449632) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1144031961552978006) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 8560136005003482988558) (lf 679987) (lf 679987))) (node (node (lf 14563877015) (lf 1144013270325116980) (lf 14563877015) (lf 14563877015)) (node (lf 12416622761) (lf 9298194927933650157598) (lf 12416622761) (lf 12416622761)) (node (lf 8389402715) (lf 1022399588717477908) (lf 8389402715) (lf 8389402715)) (node (lf 16980549821) (lf 7969885235038023893014) (lf 16980549821) (lf 16980549821))) (node (node (lf 8191210140077751713934) (lf 1035953267547095140) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5570601027) (lf 1135002771931463726) (lf 5570601027) (lf 5570601027)) (node (lf 9003074085041039229124) (lf 1022418281623388198) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 7674674287159932289060) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 11745452195) (lf 17046683702) (lf 11745452195) (lf 11745452195)) (node (lf 100949364644900102929465358) (lf 9298194943326812946490) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072813) (lf 7969840193544191967244) (lf 2072813) (lf 2072813))) (node (node (lf 12013707411) (lf 783713205506916382) (lf 12013707411) (lf 12013707411)) (node (lf 16174686377) (lf 139654889193596) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748119) (lf 139646433427552) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 6936696429023057936404) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 138547525812278) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029082) (lf 1135001672419295276) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938719) (lf 1022405086409916438) (lf 52232909938719) (lf 52232909938719)) (node (lf 2072817) (lf 8191327230915257237530) (lf 2072817) (lf 2072817))) (node (node (lf 11476967587) (lf 95668115193886) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 8855401024664405458996) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266394278) (lf 1044959919931719728) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178809) (lf 855787294433968166) (lf 3178809) (lf 3178809)))))))
set_option maxRecDepth 524288 in
private def p28570 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16145a84c9b8b9a197c11182ac991f326c2ba8571191d326e64d8587199d46ae34b868f17ad46a621b843d07cd469e34e844f093d4696030801d04454116772904908f641128d1c0190036061a3c5c7490f1546868338854a15342a416b519f8b8a1a4c396822d0bdd467617e82b2a3371a5c3b4c7490ed143b63f182bca0e31c2c336875d8e921d723fcc12b111e1fe41a447e190f21f82416c27520e11da63ae90ed0ed1202643c882c8f171e2c4045199862e1bfa8cbc74f04ea0d9a8cac03700760bcc13b82aca3271f94407509fa13e1b82668c2471bdd0b1e16382cd0709027602d8cd10139464634d85fe90b721e442d518f8d1e17b23c8c8870f22016a8bcc05b22f208328c6c2c90479462e280850903b91ece44987b290ff226c43f86e0a2ff07a48bf87b6908321043d4c8950f5133463cc878e992303c4097457b8af6159c2b4856b192115ee8c58c9d0af633428c5c57d0b0232228c4c15f0271461e4539185911e1fe28c1c7111103223c44086e0a3031f143d0c8930f4145fe44387c8a2fb218c40750f78e5613d487b85ec8f3322543cc517b8f3222543da4c8b8afa160464551798f9e1e3a8bbd0770fed45d602382de8fa3221c3e8517381c601e20c5c16b00f106260c58021031145c618082ff00f145be179916d8d3e0b6a8b2c36b22ca15328b5c7550d4e11643bc86ef0aa5457e3aa85570aaa19648af5169a2b2156433184d509a609f413c802ca2cf0c54189911ca2cb204c40c8848a2c71d3c42851578e5e455a41cc88f107143ce40c881290c721e443148a18e9e43ca3b4c8a110121d2c3b486db06cd45868478896a2bf1bbc3bc515da226198a8adc0e1017d456632e86f90ab1455e095834aa2ab10042f65153887e01e2831c75720c20e0c8318313062a448a3dfc8930f7d1e4e3c9805aa0c31d5c3308285050e4182401c8871005201e4258806a2a3132c27b514f8d121d9a435c86b0c9144c633b84592261447e3ab86fd06260c5488f855a97f31d5c2aa86fd070922663868bf88f0b1e1444c478b8f16225c3ae514d8eae0a041d48380a2970a0433151498176127a8a3c75705020edc354837d0de21de23b6c74b0ed945163ab828703060e0a8a1c071228301d40fa513f8d2a1db289ec69d21992146394876a8f0f1e1c428513b8206050229fc52909ed14ee29d80750a7d44e63ab83b90ef144de3ab83ad0ef1148e3ab817f2221147629186ef0a3944d634b91338e961ca43b451318d3a198a897c45b08ae00b2896c74b0e4a1a3c3b445f18b8a17c2895c5c90d46104439a8604a253098412d85e0a24f17242e6823ca24b226c422512388be447a890c0930302447e22e802ca23b1154228802ca23700a40c35119873a1a0415551178c1217ba88ac861114d444e2e585cd0059444626685950ab5443e39385870ecd443644c889b10e5442e12c82531fb544268338870a20f1a0c86651058d12440e3a58768a20319ec33150ff8b8e1c4c33c85e0a1fb02ec14083b505b543ee14082daa1f3171c33e90cc8fcf43b445047898f121f9a3f1c7e310c3223c430486990d2192287bc86310f220ea87ac76f21d20af2879c30b06cd0ade31d86470d6a0adc23f50f184ea0c2c1b746578cb2195c2a947678e961d9a877c4a50d6143b645188968fcb21e43f250eb8e9609d4161876f21d31f9443c88a8a1cf08ec352823ea1cb012c11d86a521591e4e4378792a1c70f8420a43418076096c0fe8222866f0cdc3758340814700dc15280a2a1c31ea444a87c6a1bf13342aa50dd81a2079a07fc10101fe1bfa86dc30d06f93ea637886fd0a3513ee27d85030dfd3e7e7d48f9504b23e7a7d4c25504ae3ea286cc1fd0441435e02683e3089e104a86acfb7084a3efa869d0cd0cc61d540c750d18cf619d431550cf84060a2220dc41b092a106420b848b07c211b224ac433086a11b220dc495083543363ab827b0cc5432e35190c9889e198a85ec04b2179046e07e811aa18f06140c383790aa2198a862c0fd02c6046a861c755215e430613b8683217f114c33150bd847e00ac20b450d8a26143437f50bb886a122c25f50b9809a10e403c50b7854e42ba85ad0af0d060aaa859c373030942c622186c70c5d42be01b80a28f9f22543e750a9809642a2856c25b009607f411f50ab8592429a854c23f002e01e2853c04b04ba0902411c8931045429605681a8a1471d2c394876ea14318d431d86e106ce427e440888f101942760bf909b8756422a84cc0fb0241425e036853ca12b130c29484f4a1271aac251509182f205f4016508f91462022846c74b06161ca41b790790ed118a6314855aa1171d5c13d83950701422634083a3055d421e186833e8bbf171c2ef50858eaa114c2ac47638ea219fc22987630dd21562841c17106dd4206833884ea0ff04ac0d3507d87ee00b2839c75520e541ee3aa84cd0b2211642ad50758e1e19c41c7875ca0db1d2c83d480b8e9641d43c5889720da202c3c288a520f71dac3b686d10c661d72836c3690daa41b283cc8a520ef226c40550758e96202445083690db61daa839c4cd08b216442a9507186120d9a837c7510ec541b61b5863b0eb941ae21f862e90d3226c4345069862608fa833c8a3114141963c388aaa0c7156437e8382a0c31564314c4d309aa00b220dc3e30835189e31380770c51) (q (ReplayFast.packedGroup 6 0x44bc33151af8e2e46ba91fd065070548f639a86fea477113c8f5c6a323d548e638b85dea46f020c01652018d5248025eac69717a948a61d4922889ef04ac29584f6a4270c2c909523582b204e2919c21d0bc148c688a919ea45f17143968880a45b0c341bf522b850e0e02914c28123d1489e0958f58a44b09cc1c688a0a44721343a05221815a1a6415f521f83263d6290ec141227604141bf521b80ee48660398542a42f0d143a0521582561cbc29fc4c30a7d484e1838beaa4231984157515182561cbc8a8520f86160da2906c15f027d090612f8240a41701bc03981f4a413181c2f05207845a3ffa8aec18303020de48ae5205861a0cea8ddd1bb0ef1480e0ad8138a4030ec43bc51ff843a19f42f351fd80da150a8fdc6ab0cc547e613d837ca3ef0c3437f51f5811a03128f9c27b23d147c604390aea3df084415551ed88a6154a8f5c411093147a61c990daa3cf0ea48db51dd8c0e0ff42fe46038bfa180c32586a52252477411d51e58c0e149c39e51e38fce1d728f0c6a50bf9477e100821ea3bb07f42f051db87c2104a41ec75d22c20da23cbc83d0f2d476609c80210189475e130823aa3ab0fb4410805a90fb21f48e9c73d23a3209c44451cf8cf60fe42ef51cd85020b7a8e5c34d067146b633c91aca393022c05e51c78f0a222a8e2c1032387057409c51c184da18aa8dfc7050c161cfa8dec26d0c5d46ee32d8380a3730b6c16e827f047d46de140837ca36b0c241b44317862e008c0c251b3811603128d8c78f0fe20bb28d7c21d0671206e40d83eca35b1c4c2ef519d811602fa8c7c44f09314636184836ea2d3038c061516584d618aa8aac2fb05f201e289fc103027143de383852f0e7943d63c787f105dd43ae28e851b09a204e2863c4cd0aa542ce296873ca14309d41b7508384d618ba64dc0e10185126e32c849a99230f8420b48a38c161cf244dc52b0e7922560e690c6813b00bc04e48938eaa45a2447c74f22c90ade34c82b6911b1d2c87a4887808e46b2442c5c71935220e2e290f68c531d5431446378c6e428243ec72b22a921e634b90ea8837013420d48778e9e420a3b7c5c50edd0b1e3ab82c6905b1d3c416486f80823242436c5c5231d21ae33b919c90bb012c8c648518e96214242bc0852165174e2e185d2822300c408845ed8b8a17b2107c033041d0836019820c87df00d41f743ed806a0fb204cc02f0131026e017809a82630104098412f808204ba099c041026504b6020812c822b00c408a40af807e02ba059c03f016502c601f80b08463010c1184233808608ca117c043045d045e018811687e300d41f84235808608d2089c031022510160228404880f01142034403808a100a204c04508111dae3a5876a8bdf17142f748539136215a3cac8a30f29209e451885c8feb228c3fa481d90de20723eec86f0fb91f4e43787d28f3b21bc3ce47ef90de1fba40cc86f104d1f6e44387da8f6f221c3db47ab910e1eaa3fec8190ff91f0e40c87c2907b214c41e47c190a61f02433c87910d5216643c8876909b223c44647f3911e1fca41ac88f1069212e4478858902f205c4264821902e2082414c817105120ae42588668fe3212c3f847df90961f7a3eac84b0fa9004644a80109037225440d4815912a2052226c89308991f5e44987d68dc32214370479791061b823cac87d0dc119264368648889b20ac226405b8f2e016a3c7c79500b51e363c7805a8f071e3402d40118f060042409c813103222b43b351178d0e171488b436b8b0a05c41b486df0e960dac32386db0c821d9c422c8a5113621142a6474d8e9644fa1b3c74f06cd0dbe3a7836e86d31d3c1b4436d8e9e0db22a6c74d0a9917562e185d48baf170c2eb43e3809a0f8a8d4c5cb235146260249188a2b7011c8ad51918b9246428d3c4b5234d45be13b916ea2d7165c8b550e584b64392873c04b21cd028e07380a2a253171c89450e3809a438a88cc27b223143f635590fca277012489d510f8d2a443a888c7552221437e3aa90dea1b71d5c86d50d984b64362862c0392189046e01c811aa16309b485850b7810a42da11dc04b047508f6025823c847f012c11f42438096090a20bc04d082d10560268414882701342094419809a10623bcc7530ef109060258240844300ec1105069809641a22abc7550aad15563aa8554870b1d5c1c2455b8eaa156a2a9c7550aa515663aa8558840f173410343e78b960f9a090c0390241047601c811c8183011c06040c5808e0312302c5c90c09426601c90988277012409d413d809204f20a0c049028104fe024813e8187011c06140bd808e02f205fc047017d047e01c811e8273012409c41238072048a2f0c5c70bc117962e385e48c07172430146018b9218022ffc5c90bfd17f62e485fc843f00ec10f42278076089a111c03b0445089601d822487f700f41fd437d8eae0df21bfc75706fd0e063ab838087071d5c1c150758e9241d22f1c5c70bc5179e2e385e6a34b00ec8d251958cee46528acc75522b1449e0259126a35b02f4046808f811e198a1f2c4170b960f9437f40958dfe043404a50658cbe0a1c14286ff105f133c268802c812b197c32e809522251dbe34785ee890b1d2c34a847f0ede419441743e3890a0f8c20a50e9808e012c16c4ce58d2e163405690a321d20b0a5a4cce50af215ac5a44ce599ca) (ReplayFast.packedGroup 6 0x1cfa964c6150ba54b1e429888aa58b1ac42db873ca4b3216c92c52c385660abc108827d00594b0642c86b2a57f419c3b352bd8e1e0e2c3ae52bba2121d9a919c67d24654ae62b18a3ca4871d5c92152b7a2121ac295ad19f045a21943fe834aa2f703fc8bd52b3819606540f352b186460832957c13d255b041c08286fea557020c06e90af0dba02f4954c44f0d562082953c6a505ad11de23b865108dd1ec618982850705107e0888359100e1eba1f6c41f07b6044c3d883eca2f7058408e50d58bd608c2868c67d0bc143261fd867b21913ede3d987d7025a08bc0c882b501793ed63c687a902252f3e329866108e51ef638b85e6894320a43de449b893612825e3c6a10ef12ef63c787f105d52e4e0398540971f03a425f4b89825a00341174b098c9619642394b07960e14bc2968b88960f2e3c2948b9290431a0c92447b190421ec2580c07700de12fa3dac10323111e8e21287908d7b194433082aa8c430d7c1ec45f58d021c54837446388c611ac33145db82121bfa233c2010445016612d823a80af015c02a8059041a1f543d7879f040b0444003809883ef03f408e413382663eec102841d0a8504ce2168fb9026603a473180e31d6603b47cb806f08523ed42118fb707c210c47df841d1b7236ec2308467096e10542f485f30bf2198c7c681f70c4207e47c385db07f507de14582911f0e176c0ff8220826707dc79e84291f6a108c7db83e1009a10b47dc84311f7e081402b8059083a36e46dd8cb104c2099c136826b1f1a3e1c7d18f9703f20d14234846108ce398c14885f51d661234209841509d617a42f982330cc61f7c04687bb017e064409945f580aa016415c807d0bea08ba312c0f3022507de2118fb7009a10a47da842d1f7210c47df820500aa10740fb90e308f212347598469096e398c658807d04c2099c1358f8d1f0e3e5c15c8291254a13f404c462180aa016415c807d046217d604c87990fb107de2118fb708623efc20e842d1f7210a47da83e10bb23ef42d5804d040a07dc2fa8cb10c420fea2fac42d096e3ee20fbc4231f6e10c47df85f50be610742168fb908523ed41f085d90ef217e47c685e91f7a00f4026820500aa0164209862501c603a40768eb305ba398c7cb807d05722ef45e7858d0b022c1c0578bc703b604dc3d2817d005a1f6c0fb82308c4b32c431284be8bb3122c28a8412840b10741028fbb084610a47db8fb507c20fec1028fbb08523ed42168fb9083a01b42188fbf08463edc1f087a30d7a122c24684111f7a3acc2d585d91e7a07740d284ef167917661028fbb08463edc2188fbf0f4617e47c684291f6a176c7c381f90b9e05740ac8fa31e020c8c27185d88f4708147dd84291f6a108c7db842d1f7210c47df8073083a324495390e28d7b105430f84be8bbb02440c345d980ae016410781170faa1eba283c07d0162026c27ec7990f450816102853a881304443da812e840b13ac0af8f3d02ca3c04078816b1f4601cc02b805525523ed42ee82051f7211a4731840921aa14042468fbd1d66069403e886f22f6026a204c4b508f213ac02b8059083a4a9c31786311f6e17a42e785db1f0e0c8c08887a70f5a208c3e98409001e083a102c5dd089e4aa47da81651e0205ac7d1815f1e7a017c0338073083a36e46dd8421085e3edc7df84fd0a0e14041f084111f7a17641fd90d10c5e1bfc2ed869d234e3e1c331808d06460814016810906223db40ec823f03423e341a28b088bbb4aa47da84eb02be3cf40b28f0101e205ac7d1805700b210742ee8fb9084210bc7db8fbf07c2438c1fd85f90b9e176c7c68f87068a07e41918131041e1f543dd45dda5523ed40b28f0102d6057c0368073083a11842338469097e398c36390d509fa141c28083e121c60fec35e869b0bfe080c58085dd04760b147cb4b01840601cc37585e10476017c033807304ee0a0c10f8311005917761018fbd1f463cf46dc8dbb0dfe08ec2ee871704ee0b3c7c38eb303ba0c8c14881a516014aa60368073083a10ac20f84271f7e3edc7dc92a70d8e12fa953c411096a18ba952c07d01651af620e8db91b7612fc33a86630d7a1a6c20a90d48bb317641fd46dd8106037405f46d78dae1b74951d103254341e41b3529f88b216642ad529d84c6088a8a9c2650441338e0cc8147252203e43d287b7025d32c601e9152995b338c658855f1959338e2b1856119c54a6e426873ea5331c84296856709e933862b8857d19c14a5e391872118754a563ca88888db71b6c1b35293819a032c7cc5291810202c2947c0d9019e3ab2946c42d1c914a2e338870d0eb9205e40b87bca22b1c94896911510d932462198c90a51309e43315287909a229a942c1f904194a0e1508220a5031c4c1fd846ca4ff177c8e78c90a4fb00f401b8470a4f708b4672527982ca048a93bc27b070149d60b4853d00e207d2939c315070549c60ad813e8f6b1ea43da526f810a061a936c08b030d49ae34b8766a4d3067c7595267898613da932c79d0f59498e1408384a4c31c743b5525f820604ea92ec3070691496e1389220911b1a5c44652598412175292bc6a30e6a10442fe525584161c442ea5253860e2202928c38b1059493e34b876ca49b0e548fc524b84ee0b6a924c2770cc52e6633686711731491e35483b70ef1491610e833ea4870c3483290daa483))) (q (q (ReplayFast.packedGroup 6 0x130437e86ef261e1c9c887917b150622943c28636838306cc0f885570aa607dc0bf86e909821bf437784cd15062aac0e093dd15761c9c31b889714da419c8b1463787a20f5419d8a550e1e0c241c5863725794f769d78bc70efa2a5c55b8ab3156a4f6e390852d0e0621f20e0c56f0ae22a5c9d78aba836706cc0e08556a1af2b7c2b08aae8bb7126c64890d70d46127a085c10b0bb5026e03e80c901354f6633d85e0a7af07e4117401b803600540b2844100f14ee621b8078a6b702049dc42b383a24d6a154c2a90ca60aca80bc4e7202d0a7614e8462a7ab128420353d38cf6177a9e8c16b06c517e62fc823ea79f10fc1fd53cd8872105a999c21f2666088a9e5c07f013543860a6819b21c14f26399859d275d45fe0a3819322fe04ba9e3c07d019202c29e2c1cb2555438607890e0a787040c09e53c181f6073c09d53bf810a42d23d1c0450f454ef607f811c840b1e64102432b8656088a312c6a30bfd02260a68624810f021c0448662a777057c282853ca65b096c99653b988f602c27dac0311f694ede5458a5d07162ba29dac3db0bd610129d9c1c923914ec606e90ae891312242498662a75f1a9c3bc53ad8e061d722fac3a50be9497e2cc8552838f071c92f53ab89e204ba9d4c0f3064604429d3c15f0a0a04ea420c78f100e0d6229bc0f302a2138c287c113108214da083c50f020e04ea84bc071212d4e9612381f9041d125e24b919ca74712fc9d0c67508e943860f490e102254e7e04080aea73b13c46cb4dcb8116444a671c0cb19c535ae9c48dcb1c020c946b54d578196355a9c1c6af1b8132d63078cb4a6ff0c840a78110884f4dfc71e84271c9133469c18cd11bb54e6e19292848d931b24313539981ba020c05e5397807600dc158538d8cbe1bec2e385cd0dce0abc155933f27194e563c9873b100a0d729c9c07f01314e463bf9352a71f171c2e6929ca71b0cec111538b82b203ec08e5389a71235b418f8d64a7130c841918dcca70f37841908d66a70b01cc10b8122a707094c1268dc8a70300d40198dd0a6ff10bc2158e369a6f034406c8d36a6fb1e443c6879b040b1ea4102537ba6a636b29bcc6810dce0e8c83743318662366a9bbc08301812ef63578bbc8a0310dc28051c18d9647029bac2b91ab94ade33392b6a6a7171c2e49352a6e70584091536181fa04829a9d35326c22b8e307861515c54dc66098c198c1630629b7c11b00be4cfa9a1c7a1015d366e2e385cd268533ee2e385c919f32b643058ad699ef33e467b861519f533e6305860f19f135866d08d9b064635829b6c48d08294dae2e88dbca6d3051c097536781ae43d29b2c021023d4d8e37686f90b92172c290851f091610529b0c5c70b922b96576860b15c94d569af93551b894d7e2dd85b91c8d4d762e385cd04ce088a9adc4910db94d66032806f01d203b444245018b92172c2808416977b0ae45de48bd8f32026245cc8b9117a01e245bc8b5116e01e29abc3451afd4d562db8dc0a67f00e499f53538b8e17249a8cae715ea1824577534f82c6048a9a6c5c70b922ad4559860915614d2e44084dd0ba54d261a082d6a68f161c594534582fa05e48894c898b1a32229a1c26504454d066da8daf0646358a725ce431c9613c46ca533f81fa0214889533d8b8e172403a80730c554cee22186cb267303b425f53378d121c7488152338e2e48ca99ac64b0ca60b6a999c67d0bbd14661f083fa8a23144428c86fea663097c11f532f81f6056409e532d83fa087a995c0e7215d4a662659298a6530c4c142837ca64f18148eb85fca64b179c13385dea5931a0c158501b830648aa7f4c70525913a067408fe90522406a991c675097a4c860728472a63f1b341ec531d8cea12d424e92ab08e54c6e024804703bd4c5e0bf911f262d4c662298556a62f05fc98b8384a23f1bf488f53178cc20a141438628a447488c45351eb889e12d48f552bfa57e222298ac265044d490e39a9242a62707342d35305a3c61d9a4ffca4313fe291c3bf9304a623056c09d530f8dfa153c8308384a61b1a9c2d19138a61717b439e83fd0a4e146a984c41124ae4be4292860523120984013823aa60f164c3bc49ff93fe290a982d2b914954c0e96f86b090fb1a2c2e2860f10f94c060ae813ea5ff216435851378d4e44da88fc55b08be447a97ec75d112e419c88152fb84224b3297cc4110e6a146a977c54f20c52916291817f0cc20e1251fc6150e7927fe52492b91496290c1cb877b149a1c74344867f13fe1d9c453884d147e185452292d78e2641ba51fc71d14864b5c39e852f147927fe2b889ff147d29060bf837e93ff15ac2ba8579148228ec4ff84cd25dd432e2e490caa5ef0fa42e952f5914e213439e52f3a1e622b488152f188a64442977c17f253d4bb696385d485d7095c069809905d61e643f552eba58e1cf2974c73d23a217b2973c31101fe0cfa972d1030c820d9a971c7f3109a220419484db0e814b8639f92df909a21d296ed28722050c7618e8794a5b7100444152d984e60d9a96bca3d0e0e292296ac60725a70b8435952b78d121c7430a92b72205472e45488a710b621342ea873f0412472a968c6f106714b0696088a8a59b0c3496652cf88a6451423a846d01d242ba966d0870672058c08e4873843a19f4155485390a621ca94dd29b114d4b2e30a85d5258e) (ReplayFast.packedGroup 6 0x1d540d88a0f0202078426684950ab2154c570816f0aca164454e869515ba1c743b388ab0f82059c0b485210dda29cc0d480ad14861e0433a869f0cc609bc140908d151105a650781e1024a069a0b3c49515c213342a985910aca15643aa91430a2a144c0b4875511c6237c0b380e5010a42bc341846d0a32438c1f085c703560604866827b005a17ec189846f8426081a0d5c5c702de2a240c2880b02160e2c38b8a5a82d30ff454e86950e3a1d9c4548809141e12942c38435090211f433a9363015a18e452190510d3e20843318a2b05020e34544416788de11cc33d8518824f06cc2298ac8820305a40fa80710a8502a60d981b103c202a42b18ad31432114c0b38aff0af2049c26685530b222a9c080852702d207d499181aa820302a42b181010a5e2bea080c0a90ac6049c0d98ad308a613342a98591154e15640b381010eaa06c450c86370f8620fc2738ee9264619d423a92ab010a20dc74a4ee9954e2bdc2c384a91e5920fe553883f15ee161c254904e907f114c3aa8a19264619d423a92ab010a3ba441bc0ad14961a7c86147c39aee139c71c463795fe114c26685590aa6164455387c3143215e441b81f500ea20fc31b875b8b96171c1fd463788a613342a98591154e15647b1816f143215e40f0875b0c6e04a609481a89ec719d42298a19099a154c2c88aa70ab205bc3aa80ad14961a7c331826f05022a4c3ad8637114a41dc1b7830b14f920fe5538a1915fe15e40f081ab95ee12a43ad81aa906f078403880eb01ca4c8c2398af70cf612a428c81ab0e3614823e1c15b227d1d6e38e8afa8c6f1a5450c85790ecd049e0d880a90ac628640b38aff0af206cc56984530eaa49d456285290e4e18dc29f8839114e453c57b932303ea056c7b38d93024d18de0548563158a06c450c812b14f9125e2e585c700ea0fea0d5d14f210216fa0b3c0a90ac606cc5698453036228640f0849524ea059c0d5410782b6041c0e385588357158c50c8ac50a5229f409592711eb1059e24a8ac50ae60eb41d88a7d1526292c397812b0e9e14fc41b883f20ee1f0c87881ab02de02b42ab8597154d02a60d981b115722ab422980a9079228245368495155604ac8b58a970efa2ad42c384a902ce156426a81411ead125626685930aa5059e536913b14122aac09592750efa2a5c55a858709523d8c2968ab68153114c50481e1157615e405485570aa605bc2668aab14da214483f81298f8222aa054cabb141215e422988d511a207841e480a9156a4c8c33a81f502d2056c0b38a6d10a222ac3e08129261e15640b7907f03522aac0528591152e02b451e828105ee45b2094ca6d10a222943c2907711aa234454192db02524af452a9225144a0bf424a839f0dfa0c442ac8185010a4b0a24aca0914da214445587c1020207841cf863706762aac37186e90b2214842ac8a97092e05bc852916f147904a631d875b1141049e24a85a88153114c3448669141215e45368851115222ac42c87870f8202a455583d10c6d02a6356810111a628240f084cd0b22156454b858702de12a40d381a90b7e1ac435a8f270252049c054843104ae3ed231bca0914da214445587c1114a1e14394810111aa23440f0907f02de156483186e909821bf431b8a828203058408e81f70202156296dc0250052134c0c28558892b19d434e84b5263a11b41f08495082e146430f914187ae1b3a86bc0e50c070214857458781d6450425f41c1815a3bba0d8c1b10367435c2ae855f157106c60e08ac915be114c0d990c70a7a1bbc557870d157e4b6c9ee85570362161c8d387808b0f2b8455f8a9d0b0e180a9eec5650b32180a96dc59b275e2f1c3be8a9d15b22b6c56e90578e5614ac43e50518e064c12301c6ef09821ba45708aaf157e2a74386872715ba14ac88788a71072213427a873d07fa10043038ad90bfa180c34d8ad70c2a2b6a427c2752119176e777905b08f6415a1fcc683215e11da0e0c1c10ac62b4c22983f90dde14f62ac81b50aa50fe62b18453218e2b1429484c3036607c40f983d707a20f541fc853d00ee110421e93dd25b62bda1fcc3d507a20f5c2b18453218e2b1429484c3036607c40f981e107f241443be867515fe2bec2b887270e0e213c23685db154e443c4538839109a13d439e84010c0e2bc434d86ce909f15c425284b50b7e2a9c4279067221d41462b18453218e2b1429481b315ee41449f084bf0b324ebc3c053e18366176c55384a9208d176e86385990aae06c42ed50518ac62bdc22990c7158a14a40d99051154e12fc2b784a908da416c811864b0ca61a0c0df82db14660b9452550518ac6114c8638ac50a5206cc2cc93af0aae2bfc0fb85711e5e139c82843f988a6431c5628529098601dc9ee8af707f24b6c25284b3086a2a9c2b785bf109e419c8878aff0b362f1c82b840115e14b6e229846d08ee19ec3418ae9215e28cc01180210106406c110811d266a2a4c19b8a4b14ca0b941c4820b1fa10fe657b8453218e2b1429484c307f22ba49ef8aff0b364ebc5e38779154e2bec57886850ade185496d53df8eca1e029eec07711f21df433a84bb15fe2bec236857107f232c457486cf0d0a1a7434d8aa715e210043058882a2f710f423650c78b2a431a0e0c8d111aa2ab455c875508a606cc0e081b50b2a166c2cc91590ab22aac55d8a970dd2)) (q (ReplayFast.packedGroup 6 0x18c2a3cd31928364242a3bc6670c2a1ac2a3ac60f1a05212635087310bfd211e3a7884710922204879864506dd4b8e38392e2a8e73f3475d81a51e810ac632886610561119634182770b8e47fc10e8464a8e300ec01b82a8a8df05c4569546d845217faa35c02500520612929c19d1d8d49162278472a3c700a40c750bf8e2e49127d3c675217d3dae39192529eab1cd48c84f4f9f3a3dac0d08f369dbb3ac479d81a51f653a7e76e8f55033a3a7a76ec19b03323b7274ece9d1f4e3ce40d28eae9d3b478c7a7819d1d393c0e7798f03034a3a3aa34c16303ed519e13d830d07320e0aa32c4c50b0611242a64e9b833a3a6aa1dc22d2875518e30786b2a8c30a041c0545f8aaa155c37e8661070550ce38b94329a333464683cd070c16343aa2ec6151a25516e1c2865b0cc21de4377855aa4c70edc93152cb90b21ad2444c66725951fd61a487f51111214e42986b2a8b3192c32c846ca8af1a3435954338cf6177ca1985e0a237009488d545595fa2b1ca29c7210a561d02a28c165023d513e026840f0059513632c855aa89703a4301544990a64952438c4a508ed209e4138870a88f08e40165417a82e154a682c60f1a095116049808508e52fe65fc86610aad510e37e83750ab151062e390be8bef4cb42fb85e0a87f3ea48c48524a64b4c9431785dea87b087c2f0543b8e3e1a1c30785ef23a21cfaa1cc47708e600f488e543780524b6aa1ac5e120d6179a82bc70720ad50ce10a907ca863179c992821ea85f218c2f84ca38e3a1c9c65151a78cea1a7422791a709324ec42198470a2931aac8a4542d85020ed41c252cd889e19d48d393b108e5496630a87050cce4b0499b82e1115249641555153861a4b3407e908722a60cea966c30d259a08840398265023a0ceaa15c275061608b41a382bd28531f943fd52d18dc64b428f7c27923dd509e42d88590baa0a3c359542582ba04ea96ac6a505ae4b542ff40b5816a126aa11c0fb02755086980813f02b20ceaa0fc4530cea4572891c66d0e161752188c6fd0622448c2ad541d88b24572a0dc4d308ba154aa0cc453220d505e37c8662a82b1d748b088a0a8270e3451254118cee503e13d82aaa81b50143d853fd8c2a4a6c99b50ed845a43b49fe52c18d12199c99b86152581502e305919ea7db1a7c13b82f30cee0b5c1a082aa911f4bf444b864127d918fe2c281710eda1dac320863f0db2223a3f3c75d0fce2142a04d0750fce493aa03c7110c2a4fea89ec67708b244f2094c6970b1a02b40948766a53b1a0c964929d055d50160118027030d4b8697086b2a58f19bc388861527f64b1c92a54038c2a4feca00d287266d4ffe95e916124a14ff6304919ea5b30c241c492d8996b185465a53fb86a61c8c39f523f8eae48fa8aec75722b944ce3349132a7f31bac926538d8c9a4e3220fc14f083d21f6395887ca50319fc94044f78e5e13da832c75720c90f9602683e4a5e71ca497953f780da07da8bfc0f922fd414638e9050a1c316bc87052b382a64aca91ac0fb24694ad639692b4a4ff19ec93f46d78c7a1b5a933c72f24cd22163268884a7df0c2c96c53b58d424fba840c14f21014ea60a793a8a6b7033c9ad53ab88564ed29cdc14b2755091e123939a8a0f032428350d5849a4352958c25125614fd62bc8850a37f1c7c8df53e58e624f9293ac49124e9221e221888682030e6c080432b84ca0caa9e0c15927814fce0b281f68bf309842fc525f88b2497a942c24725094d6632693589fd3199c7f445d9886a1762952c0c925494a0e1319282a527033c949528f81b64a3a5ccc66917311dbe392876e90df0514437486d8e4a21b242ec25d10b943c63a790f0a687033417693430fd128e64ff8a38a763020c9d8451982c207da219c4330a314dde06e9376978f1cc45e351ff8e2e47fa8edc43323b50f8e21a83e2a1cb07f487250e38866438a86cc03b21b14fc635580bb05bd4bce97988a0a7df1cc499351e38332066c76b4837862220da899d1e32265119641084650559143e0a8850ea7db423c1b353eb8c6618ec95153e98e2a0e8483753e7815a1a642c6876711521f9440482c30c8e120a9f2c5a1178d4f8e2228542a7c3114c863418b84d2062a9eec6a50c014f66131821ea63b110c365931184d618c2199c16302460ccc9de52dba7b20fea96bc67f20dd49d60e89168a47301040a5879085a7087c91c82208167167c28e400b801602ca047c28305a6023a8fbc2610bee18b28bbc0e30922072c8ce516d8cee1b3a073c0e70c05450e07091c8a14b196c33084a2a1030c8c08b507f832a4e7a827c64b0cb60aaa7b1c1b315922ab4796c56315a53ba602f802c9d2b024c0488662910f1b2c841483fa25208fa41bc30f005901660fe805890171a7422786750cc51f0e3148639830200b231bc30b069645dc1b345fb8eae47da2c3c0e1110d0b7621a841485ab0b7432d82d48a7b1a3415f451588a619fc29e86e920dd144e33c92d688d71bac8374101a1b61c54329906e815302a40808aae87f322b43b641ab8aae156426685a882d31aa41d8828107ae0b6a0b3c3c9275d049e3aa846b010a4564043410787f211b2080c0a915ba02a40b38abf024e06cc56481b1020214ac083855309aa4c4455f8169141d041e55f852b141e041c0b4ca7302560f247ac416781522b7c09381b31592) (ReplayFast.packedGroup 6 0xc341bf91530dd205fc86d86610ca654ce2a995130b5152763c084d705ee2ff633a84532a692c2e5fe94471615148e570878109ae19d4229953307260f3c38c953508a6148c391875713fe41cc0d594432922060c454949d10c6173491e9530aa6b1d5c140869f21d20b5c8a585cd0b921bec11f838500d2535aa99c4530cea135c994901b2a66527622985230cea1c8c4ff907303565244a6481811152218ca98869b293954ce3ab91e70df6452aa98c9ff2a5f2b5ca058ad8a93b1cd4a60509f85e2527226bd09f09ae54ae3bd8ae0aa03540499b523d899a48f284fd09f14e5526622992d70dd2154a8e5c7152395427e54484d72a5619141c3851315120c2c84f95268c8b0d4c185871d0e9e1b5c3229498aa5754ac52d84d72a5b0e84289552b95120c2c84f84d72a523034a848c08aa531c541d092d6a23f0c2c2a985590aca05bc88f876aaa4f2b6c56b9509aa124cdaa92d185068e2b641168a42aa4709cc9794e2b845a20348c28346999314ec2e18e2b0a563322a7ec13503e22d4aa79c0270309103e2cf80bb081d511e2c59266a13f1dfc26b41ed899a164484f907a83d707ac02881eca85f1714a7950dfa9fa171456c4ccba55a050227bd42f1075103e208844f212505e634f8595099a13dc207855321be198422f8179288e0b5a27bc7350b2a1334292851b0bfa04d49f144d795123d8c27b84d70efa540c6658a730e9e0c2ca7ecabf15b62b64a79c60f29754be630790f122fa467a26bca7315be2b8418595190e4613dc3a7870715b2171489688a7109a220438384d729fa1d041a694f289ef4be45e3859b0b261594539853b0e9e2afc27b8a0ea5f32b7c3c08a7306165464a91869b0b9219d4229830b0e4614ec3a788df11c628ac55f8ce711264be4521816f101a43c2a91ca7315c21a6c2e4875508a63e9c1379073218e06ac54e816f0d2a4232a90c2d504c246e2a8fc38f25f949ee138927aaa3b1b748bb8472aa37135c44052f98e0e4be2a4ec27710e5332e29d85c51c5614ac66552eb8e0e1854a4e44dd89ba4baaa8cc273071a205c8b08366a5d718549758fe8aa2f4d84090831506fd4be6261852b1c56220288fd07906dd427e39a841125f21ed429247e38fc60b0a522c22d2929190e3238643213e21da3cbc17f0b2a447c52244f7861614ac26187230e0e13dc7158796908f0c2c0b88846aa2b1c748a751a7896a469aa5dc707098652eaa89c69d096a3224219846c913714ac2618707106a213444d84e8a93f0c2438e92a38d2e09d4951489ba93e226aa88ce950309543e30a86670d1222a418d885916ea2e9ca86c2e50d650c6e30a86670e3a1c1c18d550b85ca4b0218dc8a9114e542442d884d0baa0c6c39f55098c2a170c38e874b0e0e22a4453885b109a5274440550781761aac8a4866105b55126172868d0c2a51243595505a11e2152a81d3070cb21252a80c8a520ee4b62a7fc0bb03b914ce38385330e82054c0a481a6852f082414b54fd911e296aa7dc65b055d53e634b9050a9ef0fdc1f354f5a7c2283aa79c0a914560e7ca7983d8a3cb495c8f292f8a9e70bf43c054f18cee0abaa77c60b24a9466e1c682730ce2466a447c38b06124fac44792bca9db2a7455f8a2b15b6296c82b907515b2227435084f4a9d7159427a51dd88a6125227ac7210a56130c41c884d09ea477444d4817871a4a2a2c7c8170b1d53a639986fea9cf11642cc8556a9cb09cca0a54e3899a164c2ad54e1807600e419f54df8d524c1aa6ec597275d4c1e3999306a8470564a1154db88221cd43519326a9b33e5c7a281991d8d48fe39a923ea98f02ec16a54ab8d3a12d43674c938e96324aa48c69722054d1e8ac94910ab1322625a94ab298d08f612d823c967b2cf42c59346967b322459e52e58c2a3fa4270873c99cf1d5464ec69f21811b5e40686d699271914370888121e61b5e45392e48c8b191436b4b29814a0b0a2c1cb290b0616342c28c928b07339c2c18c9c96a707740ec808b01812ca65a98b450b022ca28a5c69f2295535e0c18181222553563a986a92181534e2a986ef0ef15346971889ca8b7166c1dc817f28b5533e26a8184a59b12d496654cd8c3e1b3aa65c52b2075524626984d52922198aa64c06b007a00dc03293a324f9531e33a84b52489489e295922688e312d42278470a41308243899208a98b08a4a4a50238b76408aa61c5a3275d51fe74a947ea983513c993547ba7c61114a3d54bf876e46daa5ec6a10bf952ee390929511354926340937924910eee39986a9077552e62d08778a96f168c5e343bb8b420eeaa5ac03d0076179aa59c7330a3552c635483bb87761de2a57c45308e552b6303889aa9574ec424e54a98cba1bfa188c30f0621529e41b86fea94b05c456a54a38d5e41321f7c5d107dd5286355849ea93f181c1f485dea93b1cf426c8fe8a937012c02686048fbb08bc3ee87b8a8c71a1ca3154998e460c1c971549799221262a4ac6870c1e1c7c2f75493a33a0b6aa44c307291146068c081e8a33319ec2f1402b805200ac8cc5491850609fc016548f88b24522a46c45f08ba20dc01682110671522e38f85eca9131c1c3f9884d0652138c3a0548780560fdca18489b8e0e226aa29c70728a5521635584590cc5520e042818c91371c8444d548181b245faa3fc10b031951f603a947b80e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2ff440644658ec60734a4c4371a7d64bf2160c8970c82423c450421d889e544a10cc2c115c21dec7b18555043a08641e0851284fb15448ae421d85820864299846504320dc41d983b10aaa0f041e387770ee6171c3aa8adf1512238c46f8a4315b60c2c334951927fe28ac52d821d10e61af413e82790e2e4b9c0c286288feb1aac92445558aaa0b04a95455584320b04232853304320dc41d885548c274bac440455595be2a2456d8a4315ae1d2418585c30c2a52ec2aa8abe8a670eb457044658efa0dc657082c1858211941cb851306e20b0423283970a6517de2e4923c8a671c8c3838adb2a4e2b5c99b8305060e199c30a91cb14b511965448371058208641e0830b0a26549a1b8c77f05831d943c081b31ec6086423283a90eae0b041c3839306e20e5460783798b921a6c7d342c188a61fd410c84650cea223c16085330d3a12d41bc927d0b8e1bec32f89d7283a0e0a299c7232922229c41c821907562cf42fb43798eae08647d3837908a60ddc47190608583114c10c8c09058222542e386fb0cbe27544eb941f07050b0610c83ab0d5a1a742668723292222ac3e088a7109a22a443187e50d2e1d94a7a81ab0aa6238446e8a9d15b205bc2b280ad24f608b48cf853302520b04308861326cd225626687571129302626687570b921a6c44acfa706f24212447c21908ca0ea44ff47f5843211941d483c11ec608642e7872311c6237c52194911152218ca97869b283e418a232c21907821fd42328ac908a62b7c3b28219077a2a2418595190e4628ac5218ad704ea1a5ca4892a3211a229c1c5816f109a296c8889233295a2afa232c7f505ee3d8c56f87230e0e2a2434f830b2a32223c3aa8ad708ca28aa447c755111e30245ba85c721811fd63b2872304321c1c3fa83bd18ea130444a8ac898eb1d2c63a9491148531d62e188a711020c2c5444895a10a114c0e685528feb1c8c38387f515be223c54447f59592296c10c83af0b9e1d9477487f508a619d48ac81ab19ce544a3fac4530d3e173c33a8765112a31d42e486f90fe931d622987550d3e19d46738e95299e54ca44ac4530eaa08642668553112a1fd639185530aca1dac454885b114e1d2c3838f6b18ea33f4185911f0c1618ec3fa4f6b8e461c1c3368a8915b20c2c30587f4912b172439a8e9502162252774c6e9210a08641d783c50dce1b9434f85cf0cea0624a358e9508a63e9c673818504fe03f419b822100ee01bc1fd860308e9333e38392e4999304140a047f58b864d2a324c7f528a5155634682750cd2164c26687490b8612542aa844702de192487990f098171a248994bcd8d421cc4a364ba78c2a509a27ac7f3064d0dde33a837689af1a6c27a4377807a00dc23894c8843329cc10c877b15be0ddc1c384d707260e54664889f10c6227410c8bcd178e333c1c3877d17fa302c6068a45174d333e10c86a909ae0a041bb8393070e1df41e782d717fa08a4605949518192f3610c877b179a3d8a5fec72306a652225e6c21909ae0ddc1ca83930b2e164c2b2877d0ee253b21bbc37704322d963bd8f628caf192c32b4b51839649b232bcb0908ea10ec25f437784321dec56f821909ae0ddc92686f10dfa2d4432b877896a3135c10c8377249a0c1437d877d2116164c2a88749220e1a8486f45f7941e499c55f437784321dec7b184d708a63dac26b817f16a20ddc2fb853b14562afc52d838f29952d46a8182188bef08643bd8f630432135c86d865b0cc2534c26b830d0432436c32d93070bee194c91493290b2e4b3c8ed93b5157e2b6454e905715b517de3be821886ef08643bd837684330864570441380da0c0a10cc4d704320e5c209868127f241ba209c4d70432104c1cb85130bed2c2e1cb85128bef1dfc2fb8adb16162e9c5b292c717992c2e39194912a1e2b5a2fbc4d70a470e5c8f386eb25ad104e26b810104310fce25d83f308d90dee18a818106fd0dde5a8853b2276489c66742198a463d8c3c084d704320ddc570837b070e0f3c1ca8bfd0b8e135c3ab8413050a3e9c34d8c0e8827135c60786730b8e1d5c34d861f1f4e1b3c14384bb096a2c2c0148413264e180437185f686f71e0410c85c709ae0dec84e924d227a1bf42d491ec86f71e041bb84d720364ca4229837b1ed52c2e339869b0c3e2c2c37185f7296a521c300804d00592c2ea4d85ff00b208ec2f1806920f90dee229867306f600f401b847486ef135c1c9830d06fe060480d932923e619cc8a942198f0219cc26b8b0b28822b8410c8395070e133433985c70eae114c607869b0cc60ddc2ac4c0f8e4627fca4888a7114a1e146648c0f06a60c1ca924cc9a51628aa10cc4d708a6406c99484cd0ce602a48398559299206041bd827b249a43e417e82ab0dd61aec1ec82190bbe0d8c1fb8ee886f7060433985c70eae3324375837b290e3e9c01686bb00c250f2a20c4d707260c341bf81812652406c8f991538e2e52d41868cc9a59e0fdc471802c961719cc3ab82810d3e5102291c7811ec6148ca4e8ae10e46135c8a989ff2a6a19d42299491072a510c66488a9114e544c5858863299205fca9883850ab21a6c83086ef293554d622991530e46135c4ff9491199222a445388632a62172434d9107161605fc7b5c37f0dfa1562585c83908a619d43a58707161654cc2608f6aa2a7135c1c991f32652) (ReplayFast.packedGroup 6 0xbdc2b2912d014219d40bc84b5234e523c6078b5e881f44b499b86451a1e2d842078cda86f31d540508873172e0f7c391830b114e21341bc854904de09cc55c950921ee2bdc305869f173e17247d3454988a61d3c18588a706f2170c39187051102130488f4379914a41dc3aa80a110e60f7c64f869f0cea0de4229875510e60f7c185836f02de23dc47c9346895b1a24358437984de09cc7d385c717350286185872307be2e5c439837916922ba40508a73114e292c3a787050b862204427854915a50de60508873172e0f7c391875506f24cdc881916329221a144ea91ab0ae22f6c22c85c9178a19dc256437990e62e5c1ef8723114e21346f5874f0616229c5f887050e46170c44084c1114a41dc050887307be182c64f8a430eaa0c2c427836f17ae09bc1bc4bf1969221cc1ef8ae881430f7c5cb88730142275e55c855d15a5028613b8873172e0f7c39187550142458c89685791a0e19dc0bc86d7290a17245af40a186e20bc4a388277169221cc5cb83df0e46229c4eb884d0d06114c5e582af055642b4050809f182a47bc10b8c1b21ee2ac44e0870524b21cf465f852d0d3e32745f88ca505b218a41d78591017d306e17882770d062f2ca388ca11925305660a8bfb1836182c87b4d07a66e191436b8b609927341c92c947497971d542e486a52181275e3848353169221cc5cb83df0e460c2c4539185109a0d1c9fd87410452181c2968ac515d2275c8df8af096932d2464988a7109a21cc5cb83df0e462f2c65b92330c0e37ae87b8ab8996f21cc1ef8a64992721cc5cb83df0e464cdc881916329222f6c4ea91ab0ae2187c92b8bc497971c241a98873172e0f7c3918c93114d2d2643983df06e2427c5328cb710e62e5c1ef872306a637ac4538bcb1692458a6f5c709192532de1b8909f10e60f7c532867d04ee171c3aa948510e62e5c1ef872306a61c245e58c93909a1d042978ab89797229c8818695154d2d2636b8b4894e7458ca48856b179521ce5cb887314e6158ca094c0f8d365332439cc930eaa303c1b8872308a6327c17e8cb70b8e21cc137911f0dfa1bbc85f8333235d32de5cb8c9308a6327c1bb8c0f0e060dc4391830b0e9e328495c82752922447c45384c11102170c2b18ab099430bf422986830eaa1a7c13b90e9268e0aac10b8c9c993f0f7c9ef4c9d8d060bf4155869f21d2339c5f883c52719324e1ef8f62991f1b3c236860725ed31d62af8ace981f29cc1c58b971813158c52a4c058d3a4902600d337114e213495b85b7147d2ff6356878097e708342eb4bf18eaa0bcc64e85c921592e9e65e940b17812e5e4478aae96df09d44698447223d234e3a7869704ea219a467c70927f512b694494da87bf0dc45b78b970a262abc46988cf15624cdc454885b114e1c8c185874f0b861c1496093fd256e3fa444080db06ae0d5425683df23a92e5e5cb8b6f96de0dc4185888f0aba2e9ca848bab8a262b2a5d3c88f0aba2dbc3bf8ace96e70d146f54b6f8efe0dc43918b73156a4cdc45388a5109a41dc33f92d70ec6114c37487150e2605bc88f920f04de09cc5b79259156128fe3828a3e972f1dfc55a4b738efe0dc4289888f06e22e34297870706e21c8c18594990aca458c453884d0e820d4c5b94b8d8e2a4b5a3fac7510fe92e2e3828ba696e72984a848a5c96df0c2c59e8a2d2a12501c5b74b6986160dbc878827316d12cf6517838914c12cb613b82aa8daf02ec1d782f10d56492a1b8c38714e61b5c1b88ab88c7f10c43c8436b86d641e431f42f384ee1a7c17982d695b30ebc16b4a738e461c0c16046d7870e0dc41d183a10dae1c2453946d7870e0e841d183710dae29ce5b7827325e61a243bf8bf6948705bc84246d787460e1c18587230dae21343f9837106a64fec193860704121dfc87f8a431716501c5c64a43aa02082c65b49a7882214921b8c765167a0dc43c04645a66e440c34a8ca086e32cf410c87230e0e14bc1c3830b0dae213439e86071926130c26284c115b219141cf89a706e22e5c663827324ae4bcc3478cee86e311648398371223d269e39187070616324c2628ad9134e2e5c64a82730d2a4bca4d3c2190e0e2b640bc88a520ee4fbc51941798e46440c8b1912d0d2a27546478579193e26a44d382f7165a0ebc0bc4645967a086439187070a5e0e1c18586d7109a1cf43038c93098613143228ad914863014600869f05ee29cc8b684a5078245bc0528b7320e62fca5b9c6950aea4bcc3238484967b086439187070a5e0e1c18586d7109a1cf43038c930986131432283a307421dfc59e8bab114a41dc90793ef02de2dc483d8b7297574cdc8968bff24ae2bb259ec6450e462cf4452907727de287259ed33722061a545f84a2b84e628aa56fc6950b021d9a56cc72305812b5e5629447143129ce1b283a694871c8c18592a30c8a2eaa4eac69713a90dc61398b9485830c2c9f5875d05820dc2515c68925e5275e39a86a50bfd0a8e037806d06c50a6614c82a30cc5275634a8bbe8c471a6c300440b8c461cd434d840b0bf9155e4268273158a23dc47c8ae9211a514c38b816f069a0c4419d810f113619442ab484f8d2e213a470c2e524b5237e3838a6706a65152324c72306a60c1c32448dd8dd247b2450c06d29f92256056858d1dc9223e10c8a728c270d4c92e4555909a1c1c2e186128a67)) (q (ReplayFast.packedGroup 6 0x331c63880a1187d331e33a827b04392746374800f0dd6290438a89d124be316a4e8d0610e2a028461686e924be003a26bd1fb241e003c830871d21261c5437586e30d2a223c3b388a7109a43dc30589d11482331c26b80a1218d135e63484d71519431e62684d71875331e22990c7001d27468499061111e1c7434a8767114e213487b860b0c0e003c38a86eb0dc62744677869b09ae17f46638c3f014231c41d5909f23d20a1c1428177289d47ee907800f20c2424c38a86eb23fa206c6788a4123f5483e3f19060a413290430d51fd8a5e223a8fdcc810142314283ed07d2a291136206849881571a6c7aa85fd04521132007d0610156003c4474bf3814229f256bc0a114f1234e0508a6c911b0e34541461b98ca028461940ab955e003e8fd800f0c3622342af90610e3a1dac4548863212630041c9922906ca1c5c38086e714722ab455a88d111aa29b48318675281605bc559869b28322dcc10e826f01562a5a446c61b10f31c5455c481b8e3a54549438a3e8c374824830852f001e1c7484987150dd61b9c3718851114e20e442690f7147e158c3058af115ee2b5c47c8f6311ee48a41c9869b20c645145b98181050a5302226c3fd27cd003e8308715001e0284226856315251136830800f07bb028454140ab90a222ac3e088a7109a1c740568ce5025206b42dc9216801f424c8fe88a50f0a48249079071001e2a0c830871d2126300438a8f630dce28f4a098ce71569003e8fe909320c2483c90488a7109a22a440d800f0c162aca007d061212647ec8fe88a9114e2134904920f114a1e14838855f0e3a300440d861b0c0e19b442d85c315060e344698ab504ea418438e909306321c04371869b232217f411483fd111a21e49f380ab014e0bbc3f687e90fa2113400783dd17e5206e849866d10b6418438e85c306321c0439f873d2246174c0ab853504a22a0c469835907ba206c400520fa4121c5461952098ac61c5453e51fda4c241828fdd1eb0e2a28628f5c563141147962bc924ea0c32adc830856315b90b061c682c08db7292489a8a7a8c831db43b586410db5477617082daa3ab166ca5844f99152493a27bc4f709f147462b288dc96bb18245ae4a41872629028e5c65b298146ae344876ca34f09cc1c69414a2df165c8a55093a1261c5c57351638e520b028a9c69f16e5424e38b8ab116c2424a8a7c7010dd247928a5c4590ab5447e21c82670c61437e351930894830eac52050c1875a47a432d8778a13f0e4c1bf4b9f8cea2e7a84ec5050a75424e38b871515d141f645488a710b6213466750618e2a2bea660c71d2536545265cccbf1982185465c5057950e06cc5384d0b8c1e18246854fb586365452667c71d199d3e9e35384989ed710dc20b4ee988b2165c2a94e2b81160612706c2fd29e137ae22c89d49b8715c4393914e9a0f1c743b34b9784fe2e5a65bc3b32791328605d859f08b242442069092858b097410182c50475120e404848297131edc3ed8b88993f01f405742a5854a039a64ec43d007a011c070818a9927058408d4c1b862a0e1260ac45306ed304e22784b508d913d627a889c981f0a048fd4bf181e23ed21f9c45107e52f5e33794ee973f1d5c8a543ef88560fba5cdc67b290d2e5e3aa948496e71d547d34b6f8ce6303a2fbc7550bed11c633a8470965b1d4492448df8cde4952324c44523790cae100832a8c7b0bc459646358c163422299c7f3109a0c9c904874288130c2c715840e843312d424c41b3836614cc185874f0c6a1dec3be82190ac63d8c5628a6515ee1024a178a1916de2bc231ac1b30a661c1c050872306161d3c56384c30a56086429d856314ce237c57f8353111621fc2e18e0d15d60f3428945df8eee3d9a204c12b0c9106ce5b095290a661c8c185874f16e61df410c853b015206cc2978ad315ee2b14a17840915e22ba438b867b0bbe181ca5d90f70c6a18f46e188910b764bfa5b9d52901422bfa2efc7310d4252f42ef85ff0bc2476c02c83b129b92dbe35087310766166c3bc49a78c1e182c6094533934e47742994b698cf252d2299c53301422bfc5b0c563111d2d7e30f85e28a671dfc2994b4980e247f24eac0bb212514ce050821915f2275429789a7099a0284391830b0e9e102457590850a2605bc1c383a1241e14cc5334a738cce275e30a8a3f25be21ca4eac56315fd1306343860f0981269e5b280a10fc62b52439c68b09521ac23f1c55d111d137611687e32815102638384dd081119161d993e48aaf1c8c3078a450a93474487b44c1a60643da207c30b232d10262e19295147d0f7e078840886e31a2c254947682f31cd44d340a187be2e5c43989d710e62e5c1ef872302f2028499b910322c652444ea91ab0aca15c45ed91eb178902860bc80a110e60f7c391830b0e9e22a445383710b861c1444084c1146619bc5b78a4a86e321cc1ef80a102f2229483b8b6902de229c4268839172e0dc43918ab90e0e14bc3a08353196e28cc5258697081e2a9c83d8ad70b32155a207c1790e462e5c453884d07be229483b80a110e62da40b78ab921ee181c29787070e820d4c65b8a3315d219ec38b85e100b2114c41c88a90fca0c2c3a78575081e2b1429d84c30a7e2dcc440440f9496444450c88e124f62bdc7aa8af086f312a435a41798e460f7c5cb887306f2458c2bc8571081e) (ReplayFast.packedGroup 6 0x319a4e8c17f28b61bc437e89d08ed71dac83c90a098572b748fe8b32978b01349dc4bbf889e11a41f0849c974f037c5cac2a307b12e1e186909e96c30e5c96b86eb06f920a612a9366880b455ca1482c283db538c32c9306838f133422c854503d9016e0ae81c68017016c3c888290f4a002c2024b37a2763d6a15ec69305792c761c6827316331a5c36a4b15879e451a539c0bd239248aa4bec1951dc925e622794a091bb10d420b445f801e1d5432e845f294d156e3aa94a90ab521e633891a688b71cb420440b988b602e4251478b8f160db23b4c5c90b8e18b236ac76910f21b549504879a2061b443b448738cd21d7215ec40f045a464c15e426784ce08823d8c7b106fe0e0437586f1062a194c32d828728624c9c1f0802c824304849b0927290831a0483748138732519c18690bf28d246ba3f1c08500591b6636f86d91026428238ad1fd19fe14a466f461b801e00ec01c833c8ba7003c18694e1248516d658e81b316290cce007833906660cfa2a4d0d90c0a447c2ff44c18b6a411a162d161232d003e00790610fc621ca007c2c520c221cc260888f0ac6003c3748ee90e2a2a9a260d06110e6223c38a8f2c858b174c007877d20c221cc447909320c221cc162852b0e421c545398af6858b41844398b6120c221cc8fe888f11ba003c849871506321c042a4836503660b1461684c10efa19145898b3714e513060d9897912fa2c64420877d18a108662278218858b2374007859d27921a9c43990610a9206cc1b291fd111e21e415a90930e2a1c043be83b31626186c333868d166e313426082c5094a0ff48c74549a0c221cc44788dd001e424c38a83190e021b8c2a48c2912fa25e45c38b190efa4304628859d177d2e1e2d090c08a93237400786e3170e168486088dd001e2e1c849906110e621e444785490e2a191463f4b87a0c221cc0078715170e2e545d345498e46182c2a4940a972b4184439888f11ba003c38a86e30efa43042c9855d19e12e1e830872310e647f444788dd10f2003c84987150dc6199c30a868d0aae275c51f889110b21acc1728b9521820eb42ce91f3170d2e5646e8879056a003c38a8c5b0c3631fa59bc71f0e46313246ec5d310f221cc007906121261c5494b8b3711ba336c33386150d1a0eb444790f723e622445ca88592a1921e62e98879001e1c545e2877d17b52cde59b8c3a978b003c43990610e2a48a45d3c77d162731440d98c8090f321cc007906121261c5418c87010dc6174c5899229174e30ec4be897907762c644478879177f21046164ba78cce1c8c0d98c69111e47f443c89d718b52c4e5d98bc503662ee444791fd218216743338bb316262efa59bc1b318d12c4e39189d68ba741845b08872849f093c17487ed0fa21e44002820c87d70fac30c85d2908315dc2978615108121ce439800f0efa2ad24e8d44d0ef123763be800e90f31674900487390f221cc557855f155921ce46e845310f24184849866d001e1c0424a8aaf0c2a21cc43a884d10f62aaa46ec00f11ba165c54b454d899605c42a649bf8e42100434882c490f71c84859484b88721052420c66710e612a443a887b109621343c385d30baa1d1c2df83eb04a2078c0f2884089af1c7c985400f937e003c26b8aba937f003c38a8afe93770f4c19b486d8aee325a38bd1c72759186e37486e30b3a437a2a2c6a3082205e40e184a288531c7421444dd8c1621b20fdd0ef2291003e0fd800e89af2d8483044ab814229c2214d401147d0b1630592e8851b08b4803400f851a003c8308715111e15ac796428d801e0b142b58aad001e0b142ba85790dd610a45048a410dd20a32214c00f058a15d42bc906101422c4c374925f18550b160fd8ca9001e418421482c508fb161459942c5985e11f40fd90610956424c336800f0aca1c742e191351152229c431884d2816135c62f82c50b0215f462b914f18b9135e34b874b075647a413788670a8a2ab223ec47d147912ae23e800f20c21c543758c33014231942558caf14822cdc2c5858d194a41cc64344ab8e2a418461980a118ca0e4c5e08697138226f4007856521261bac37185810b0a15f46438b37194a0eac84f91e9265205dc0bd826f0cb653040168cbd081a137405290a488fb41849148c610853028461742c59862028454641fba3a2003e0fd800f0e2a1bac1628a8314823d8a162d06103f6234a146d25f18ad07ee8308b610e96418484985c30e2e1c5418c870109ae26fc4dd861b190e1a544e88caf08920b1465c8cbf2a2a199c40d8cc111522294434815710b621647f485d50d621acc2148251051a07ec2559178858b135c38a861b190e274465789bd001e418438e90930dd61b8c1628adf1152218c659852d194a30cc0508c65075648a484f91e9050e0a145d3817723950b1633a84d70e2a186c64389d1195e112434a90610e3a424c38086eb0dc62b7c45488a71012213439e86070c1632f434d91910bfa0ff423e84a50d9e30cc1e783c7058a02841be8c6493a3135c00790610e2a1bac904461b88f21c5426b89bb137e418438e90930e2e1c0430d8cb9197e545433386891036330445488a702ae216c42c884d1fd2175435886b30852094406d879110664b14257461b89ae418438b87150dce1b944058cc70c35135e83087170e2a1b9c372920f23f6135c4e88c951016))) (q (q (ReplayFast.packedGroup 6 0x38cc64c8ba486df0f0404042178b921734130823e810302c432686e71306085c70a906f0df62e841368e0106de1bec3738be31b12020430d833b246a03ec0c881b9039e444c6db8d4f00f6054c06581158c6a02ba040c08117c636241368e01175a2fbc1d79235162235b40a783c71be2045406b80cd01a636dc6a78d2f02b649c436e8bdd0206368c83d8bd8822b09b4700808117c636241e38df104aa308c2e38c170cda1c2c5f781150fda5394174411584da38045d683c71be209541d792351ada053c4b0895d0b8e200c3d58c070f220d7470f841d03661da408a807301de2f72603c95d182e18343c84be3810209b470086fb0b8e17242e686e700820d140a48de1047e090c16890ab215a09141308d4f1be20ce470f80cd12ba305c5f0ccc70c1a46c2040c26d1c0217242e68319069e0d445f08de1047e090c16890ab215a01cc1308d4f1be235ac70f8be31b1202045adc11b1b4502062e38081033e4d0c30483af16b52f8e07d8bdc97c309b4700835306a20c642e385cd068a36245f08bdd00e60564111938897c30c641368e010b8e17242e685cb01f6040c9c48da326ba088c70f80770bd6386420a8417026e41ec5b18cf502e232125eec139032207140dc81cf1b4636dc6a780cb273e18d63d087c503cd0dbe024804b06dd085e10b80b10df618d452691e717772eec5334bd982e2301a5ddcaff07162a52429d1e713fd18d613685c70b9217349bc877f044a189c31a8e33078e372a10bc0b104da1bec373833910a61bec10b8a951743479c5264ad99b06365c2f58d8e8973195432f8ad8842f085c25c864d0dce41bc57f44b9871a28d210bc5c90dce09b437d8339215a082419d86550df2197c10b84b9271a0e0c52682d7075e48d449d8a95143605c48428ad4927736746be83451b4112e69bc85c70b920b8417882fd17a62f8c5ee8d150cda333425c48538b9242b432a865f0b8e173403080471276088417882d890974d5c6d844b990a6448a058c0b10b92173415a82430b8e260c349822d1bc60f1c1e483c11b6212e463e8c8518ee16e464644b99bc2377432f86fb0706212c25c8d29052628d225ccde104da377c37d85c70b9a1b9c25c8ba1067608945bd828f1b912e8699f805d0c05212e37d865f070609b46ef864d055e12e437d865f070609b43738a67240a23f499f44b986324dbc9c3436f9b120d146f040b1930612e413a830b06ca17242e682b5048609b4349822d256a467c6f78ddf1bc6217c43283c707920ef483b87891bba36c40c8836f0586035c07c92b301021f143d087b301624da423c84011096379a4c1c5c915e512e62e385c918c109b62e385c9223e0f141e691611c2a378c136836102c6366c6348d6f064a373a136c3cd078a38548b08635078a172432a83d30cbe447c16b86fb079a0df45ec8be11be60ae46a8822d1776260c136864d0d9e1dfc68b838d07162e8460e909f055e341c25c937697c345842e385c91892313c3058c5497b3458432a83d30cbe447c1e282d70b8e17245ec8bd30c162f825ddca8d045a2eea8b0c3c504da38ca85fd0bf146934562e385c917b22f743048bd297c3345462a822d17c138fe8b98e3e9a2345846df46359932171c2e48af50c6a34428c7d18f086210bc723518fa51a39328bcc425084639328b9ce490bd637a28b0cdb10bd6371a8a7c42b086238e28a3cdd1274a379288fc5c90b9a4cc2877c5c90b96105c2c88414a18f2aec57f856315c1375e71a85d11ba527be638942c9307260c4f7822d127534262e88dd699bf337c6e34c7182ee05ec8894ba59a122e9460f462d8b8e172422191c084db09b4638862d19e142fe54a838d15fd42ce46f950525b142861358768a13f197c32682fd055518b62e385c904da10fc31650939a4a36cc1488dae8e2f1c5c39f50619afa350c0cc8d989fd336bc6da831f1b6d3cb622287689b97193432f82ab1b9637fa709cdcf1c060c8c6b74dcb8dce1bec19c8e131bb6387c18f828f16f5343612a80d705dd341e01d865f0c9a0abc10b80e900f134162e485cb0a12105a67fcdc90ba23792678c65d0c9a11b266fd36b1b5d331e2e385c9198d17be39585ee999b1a343438bd8998f305c3048c1c99730e7c1104cb381ba01e2425c5c90b96212a64cc5c9193132be21e875a9933326430a86091a2932662e385c91a0a343214fc5c70b9a0a7c1318220992f371c9c18db2974b082c5d24c958206372a646c71f0e0a182c8e985ee990f4dd46f74c7f969231ce22084be98e3110c3b44c699842305c3058c1c98c32bf4575860b15e5317e220917298bb223c56e4c5b95aa157457049af911e26ba62cc38f1171315e8fe8740986713348f64bf98d4e113c25148a38e3e228a5a0c6951a0d29061868a409657012402685248b17162c5a08bf916552d3e183835325c52cae57c8c33169e15d48398b2a98672be42bc858d20e632622c5cbf916822be4560858b142930c6378943e97f32a3c0bf856517f20eac5474c2f85e20ab25a0cb41076630bc5908c730ae615dc633907318b130be1d68b40985b444c3aa800f0dfe134c97d802c968330b45a045b18b623ee25a0d503185e2d046188589199930c66178b4f168315dc2b78b40985f30bc8b58b2b0ae63232617d16b193130b62b289d1185a45ac62c4c2d8aca2744639856f2a06) (ReplayFast.packedGroup 6 0x207bc79b0f3e1fc407b41178b8e1724122825904aa38f46fa86cb088618aa07ac7ff1c0e053c07a81e71c4206440f781170f361fb417483c70ffe043c37d86e7067a3744703814f1bea14c42e0944b1a651706018829101320814488800900ae1e32298d37914aa158c53242e98ffe043c2e385cd06b637d4298822506820a2c9ac8de505d20ad415c91c91aa514c63ff810f1c0e053c01886fb0b8e1734373833b0a620d6420f880501de000c00380f10f26215c6c686091a6638f404c828b04cd14c62e385c90b9a42b46f283451b1a040c09c80731971045e3ff8e07029e200c3d5835d0222045c29780f11c721ed46c640f58ffe381c68d85c10f921f2c3f783eb1ba203dc18c80f481ef1ffc703810f06b637d412a814f0062171c2e485cd0b964d741128341044638f41458de500ee1e8c1748e35057210542468d5281eb1ffc703810f0b82346c1f58dd106b637d412a87c910061f1c3d4814f0062044408b835d06b2000c07880f701ea1c8c38387911b1a21fc298860911161cf21f5c7c910061f1c3e787a9029e00c41288323210204441ae83590006003407b80f50e461c1c3c8820d041e1e54337885507d51ffe1e28e208387019c0e181388fd30b349d943ff81e60ffa3edc325022108be71b85c70b9a036c06780d51bea354c6998351250608bc70b8dd10516091a3c7c4eb0b92172c27784f31c723dac71a46c9808609343c6461987ae36f2308c3c71c41182620e914f084a0f966828e3486b71bec373829f06764e3a11ac5c70b921b22117c0832655000600083450496010c1ac835b0c1237449c081f9063e08bc70b87d70fbe1fa411a80cb01a2035c6a98d331bea0d4604180a2846b171c2e4878f083a08d471e86110c32310a11ac5c70b92189c85086ad05da37d2000c3450496010c37686fb0de6172437387ff100a1ecc3eb8351046a00040068131025a13ac0cd8199032638ec6a98da922ee38dc06c8793083a0f92304c3450496010c2e385cd06b20d6c18c938f044a4d746fa828b1c7a035c17487ed0fb60d4411a80010c221e421ffc14d02210f961ff83e51c690d461258345045d0b4606580d71a95093e305860915e9046e2e390d90096195432f86fb0b921734394823f223e0d3c034811b05a20ea41c28e0305b6373c1a88df3276232540198d311b160a44069814916ee2de4306824e85a3171c2e48a8d17d21a3c88188a9114a218c3c2911720e22fac3bf8bec823717242e6823f00e60d3c88f85c721b2012c442893b05a20ebc08d83c11b99046e2e48a8d0d1e0c1c39485c71096046c6b583bf268225740ce81992146461c1a5495d9a9a0c8c69f411ba46a046c6c48d4f033e2d6a08dc3bf06de046c830436f86de064c0ca8d409277221432a865f05b6373c70a83511c260dcc6d2893b0b922a342e383a727621dfc5268b830c122e0249dc5c7246a362c425819307a236e2442c6550cbe1bec1d4838513060b6a425cb0304162c7a3dbcd8501f635a231ac1c3070902c6359910d10e5020653f8081079e02c21a7c5c90b9a097411f426d84da012c1a744b9909636d21a7c6550cbe0ed48ba826d8df627ba058c34f12ba0204058826d0caa197c2e485cd0b9618d41d784b91c060b6c6f98351047e42b405d80771b9e10541e880331c4636e4212815301ae093c14593b1149918d632f865512ba0204442834f12ba0204058826d16221edc7018df306a2373c885803307a236e40a980d7127648a41cf86349277171c2e48c1d182e25845f047b78102257458883a916f618d632f865512ba43a431a808104da1bec37383a7067a48d41b9893b152a45643db4b7b81020d3c1cf8a669623195432f85c9215a0f0416b4a4d8b920ebc25c8df31a6242b41488dce86df35fc0cf8d44869f02041e0836f02de0d3c136865f0df6380c1c2835319090dbe32f865512ba43a413685c906de0ebc16b82db1b4a42b44c1c3731c250dbe18c865f0caa2574874808104da0dbc84c888512770dcc6d282d112750dce01c85cd0b96022c07e802c86df0d3c18c865f0caa2574874808104da171c2e485cd149a0dbc039806700da08fc11182d71ac232548ce837313062dea526c6550cbe22161e082da86df0d3c18c865f0caa25748748635010209b437c86fb149a22141b7813f021a2c44709837316f72c94635812b1b0e36041918d5e96231bb432a865f0df61bcc2e385c90b9a1b9c856935d04460b5c03b837307ca2a345928c6b02562b62526c5c90272293401d90ad2226022c49d4a4d9c2635841b98e2a910b1b7418c86550cbe171c2e485cd002a008405f806f047e088c44282d71ac20dcc1d3436f92ba195432f85c9130642b41b782d6930702041368e131ac20dcc8398188869f2574040834f07820d423dbd4a514350d4632a865f05ae085c719434f86ca18d40408319074e0a2c4ae80b104da195432f85c90b9a172c1e083d11c060b5c6f98db9069e0d4411f90ad01ae01dc0398e131b9e0ba408d9099023e00cc3f68da51b1603bc3db87a3032604bc71184eb082d25760588a4c8c6b02041d0863504da02041e08e028c6b02c431a8bad26f22dec1b78081070e0e5c5f7830b04e60d9c40788630b92307432a865f079e1dfc16b8c1f298a308231ac5cd26f2171c112836f1b9e09b470990991b160d146f182170efe)) (q (ReplayFast.packedGroup 6 0x171c2e593ce85d31d6c03a811c84cf10ec3ad42178cba193423941c38dda1be4024804d0a4103de6568cfd197a15746774095808e48da000c21715ba03dc6de8095038600046b880390cba1be42e685cb11ea15642dc80fd001a424471c8d53274e285c0cc8d8c842f00046b880f71b7a085c0e180950b2a099c71c91fd1c7200046b880390cba1be42e685cb0ab216e44d8909084cf00e432e86f902ca150403193450ab1085e10b8e35038600046b88267008e0dcc8ac421781ee36f40e180950caa19348778501087210d471c8e3d1c6e16f410b873b0d9e0f4c703426781ee36f46a981c3012a00046b886550cba0ff41338591093a508c6c68199059638e42dc8c2a85970594220854084cf0ff41338095000235c42d482cb1c6e0ba491a8d8c85d3099c04080f71b7a02542b286ed0df2171c2e48125033214842938a111426182c40d8e3d0d8e2852165c0f71b7a11ec2dd8a9c84cf02543bb8e20842f171c2e48cf68387070c10b422f81f6444a0e1c1c30cba1934363846c838708bc0e185c70b9238f43bf8cfb0abe2ba43058af0845f2b7410b81c30efe157c57d42178b8e172431393531c79083618c9098840b1b1c31341c39ec619349bc93e91452171c56585cd14b208941058dd082630f4483740958cba193423a8e3b012a36a42a3865d0df2154c0008d7100721bb432685c90b9a172c0988047010600b423680fb1b1a1e3c55e8525086a4db2098c0951b5200046b886ed0caa197437c8d53038611e424f84a301d2000c275938b1b1a04c428f8ce302ca07d46de41c3800235c49c580951b5238ec6a981a30a8e197437c85530dda17242e58d8d0f1e04c45a28b3b0b5a147c2928e3708821052098c09503be0f240eb40958cba1be42a98e3b000235c4376865501fa003404a8d33267e0214024804d23462cac0c68d8d094644e43c7857b1389045e32e864d08e9025632e864d012e11d2006c04706e5000e2e485cb11b9000600087ff1c0e043c12a82511bea0d6c6e84001800238dc3ff8e07029e000c6c680f1012a34cc08b81110f5a00343e98204822f1ffc70385c70b9a0c6419183211ba2385c1538224812b000c6c680f10082000471b87ff1c0e053c2e385cd01aa00340888319064637449ae8225084e0a2c04e400d81e2010471b87ff1c0e053c01885c90b961e9c3d687b30f26107421384211c6a105c2758131068a085c6f24003800238dc3ff8e07029e00c40248095022e1eb411780031aa600fc3c687cf0386374419193a9022236a4077800d041a08d469982910c2237d211ac5cd0b9600dc3f141c3800238dc1178031012a1ffc703814f0006354c01f878d0f32045c3d68049021e195432f85c70c9a17342e5803b06b637d40e18319022203bc00380f3005a36a40428d3301320a2c13390d91c7a1b3c6f282d90d5e0ae452341c38ffe043c1ad8df5007e381c0a780310b8e17341a0935d044a379471e828b1779000e0008e37045e045c3d6809500921ffc703814f0062171c2e681c31bea000c6e8803b192a36a4079811106320c841a0935d044a385c6f28e3d05160a9c3648d330f3201fa001c1170f5a070c6fa80011c6e08bc04a80490ffe381c0a7803106464ea40888da90006003464a878d006e1f3c69982910419070e02487ff1c0e053c087835b1ba20c8c9d481111b5203bc0e18c94845f036c06c86191be9045e0008e370fa6045c102c0db019e08bc6fa8d531bca079e12e82cb224d045e01880011c6e02543ff8e07029e1e4c0218de50ffe381c2e381170682374419188ba822f043c37d85c90dce42b419e4095883a10b421083e51c7100063ff8095021e1bec373833b1c4200041df8dbc800300046d480f30ffe381c04a8319022e107c08786fb0dce0cf42e490ad1bca0d146c68043029e04443d7880706ba1ea43e3835b1bea1eb401880d703de079c3c98197083a14d471d93bb1c7102560008da901e61ffc7038117029e00c42e5809502221eb43d487ef0f8e03dc6de82051bea035c0f38191032e064c0ca8e3b1b1a354c24885d924ea038c05f8e35056a008402282ed027246243c986ad267a45e2102c7ff021e0d6c0008da901e6381c0a7809502221ebc40387ad0fa6045c2e4835d046a0d3c71e91470d9a185460c40f78792388203fc07f01a6026204ac0011b521ffc7038117029e043c01886ed0df21bec37985c70b9217342e586e706460c846e88e1700760d6c111935d234a08941a082a71bea01dc71e828b1bca34cc069804327261e6c3c887a30c1238d49b6809480031ffc70380011b7a03dc19083d11c2d03de3ff810f0df61b9c102833d01ee18446e88d330cbe19346fa82ad05222872102c0011b7a03dc69982e90ffe381c08b814f0062171c2e485cd0a624d7411283411c7a0a2c6f2820500861e3452f860d14b914c63ff86fb021e1b9c19d80011b7a0efc71040f7800236f407587ff021e1bec37380f7067a42dc19d42e981a60f5c6fa40f7800236f4075860314aa4de407aca6500f7158c52d40018ffe381c0a7810f0002035c06880cb1bea34cc6a9835b006e0a940239177192a35ac71d8d8d0f1e066c1ef40018ffe381c08b814f0b8e173471080f506320c8c1908dd11c2e00ec11191a5044a0d04153806f0516379469980f7013201ec03e91131aa6040c9d98d8d056a) (ReplayFast.packedGroup 6 0x31c0f59369025a0efc1a2801b04d238442798e0883d7022402a87b90f6620643e281f71c8616bc0f541f7824a00041ed8403275613cc1df8e4f0882109a0b1c0890106011c01b91130df21bec092810d059a07dc077808903ce011c0289369025a13ac0018de3068a388c701939b04d2058c62f8e2c83ef022416682b5008e079c2e685c72506014c3dd87df03ee378c2e685c7250600dc02980c7068a373c70181f904d218b40b1823100f238cc21a85eb1c4507de3ef8dcf27ae378a0a8c7dd025903ee3dc88190805022606b82d1066203646fc808903ee011c01b8083222603bc028800101f6139c6b4933f1b3e054423c8491091a37f46fb85af0a8e13cc2c7812e82a3035c06c8df9000203ec2708dfb0882139c6b4833105a2011c99f80890b92172c36e841502a237dc37c865d0ab2367c09286ed0aca16bc2a384f30a4a331207dc0d706620b4406c8df9011203ec0fbc19103361b742488dfc81f7022402380370106444c0778a0901f605466fe81d31be503ee2d781eb0f8a1ecc9b484eb09e6000c6fb4089808e00dc04191130f6e36141b982b31b3e37f40cb80fb02a202243d487c703d5054602380370106444c3db84e7000103ee6c282b30b5e37f2051cdad1aba45dc7274001800232bc05140d58b8e172410240a38002099c10b80d500021bec2e385cd0dce11a407d80d901ae08347238df901064a0c0518dd51c360bb40a88d75067e138c1928a5482a311a49d8937903ce197437c85c70b9200342ac84331c7e03da07dc0d5000211a49af85c70b9205448c780fb0eb610cc03181f71c9a39247228d7b09c62acc117817108020dcc2578dad10661eac044422f89c6143c29b80ef046a36b20fbc00101aa11a49af8cfb15b907a617e86ce81f70f940fb83e5024603ec326832f0dce41bc37c865d0ab23d8a0dec049045d03ee000846902a2463c06a935f007a171c2e485cd0b96091424b82e9037a4d4c02480fb1b5a00b40418d5d05b207a415a92831bfe08f464342e9800211a432a86fb0b8e19342e686e70d9e4a0c19c80a300420ba224bc3e5024506f69bd935301aa00042e48d97037a45fc2758c9087cb125c000433181ae0344695424582aa054c70741e9807e035400085c9032a0b640f482b50f8a1f2c3d0929108f2438c1228793006637549ad8dd2848b09148938cd085b306548c0907e841b03646ab41d18caa19749bb80bd03a612620decdad1c92365ca4081719c9a4e7472240d5800203540b88caf092e037c0fa83d10dda195437c85c9037a06dc0df851f0ef2324404083bf0df6197c1be8ac314de0284542417181aa05c41e48d5082a30bb400040d582e200042e385cb1a8a4f3c1338dc705b236bc1298033008e00f42e485cd1b8210bc06a8caf1b8a05446d98c970662036c0e887d1247235fc07d91130106424c9988db1041a4a120e8c0db106632bc6e285b7096105466578dc51b82371c2db83d31b6a1cec56e40d59b8e37042178d6303a2349406a83e50a72053c0a88db5193a371229cc2d91b5e079c6d880431b8e094c019878d0f3214e49e58d988a73038420ec7e91b710f960e882d90caa197c3268c970d9e424c1568a2e83a3358c0e881510839074602385cb0b9a00f4041802d01de358c6e08dc705b236bc2e3853901b636cc0f38db103f2074415a857b02221e9c3eb90d507c915ee1e9934083a3011c2e585cd007a020c01680dd0df21bec9bb80bd03a204349d98db883a3195432e85c903a204dca4b45399b8e0b646d7825300663704217857b0f26210c3c88833195e358c21785c70b9237142db84e3096232d429c457b8b8e01141f2441d995e3712198cdb51b8e1cec19842d985b236d46e382670cba171c32685cd195e371439d8331250611ca198c6550c9a325c3678af485b3099c2e385cd04ca0cc411082d91b8a358c6e386550cba171c32685cd09c611cc9a6928322d90b66023803d0cba193421e816b196611ca0b8c00102e20b64000875b0876172423c90e30b96171c9e7857b083a4d4a2bdce4908f63912277ca4f01422942276c8c911ea0284462443f88f215d42c142d98b9211e48718dbf08f613b20b8c00102e20b642e383e5886636fa16cc00104ce029400083e50cba1954052849d000213bc16c8497000210fc2e385c90c56233432e932319610b6605286550cbe09ac1308df71bce0b6415c8a3a89df029432a865d0b8e17241f2849d1c8a2a842778a9e893f1e7404c43e58caa19742e490e3093e32442cf864d26420f920b8c00102e213b413383c91c4d14c60a28bf0884f171c2e4842689db099c6e044278d9645920b8c3fd000205c4213865d094a193423980010cba0ff432a80a5094a127427685c91542171c54f85cb279e36b4277c60b154913b632e83fd0caa029424e90d726f22a9c54b85631539109e32e8655014a129424e8d99084e233499f8caf1ac637142718a96884f129410b41718df219740b7855907fa195405284a5093a2a6c0b8855d0cba0ff432a80a5094a127454b41718df219740b7855907fa195405284a5093a1084067865f0df612bc41887a126b6109c1c38383150205c454d4427884e0f441e08db8884f36dc1e48e14883b1954326914087cb125c0fa43bf9c960efc27684ef1b1d0efe72084f31b250dce024810304690d7607281f485db))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c46df401b801a008406390af26f200049c2801b1b8a138455c40d98b8e2ba204ac00d009e1be437d85c70b9a370406780db1a8a36cc0f3805527624a0c1a8810d26f2025400686fb0dce0ce41e18db8812b4d3c25c8fe917cd02266cc836f0b8e17242e68b591a06075442e8d1080ab00dc2e685cb0129014e37686f90a4210d49b1404f80020fa408b400d80aa031c00080d1019602240278d371a3a04bc0f38d3d1a52028c69a83db0bd6014c690800d1a4603e40c980d9080e12849b440d9814634d400083e90cba13cc2788d3b1a72124422093a2801b00040518d3507b600348bb8d1f1a76066c27993d510dd014e068804f011234dc0978d3d019634740f38d29014634d42f580d9008e325402940d98002171c2e4803b01b2277a029c04f01a202240658d1d03ce34a469b812f1a7a028c69a85eb008e000437686f90b8e172469180530072056469882cd039e4f0493a851b1a76317c0cb826316aa03662e88d2680a703440278d230112032c68e8d37018e036414f8053009e034404480cb1a3a34dc0108d31000204bc69e8d270ba2347c37d85c70dce0b340e79275238634ec696833d032e0c8c58640d99a461bec3738053004234c416681cf24ea470c69d835b067235ac0cb8a0080a707dc698404f81120364063804f041a0d44023808303ce386c6f48053022603ec0fb8e26822717342e392831baa4cfc6ba82470516039a07dc0d9009e022400085cd0b8e4a0c6ea80fb0ba239241068047006e020c88980c70df21bec0868e2704d6020c01b86ed0df217242e582cd017a07440e993cd2172059428f405381b2013c2e680890b8e4a0c6ea820d03ce37a40fc8047006e020c88980ef06a2014402980c70f9a1f4c3d681131b223edc1a28e270786382a089ce1b006e044a07dc0d9009e03ec7134113837a1f6c6ba40fb81120f0c02780d9011208340f38de906a2386c2e685c72506375402880530df617243738e0b06720c7c60893a50f9e20041ac822d1c4e0b345d4404f81120d3c065804f022603ec6aa8001011204bc6ae85cd0b8e4a0c6a385d11a9217ac1e98d591aba171c2e48d4d0e763402089c0cb009e03ec6aa8001011204bc6ae85cd0b8e4a0c6a385d1006e031c2e48441022635041a78d490bd627840c58d4d068a310a089c4410002032c02780fb1aaa0f6c044812f1aba17342e392831a8e174401b80c70092057c0c580791a9a09746a485eb0226207c1f7411383f2015402987df0faa20ac11993a506a6187207dc001011204bc065804f1aba17342e392831a8e17440638003086a07ac2458d5b009a00042e390730b5e03ec1b98d051a8635642a384e1195503ee01b86ed0df2171c6a0851f031635341a78d49068a3102027c04f014712340f5404f8112013c1528001008e4cfc37c917706e605bc01b8083222603bc0f3812f0b9a171c94180cb00a21bb42e4852501f611e405181131abe35e46b28d671ae617442f584f319a5044e02880550002139c08987a70f5a208c40e83f100020fa46eb93ab19fd028e6cb8ddb014635ec70f8e45033613cc19283de81f7022404180c701820bc4073404f808e00dc04191130112079c09785cd0b8e4a0c02780c70df603ec09680c1056a0b34163817303d6058c0ba8dce82c703bc000865d0df217246be8d811b06363c56c81f907b64354546855902c61f620f5c5c90b960b720bac00102e6174404180c7025a0304044915b008e00dc88981e70dda1be437d85c70b921b9c0de82b3026e156ca588003010205d46bc8d6703d635ca0bac08322b61bb406380c12962020437d86e70df2156c00085d10322011c01b911301de079c2e385c902ea0c941a88e1d1bc238640f5cc8b0bd633a20bac05100a6171c08887a70f5a1efc3e993a5041e36746f68009191605d20b9c0890106031c09680c1059a04bc719412d81f6020c044812f018e04b46cb81f71c6504b62e680890b8e4a0c0978083008e00dc88980ef01f611e4248848d025a031c0f5819702e507ae6be81f71b4905ce2e680890b8e4a0c0978083008e00dc88980ef01f611e4248848d025a1bec37386ed0df2156c0f380c7000219540f581f70ef205cc04082050ba2373a102c5c7168e15ac5a641f7839e0b3405e41eb8002171c2e48d8115b217442a38ce882e7173404485c7250604bc0418047006e444c07780fb08f21244246812d0df61b9c37686f90ab6079c0f0805100020fa432a865f0ef207641c28081037a05cc6b98de71ba6375c0fb87d30f5a04449d4832503d507de9d28325064607ae70c83cb1c1105ce02380370106444c077808903ce17342e39283009e014402a800107d20f6c0b98d6719fe07ac3d3882319c2100a0f5c1e70b9a171c9418dc9008e00dc041911301de04449d483251bbe0f2c6f0417380020f6c2e485eb27562a344128dcf02c7000401a85c70b9207e42e8801102e633a2096c6fb0dce1bb437c855b0112079c02780c7000200d432f85c70b9237b46ec8dab1b2a390c72781f9025a0f6c2e885eb27562d546748825039e00441c2817318f104be2218426825b064405e82cd1c5d03ee07d81910326066c36e84911b5503ee0448083008e00dc88980ef03ce014402a80c70002058c0608479092212340968ded1bce0f6c27980fb025d04b637c86fb024a0434077808900a2) (ReplayFast.packedGroup 6 0x23c409680a125b224f2096c03b007a04b48cc42458fe60d4c18392e306521394702412d846a074444e884d025e03ec47887030e3a181c39e812d0a5625a44678944825b074444e884d01f623c4381812f0e3a181c39e85270e7e225c833889f10b204b4089867100ce005c122835312c625d44b6828107521a9430f873512ee1a24359951525aa0b842b285f905b63ea428e863521d509160e888f1025e08d444b9067025a254c30f933712a908d6478803b007a48a412281e9936625cc0d9898a83a303ec089867111e21c0c01d803d046904b607d81130ce204bc47887030e3a1d2c01c803b0b8a074445488a7114a218c426878520ea1d741c3838d03d204b43b7873f0e7a0d3419b893d128a0d0ca8d4235a0ea1d741c681e9046a091633d87bc846b03ec4788703022619c43ae81f980ce0194034806b18b107a64a8922913150746896812e825b171401d803d0c0e183c2f185e50ce6003c4bb89b712aa0e3c5a7411391e204bc089891703f2261c05089688227044c0fc88b0822723c4097812d070e044c11a412d806e00ec0968245122904b609780fb11e21c0c38e874b006e00ec050891304ee465408982f112ee0e7c1568873127a19f444f889d061225cc42d855481f704b413481d101f6248a0e8c269025a03ec48b81d103d2246a11ac235122909a6096803700762494122c2770d0630ba096c12d11ed074633f8037007a114c23a412d825a04344f2810d1366148c0e841e98aba26ba096c12f0eca23c4134829f055609142b281e9293204b20f4c705025e1c74337810d007200dc01d806900d61dfc19b81e90c620d34344861511124b8414782911d0509164788269053e0aac09791fd103609140f4c77f245207a2155cb8d12890a7e468826904160c64478806700d20d8c0338039007601ac2a191fd1e163f9c1908fe084d323c4097839704cf231c05088c0848b1dfc4aa423d806e00ec01e8fdd1cfa0a448084217842e3c720e3c591038e41ea11ac0a1122508ce2ba8b40846315d434a9304845f183c4ef42178e060c94191871682b3056423a420f8b86460a106c2931fa908163be89f283f30e5408941f79f060c947d041e79eda49a479e40fb874603ea0acc44f097d04be0ac81e7025d07ae05d90a527e1079e46881e713b61dec2b189f483d326340d9897683cf2344447815911a2158c3bd897b0366264a0ebc295121d07460de81b3039f262c0868992837b25cc086897a82b3056447d418b978e1cc4a7541738cda19c448f415982e61dec35483b7050205641c083850de20f3c16d8f6300ca004c2cb91d5017d05d64b7894d06a6273a0b9c6a9076e0a04033806500d201ac5e38b15215105663bd86a9076e0a040ac82db05ee3d8c0358065006e00f42cb84bf08ed058e4bd895906a627d20acc065002a004c5a881cb0263165c05f412f9302270c4fc81b3132d04b64af894f0ad62532089c2f128e104363898b6881f709dc34093968097012c02386610cb20b7a07cc0f90b0a16344cd40f99202160448140ef82ee0c54a1640d9a1ce492c11d40c7a4f2003c9de408980e601dc091811d001e50da028cc5d155d013e5448051152a022454080c7150a03640278a8f01de0224540804f151e1a740078a5101f6229407c87850c0e41d45108677096a07a207dc051152a498454840f99512014454a8a910e3a033e453884d21ee2a0a027c051152a2a440078a510e02033c546860f009e014454a8a89018e2a140448a8101b315ac8398a86819f031c54280891502014454a8a890dd2033c2b2856b0af22a1c50284590a8a41ea067c0c7150a022454092570c0e014454a8a91001e2944380804f809e3302063ca89018e14a454140c780a22a545448571019e2a3c548881b018e2a2a067ca91018e2a2c06780d901df1dfc54940d99512014454a85710abe036454340cf80a22a54393800f14a21c04067889c81b3022454084590cda1a740288a95001e294438086e70dca41d4510867705fa4aa425a8a39191e468492740c7818e2a22044ca9101122a240288a950aea003c52887010e3a2d0445380cf909a013c3a040c78e26028a044c0891521028e54980958ac62a0a044d1fd150501561918f2480a32a0c54485630ef62a4a027c35314d1000e001800d1afe006e32686e7026202a2001c04f0036014406390af0caa049c001864d0dce04c47b14051a6f202a4001401b8c9a197400083e908d9000e001801b0df219742ac87591ec5006e027800d00020fa42e385c90b9a006c6e08051046a0154025804d1a8a03346d99283025e337c68889e080a3003400d8dc1009e171c2e680fd00a235140668db325060222028c001001a006c6e080fd1ac6139c077805101460fb46df40898002358c27383e90b8e04bc66f8ab080370034063808880070034063800300363704044c0cf01b6351420e8db28037013c06380030c064de40068001003603f46b184e71571006e00685c9046a0154031804b009a27b46a28d11019a109c6d94003809e003400083e90b8e19342e686e7012a000c02a8d45019a36cc941812f19be006c1e7906e803704bc6cc836f0b8e2d6404481d7091607aa001c095001a013c063800107d21be432f86fb0c9a008408690af26f2006c00192790882036466f8427073e0aaa001c0011b8a014c2708003194a)) (q (ReplayFast.packedGroup 6 0x194034806b047a22dc334870f27fe1a3407d801700d20eb411d896306a61c8ca1d92e1151a181c424423d81f624dc9ff83ad131d059e0b1916b039e158c2af89aa82c705cc0b18173045e075c4f981731212019c00a81670b3a272409d877712f604ac7a283d31e95059e0b98909002603ec03280bd12721a340338015047a0eb44bd81391326099c4f5873102ce0f1474e42678e5a50aa11ec17301f624e45e389f513d625ec4ee8557137908be0eb817313e603ec49c81f90766168c5e3897b13ea058c4f58709287507e64a7817312b2158c4a241d7821a1df447d41cf935e276a0dec275057904be097822e82e71dec08688fa80ab015481683251e3904be30a860b13d1043647882b105820434163817301f6019c0328037007601a40de8363025e0c0c1668397039e278c48f895105ca0d4c8068fcf052a39d20e7c2c702e61c140e781d705ca500c48741d780d2019c1b1803700762554490820b06a63f641498e6a839f019416380fb00d20c0c0b99135114e213403383630e3a4b044aa892106a608f2097c1bd01420b040978681074651c49cb82e104f60b4496081ce837b0b041338397037a1a0414f41bd84ce0b0409781730d2e0ac438e8069058e01ac0868631072e07e403280fb06060b640de803700761c1433386151fae4b8473d901d063e075a16cc2c712ed07e6163897705820b840fc817305ca244a168c2c711d50ac616082c702e61a5c097803900760e8415882b3066e0d34478871d059a25dc0de89130e0a199c30a82e525c10b361638173025e02844c689152a16073a163c77f058304bc47b42ad86124a8a11ec705007608f47e785d10e7d05ce09780fb12721dfc0b982ad01f604bc49c89350d120ac448682c707360b02163c0fb025e24e40b982b1121a24d434482ad001e00e401d9087058324a4a91892a856300e401d83a5137651c2156c00f01f600e401d8387210e24a449580a1126d05ce07d812f127205cc3bf893482e703ec0b9892e83f30e8ca38417381f6249c07d812f1272043449986670d121ab43888039006e00ec034806b03f224341d182a905c224dc31881730e3a18549708055863e01520fcc0fb025e24e40868933041605ce07d812f1272043449986670d5a1c442e1874b007200ec01e806900d624dc318871d0c2a22242ea8f0d1fe2215426f831c825f0ac40b981f9058204bc8cd82e5055a258a097c2c103f20ac407d812f12550b0607d88b503f2230415881730d1200dc01d82ad22660b841c382a9122a028449142b18e021c34385812d13650ab60b986690d1200dc01e91351152216443886b483f30ab407d82b3116207e4493838f056107e60b982ad056622c4334868903f225a44a2872905b107e60b986ad055a22c417282c100ca03ec0348303007200f40fc90171e2507e615682b303f222c2160c2b3070e0ac607d82c1125e251438782b0858303ec033806500d201ac38688b7056305cc439889720ce44d446042ad806e00ec13d8395259109a61ca82a8848b1c9c163412f825e24a20b9c245059a05cc16882ad182a09a2156c67501f600ec01e82b10cda24bc4d985e3055a181c4da912d1152218c8cf896885630ac44a7855f182a2532158c03700761c3c17482c1114a1e143ae838705620dda174c71d13710b4612289b6853f09ec9cb4173859a00ec01e82d10cea1ef40b942699236157c48e417381f609a41c3839f053e05cc48682df84ea2c62134c037007621ac134891285a30b341348976859b091416882cc85bb0e3436a42d1801e03ec497812d13661c2c159919b130d0b3612282d105990b66387951e85a303ec4a29075112e419c89a892e859b09144b442c78ae21d9a160c0fb006e00f4a4891030d2a11c44964245848a23aa159c0390076003c1c99086855b00ec01e8b5e848b305412242ab81f6005c4d089c729b627a2134c00f007200dc01d826901420a7c843891510d6263214fc39f07262452134c03700762bd4491839f10d509162b088d8846b0c1c10741d1a11e419c2bc864082eb22a442c84ac825f1ca4160412d807600f433d85e682371a243594113808214c207dc12f01f623c43818113025a046c4b480a1130e48a44a29075071e082c1a9830709e9046e09680fb022604bc478811b02ea258c40b889f113a225c42d884d20ce0744667897683a300dc01e847112ca08cc4d74175823604b408980fb11e20a04914893d20ea227c42d8bd711be25d430a85c90d4a25dc5b9856112dd046e08980fb00ce0194034806b0236316491488f1025e0284463411b825e23c4050811b2452231a08dc0fb11e21c0c097871d025a170c3a59071113a08d41228881098a227c42d855502260744050828b056a24fc4aa817505021a7c1d482f705ae08a408d8b72848b23c41a6812d01f604bc3a5871d0226170c0e886710e0600dc01e83050c36302c97e89550d2a11c44a0423591e204b407d812f20e22274426874b0e3a044c2e181d10b9e1c0c3ac91bf0e82514c11a8881060a091430d871912a6252c2fb856112990916033806906c6003c1e694e0846b00e401e84db09b23c641e68f2083a341d41c78353060e5342096c113025e03ec47887030e3a1d2c033803d00d2074444e884d046a0d8c09689b312e625441a9838f048a1d02096c23503a2225c8478113025e) (ReplayFast.packedGroup 6 0x4c97743eb802620ba1f2c01322b90f7e009906487b7004c8aa43cb8026459a1e1c01311250efe00991708737004c8314377802644ba1b5c01322410da6009911c86cf004c314402d802600b203cc01300f10d6e3ab875503110d6612482551d85086e149828f1ca5048e3a994e8823b004c37b8315062609ec60240898df21bbc37a86e9199500a6044807300ee0474091802904360fea070c0e1174d0d463378b8a869f1bf461842c78e0a26fa11cc69d058d02460488238825f167c09743498dea031a1a3c757181d0d0e3b2843e867f1a5c36c433d8afe45420d5c7050355041e0a2810681e703cc9bf403d861a00f219dc5991bd50ce61dc89d08663032464f432f8cea0fca194c00f24090c9e00785fa863b003c19c4305801e0cfa176c00f06750ba6007871885b30bf41ca941085a3196432b42cd83965472163c44f1911087633a821c8583003ca1042bd8eb64322159c73521bd0a863828888853f1d54a0b41ab8e3a4ff2088c7092805041e078811081f30a8407340478f0a41dc18492bd0c760d9a00fc8091075007600994d722b10066471801d00320134023849b0b4a1164083801f00c606ac23688f901f21c4c1fd40f9803a0134023849b0032169422c810708e64b5c1d1829e8033238c00e9073003203e42af855d138103e64d6856313a5006600e844f008e0134083847300ba006400f8063250203e483741078c96194424e401d803a23f207cc3a3215d007607c8453003a017400c801f00c60fec08342b189ce03c40a283ec803b0074155c8e30357158c46a401d803a06ac07c805d003219eca578813215d06ae00e952d132a25fc05089f6803b007428988f8803b00744d288f9070e238c07c83971322255c2ba83090e9a229483b836902de114c0d5401d91c6007448089a91286144c15591fd13310aae1c3857912ce1c2433c871d10a20d4c1838533114d00764718233114e21348c285750e3a03e402f804d0092018400e895b0e120aac26682b10a421cd44bf836313da0d4c46783070e820d1c2f585b720690ac638485270e820d4c4bf42ab80be013402380630b52272c2a0852d0bb5007647180f90466229c426871d003a181c87b82ab128d007628986790e26007400f806100c646b496d821f054e52ba155d0f7119e25aa14fc05d003242ba07cc0470092169c47e80f9055624144e6899d05620a7c3a688a5224a0acc753819328ca26c2159c04d009206647b0847b1ec90ac6026804705610aae15580f9009a011c15e82c10566011c02485bb1dda06647b242c19206157c48542bd9336157c4d442ab81f21dfc155890113360af42898387072e0dac4c242bd934a1c744d18c01133d0aae026804705560ace14f82b187924112155c047009216ec7768f65033222ba14fc04d008e3f1475c847b1f8109a62db8fc4847b4cac5b7423980260a1431c422f801e0cf2111c5052419085e10b91fd15ba14a45a1421796662cc42968b34840b057409c813f0a2e4ab20fcc47508e610ec07184be80ff0a4c03f41e988f210fc2c185691695075e0a780d107d643720e7c6670cd2311a0b9c02f01921e0a0b1c02f0f221e6c04d413b80e201bc317413781761aac1da91cc825f004c3558735082218144ea80b9047244bc41781370a4904b6381870f1131031e0b280c6821b199c390852d13ad03ee390806b8a5a28fa034c84d230a1c8c1a988cf068e181c5e6406785e2492c16a90e5209d01960128029031900f60078399067100ee34082a9055e07fc1114039878a493200aceaf1f160ae47ca4013802600544688563007225c2009c013118d00e60d988f0806f467c8be840e80270acc009401582e604344fd8013001e04b400a8204802f3aec15c8f92802b05cc07d89390026005417082e5124a0e7ca38401582e6279c356806900d618c40b980fb12721a3408689fb0026005c03482b3132608ec4bd8275109243b44f5401380ca01ac00981d7097e00dc01e84768027043447d80fb002a004c49b4015802608f40b182e103f205cc17289f50cd2005401d8922802b4ffc4c74013847a058c01c80150026168c1dc89d102e63d8a00ac2e102e603ec49c82e500762492009c03903f2058c17080fb00ce005400988ff075a00ec9e4890d027624c41c79075113a1fcc0fc870901f6019c01b806906c624a4183835302560c9c1488e5a802708f400980fb00ca02f401c816305c20b941d6803b03f203ec033801700d208ec1b1891306a6059a01dc037007609a201cc17311ee08f401c81f902c603ec033806500d201ac1b188b70cd204bc1a9806901f6005c11d801300ca02f4170803700760b949ff891505520f040b3412f81f624a49ff8962807308f40fc81d700ce00e401d803d00d201ac1b1822f0766530ca5b86e30e3618bc2f281cf03d204bc10b83530ac625a210bc6690e12085c44442678cd24ffa11ec1d715ea07e4033806900d608f41d98cb712ee0d8c4e389d90a820d4c2969030847b075c57a817313e603ec49a816308f207e403380650026005c03480bd120e08ec4bb8363060e0d4c3918167075a26341c59251081220343fc82aa82cf3b4415c8ffa82c711e40fc81d701f6058c0b3823d126a0ecc1d6890712ee2634909838b24a206f440682ab230a04ac397834906a62bd211ec1630cd2059c0fc80fb00ce))) (q (q (ReplayFast.packedGroup 6 0x35e1b7906081a7035c06942af8d060aba06dc65701b509b6078826c825f281450b89fd140204bc5084463a3e2118a3b7cf7d03263d723a3c6291f2d126623b8bcf089e10f415e83e10931187630e87471d511d6ea0d911a800f05240034759995e33c23a6c43d08ed147e28f82ec8ba74ca40bb85d28a3f147c19b440388060bb21a2cf411f9a06847b743258e2e0c941908fce800f0d14003462b808218aa3a3c19b1de119b6336819b03263dd23a2c07717251d0e2278fa68e772bec548838b14c51cb604284768ca3194490847258c9653ea0a2c6ad0e49045608a81448e4b2b8c9a846d18e8a1b443a34719a78607720b3c35302ce403a38bcfd1201a0c8c78947118d5a269c30a8c108dcb2c3c5918389160907de0fb8efb1dfa0c7c77f46d38dca1b4c79183231fc91b963698321063e3c2236cc19d1dc11b56685945d1a051b4e7ef8f1b064a40a235bd33308ce1ada315c0450c5505160a28ef302923bf2365cf7303263d1235cc6ad0b92189c64b4025804a478a355c6ab0326065c7b446ab9e6a066c7c046299f7e1abc7dc40dd81ba2d5c3078b5481bb18545ae402b8b9600aa041c0dd010618a436e445780821aaa20bc49b08ae105a32bc0d70cad036e06d86568cdb3cc40cb8f488c63064c0cd8f7a822b053433640db81b618c204cc07d0332437408a87c705ca22f2017c07d005e1e440b9879b05ca0262100c201044a1ade2e686fe8d67094412c8fd682e705cc3d092a48d57010c01f8e9883ef07dc19083231f09183637793ae833f3dcc0cf8f448bd709643064145829e05340a28f3883cf079c2f540cb81963ab40648e608d1f06640cd8ecc8cdb054c0a38ef48caf4a4c9478ec88c8316e481146198c323a4231ccead1e6e06947ce40cb81a2032c72a4635888a1502319c6b90c661ada058c6690e0602c2318c0cd1d69108621090588c5b16ec2dc905c8c5700fc75140d3819a034c7284629a962030230fc7810a820f149e4461d833a06647b4461b833a066477c461983323bda308c1991eb918362189394838b071489d46098abe2b522fdc675182517e62b8856715a909362b6886c8497092c126825704923ff2126c24b1fee0934809424b8496096412a8ff88bef0c841928fda84bb097411d45d3a45600b223ecc5d08fa32a21a7c315069d12e64678c0d119e43dc5fb44af86fe0e0425786f10cb6526a257d14d211612ba219d329075650320e0c3a923ce0d1c99484b880d71dec0358ad0825f1854859406b95aa29c4394836515920e5c3bf8acf025e22a44538863109a17dc52c92291472291456681c1157a01ac5d541c18b920d949148a39061a003c56a87571592236c2e984330e6a2ab41d583c5280a042c0c386ff23fa283419494db01160d242bc8a9b26260702097c8db1b8608cc9fa9135157a2a6c50689ff21fa479c097813705ea41a22fbcacf280e2eaa2f5cf331eda066475541e783ce06540c98ea0800f0ae400345e58f4a4f1a2f1c0a115f1176e0d98a9688d715ac55e432d8cfe0cb423540cf861a178c54980cf0efe2a3a067c30d151229a454887230bc62a4c18786fd07421dec54a85db019e18542898a8a8bc70c342f18a888bb71ca4a48885127ea28e42b88a050bb62a12241c22d0b12100424145e3861a02522edc3bb152a23242ba856b15022a1c246929e8873189c21c90e3264917662af8ac48ba3158c53640a381462a2226bc60f09ad173e1b491068b8309dc2e3867d0cc50b7613982dc8b4b19c458e458f84e60e34979457da46244d2241c0ad0d32455c20287fb0c8e120a2bdc1ff043d00c6018937c8ab7040ca12441380e6104a2a2c6ab0a89156675a8f8f05723e622aacabf0afa2b222a3c7290e4a1c9c61a4545817646e2100c201044914e6740820d841a0a3c14a8e78841b083473944f19e5640f47f784f10a71121605684848a730c9450e4537945a0e2452e430380e201dc1814533852239fa298c0bb26690d0e1a1856b0af22c9a295c579235514867f1902706463c7a28fc30f0441146e43e860f0da6220a22fc45d08bd05de18a817706fd145e21c862e89c71c1c62b42a186a61c8c3a0420b872e1dfc28985170ef6082c340906f0dd649341e3911904122bac57c8afd14fe0d4c39182a084171dec55d877b072e1dfc2898517146a138c8f386eb20de199410544e38a262bac57c8afd13fe19bca24420b95d62be457e8a7f041618541a9872323fa138a28bc77b2a52299a287c3c5063913d696588a889e718dc27985f088df1a3c3448bd482a309e423740af8e3a15ac3b340478716011a003c24917121e94057800700120542278ce87052a3fba272ca3114c64b6454844e38e0a4bb43a144df85ca515a26dc0ed2676473c25f44c5806600bc2628e6d123226241c4894889b319ec3ab8663220e0a1c5cd802c898b00bc0198e6f1ce213c472c44b9862a0dda07fc0ff28a1091e12383250fa61eb4083426d84920d14190841e8027004c13644b1802631c2257c0130f6112b60098c2c88bf004c22f44a180262f1224bc01328f112360098ca088f7004c602447180264c5a13ec01304f911a60099090887f004c3cb4433802648fa213c013268d1076009948c8813004ca19431180260c42203c013283d100e009883687f7004c3e143f380264d121f8c013261d0fbe00992c287db) (ReplayFast.packedGroup 6 0x1b1c9d0825f047e476c2aa825309624784096869503961c6c33887a526091e9e98f87ab0efe1e9a3d5c36106be1e423d3c55509621e862b187a08f4b158c4468a248f43328c51e8a5515060e2c156479f887610d41f3479da08e16ec7dd479b8d3a116433b83c28f2f097c1b74795871a072a3c9c38d071e29422aaca930aaa2bea3b7cbd3175e2ed40508bd08e7f1c7495f873e8d7b1d542a982690cb21dbc35e42c78a5a0b1a3afc17f07351d467de85b920951c5638a8ca70a5a14a4661427f84fe454a134c75f04d11d1e3a887468f2312f425d80788e9b1d342dc85bb20811dbe14e86508eb316e477181991eb109a63ac82691f911d863aa91308ebf16ac2d785ad1f851d662dc85bb20b50cce10883328e171c2c98244498892211456f47518b5616bc7d8474d9f6216dc7d747479f6616e4821472d8b761ae677081991ead124e57a8a61145e2be42498a8e891b1afc24646b395ae2c82317cb63164a2c6c0d98b38896312c457e45858b0a2bd22d2c30b0f15161654785e314f1160e3c98ad08adb2adc2ae8ad08aab2fcc57f44fd9e1e0ae474844b189622aea26fc6bf28b112c654a81b314fd12662ae8ace88e711cc35f8662892715e496c907924c112363628662891319c49ff447d8d3a128a23bc71d0e124fd41a9922288ab1c243838bfa87f343cc1fc4451881e29e221ecc6d1792103c61e43a196121b3a1a2c67529550cc62068218862f2a0c51e85a514490a2683c926a8047008ca7942838ac62b6a04dc09b09fa0cc2032c3cf00c9068e0d18eb2833f067c763425395522a9454080a114d509369d8860303bd042e129825904960d047e740d7851236ea047c1c90499022e5038aa90af22a72040c10324dd0196045865d0c9a1ab403284950f024de40474065878201941e8808b0a4e3d8c3bd83a1072e02040c4810b0506035c717857908f9035e2e486ad0b8e189c84e80d70d724d4c3b742838b92171c06e834482171ab463f87588117019404586ad0782540c3c0875f07420e5c04687551866140c27d810b062d023e83986ad18fe2d240468603295d0236266908481172d9403286ad0f020e5c1e083a107461d843af808b07a2023404741c985062b842c28ac8811f06243a88051011e0a0c0e493e302be079c9d892448393495c0e48554850715b42bc8ad483931d4484e84fb0e8e07240a2876e811f2d2435685a70c9e155422293e300e6057c31781e7017e030c141808f254d0d1650b8a0d141e286c50086890e3a02bc38492f48687285c50d8a050142280a046c0650d5a0d0c04583d10882150ca3d8c7f00e6057c33d83c10c5e4f2489587810ea20e8c1cb90cb031202340f34343811601941e884410d5a150c63f807302be495c1e093c90f021d7c3a8876107460e841cb818903ce124424483450af650d40a241e983d2160c1a18b2e81170194045411d8df60472213c48d20f5107674f8edc848309043c843758cd6137a046c08d0f29095612a86b286931144a7b42198d3a086219cc6ef0691058e2cd8338819303240b140ab8e6a02aa16bc755084d0af6007841c851338c40cb8da6849b283450d856b141d07668f58a0e83af160c1a1824c81af141424880d682b340849298f9681172824506855d141d01961e6808b00ca075a045c08b07a201941e083a327620562045c1d9011611dc21e81d283b3075404541d7a5e23d8a0eac44103a705942a141cb946228840508a1e831b1ccca5c408b87a2019404583c103b204d40c684410a8506363a685428117063403292f1032216842cf81d31ec60e1c3b0839707460e845a4808b00a107268d690ff087a48648ef408b8d5a022c0fc8bcf1612115406082d7265a07242548a23155229ac5158a808393075c7dc418d80ca0f040acc1d50a0a076a045c0e318e501961ba808b0392072c0328733298652c45a480c080cb1ab43af837503961e043a88761072e0e8c61993b1011607240e586ad00ca06340138159051211149f18073267a18bc39a810a85134ec424c84b082b32d242208c7f02b202ec249828905790dd61e883748963193c2aa41d79e4e38947148e85205e075c7f54375a7c20f041ba44378a4a10dc20a43758962462c39683750b3e126a396c5030a1607721bac4b10d5a0dd43af85a109ff52c43bc864b0cb222848bd854286eb12c43cb8049026a040c27f83750a86063421e872c8f2f2d2425886ad03ba16843c087510ec20e5c1d186030eb20b44a3f43758eae0dd2258c7970782167c22081dd026a150a1bac37509621bfa04ece63026602723ccce6305223e1a327c64f0f322aa42b58a9a8f3315a42ba8ad48f2f1ab463f464f95c22a742c08ac889334914584864f09311e5616790ce89db13b447e46dda3c24f7486c92d08bf31b749cc93b1089e1fd208dd1052212046a2aad04929464082235c46b15c217e4563446b8aaa17e4235479394e20284543432d866e0cb4176479180b2090c187831c8e2f098c38b475f8ebe1e02017c425005d1e3e34485470f1b4aec35a47838cce19ac516411f82ee2e1c08f47178a3e089a101c023040642d2355d08b23e20e02347c0e3239118e622290828c3b1874a3943458d560d12069c68f0c71032e06980ca8d1f1a3c74d8f488cdb19b47a74325864a1c5a32bc31300590dbe101823a864b0c94788831f1e09)) (q (ReplayFast.packedGroup 6 0xf4c2ad944b04aa45dc87d810f16c21e5c04c4027802e086c005802b004e0f4ca94823d04d215442b2874d0a26045406480870f0622a4453885b109a00ec14792d70cfe11b4380804f07d2175c29b403b944e28c407d8a2c804f005c10d800b00565264a94917700b6512c289931508a60f4c1e280270b3219fc23a843b054612fa013c513058e043c04e812e802f002c1e281a90016086c1e988410dd21af42fa85130056005c2cc8b0100762e3c03a8362802f002c10d83d30d02210437486bd22ee1bac01c804f00b615441e286e30a2605bc01587550b5209543fa848b2a22198c013826f0b0a12c41a18797264e1a24846875929b242c40a28017146d00be0658750801700ac10d800b005e029c1ec80e702fb19fca574115952a28d41c48a6681932cf454740a7814e0ea413485650e9a144c2c284b103961a248d588a9114a41dc06492d681db16dc2dc8e668193003c02784e506a214da053c269039a0f1c11e85650a26029c10589ff0d2e1db44538839038a0b945168b07085228c2017c00b04d2154410d802b035217d49b088410dc61a0413485650a260f1c0e6823d0b521fd4053820b219a1a1435182170c4e229c41c82690aca00bc0e240a784d207341de402f81921abc06481450c4a0d043698a630c2a2972005c21b0056114c00583d9005e029ca2580ed0b325262076d3390cfe10ec23a40a7805e1d7c005821b0a260f64170802b08a612940b7875510821a0417886e90aa6497c2b29339087611d414d86630d0a09fc02784b1010e22a442c86b50c76199c8468a74805f002c10d851307b24c7407682e100561294017944b041a082c0c181812652040401693d9283615948bb82550b5242ec96b867f0dc60bac0e085fd08264f0c0be8115014e1d6450a420d8a260b8425282eb0e2e0cdc1638783068612c42bc868909ea021ea8a8dc3158500be005821b0a260f6498e80ed05c200ac22984a50eaa0a2c42086810bea0bc437186e90dd60bac8a18553249a095485d8663053217f489d826f05360454315802e801700ac229821b00161d7c04383a90ebe082c22984a50a260b242a986e920de199410685790ae2282a106c9ff0d2e1db445488a710b220e410642c98ebe114c12a867f07c908364ff8697038a05d435a82e5145a185451841c595ea29e450a8ab524ce2b02043c8410d021ba486683c704aa1af2005c02b08a6086c17484652896114c2528513077a161425887830396002c04381750e8e154c0a283c7041a1bbc35285488017144c2c2878309620ef4a2581c5094a15948bb82550b5211e424581750016181c0a282c90c010baea94936080170ad4289816f0b0a12c43c191ab02ea22a44558607028a21643c387c10bd21b7430090d900150ba642086e9078e1af40e68255165a0ef2163c493142908f6320823d1f310a4e393872914dd09fe0278a7915f2213c5234255891e16a2123c5590c8216e480482b91dd508f62db8f9a843b298457b838b151d05d60ba91aa843700ac3c042178a8e1d9a0d4c79d0b6e16e47dc4133884a414a06ece890b7639a2064c62d1f8e16dc7e540a78c5604cc7318f871f463acc12880c8805f00bc3178715013b1d647dd402f8aca151c01788a9114e1f9442c884d03521e3c3198667221603743b787590a7a029c04e41a995da2bd453c85e30972093c63d417d8f061e3a0b9c56318c505260a48e77052a3f4a0a4c293051e39c204cd01f1fda0264147903a821f2c1c10b94d90eb21e62065c5ab0b5e3eea04ccf59200640ec79482471fd9021e2bc8571166216d45a1407d82ae17aa038c1491e7d00be237876c80171314065862b005e01c421885b91f3e3cec7588fad0296002a038c62b0b7e3b6c81f902b20323d4c73f842504aa054c04c91b0805f032c017843100e21b94359852d256e2cfa038c0cb0c5616e47cf81a70352052c00581731cc900be2df802f0dca1acc40d8b1f01422c5a017c1e3010e00bc09581991d9601c410d8b70805f3d1c72f8ea5005e0a4c03e82ea810f29e434486b5005e0664038821b16d500be12b862b1cbe3d7c0178ea480e33b0418f8ed480571d54015875f021e09a41f685a9010e19d403894ae821f00ac3af839b096a16a425d408785fa44f42d486bc805705f401587a70f4a1d32038c6750d3a087411c8087047a106a015c02b210a134c26a86ef0dfa114c33a84bd02fa52bc3a6877f0eaa0bf43cd83c3013e1a6c827802d04260ccc9db873b00e21e848634071958a2a9c1638af08057114c0be867508da52bc3a682690efe1d542a79445278a043c17b869f104209fc86183170d9e11a403881cd07ee0b5417491f700561bfc85f85550f2a033a087c17d0cea5114229846d07d21dfc08790c70ac6028c4698ab6862f19d4236946b0b521a741a2849d279e2dbc20d410f82de09a42b28afb15fe292c5498ab90e3a14bc935833f0e0e229c3ce8835039a0f14274946b062e043c20147a78efe155218bcaff14962a4c532871d06121daa0bec4530cea05f418b84bd8d3e0b5a18bc4bd0efe15542588563062d12f6229817d0cea1afc1e1417d82fa12ee25d84bd0cea114c3aa941b0aa61afc363848d0dd2135474a802d04f207fc30192db274105f625e84b508a61dfc3aa856522ee16a40e6817d263e1eac3d382f70d3e208413f90c305aa) (ReplayFast.packedGroup 6 0x5760ae913f06fd11b653585db150111a651e8a39036628da113cac314de2aac0d98a8480030004113429980020a6222ac00108d9056e000815a885700045cb410180020402214c00109190fce000876087d30004a8843dd800211ca1dac0010b9d0a76000829c81ff000407f437380021362102c00104090d1e0008346867300045cf41238002048a193c0010671031e00080c685bb000423d42cd8002339a160c00129a90ac60008586854f00045b942a58002506212bc001101509260008326845f0004288422580024ab210dc0012555085e000850c83a7000427d41c3800243320e0c00121a5068e0008662822f045c55b41a184924d9a0c9c4ab15a105f638e872914f505c61c98328800b1b7c00241438f2628841c58a1c823f4ca423a411d83823c0a08bc3dd14d9045630e80d30c521abc36c904881ab064c06a821704ad044e089811503463db208ac197033a3aaa089c21b1f79042e1c5811481ef1a5c1da405b8a4e016a074ccc9058103560cb81a080cb15cc90a40538cee0472026c71d08d101261ca817c806b1c0c22a401d8e5e13ca00dc30d0959005e0b5861e801b0eac08f40058e5613da001c67105b9000600d800100be018c2a18048800300041f48cf100a611040e98001000a01346e3842b00a60fa467884411ac6150c273816b02be36d40018d7f04b2044a002c00107d233c4029844103a60354303800107d233c402984410dda1be437d86f30b8e1934373921b0a8605ac002906f05da3d8c35b801d0925001602980d5000a4e447b140058a76019400083e919e211042a1816b0286171c2158607001a045c07480350caa197437c86fb0c9a45642a980170b2243bc16690b7054a0a2c117810b078200146f940d580020fa467880530882074c00680012436150c796815f1af6365c27390e10562393c2808e4480a700041f485c70c9a172437380d50922045c02985630aba1384153933f22b203dc83782251a122b2a07bc5c70b9233cc07b860b19d5014e06a934d0efe17242e380d509224d549a6800107d217ec08b865d0df23d8c8ac855307e60dcc029877d0b5103560268dc7093a0142026c00107d203546784049838610a402680490b8e172446b88f511ca23a4305817089271bec1828d6b14a20cd652a8a4f0366298a153c493000101ee03d8a54844b171c2e682a7066a089224ec5b91c99124e27084e71aed124667c8adc891f06242ee90da8817326c0f3423f80f2102c11f442980c601843b44421a46a08ba14cc00f05310f963658f96830f12448b44093812615440c343639dce18447df40cb80ea01dc1b140458a76002a002c2ef21ea1fb43e88045007e00141f284291d250326217842d084101c606580c900e23e92245c0650a75089e2bd9101044d11d62e9817b005911c638e92dd0e8111a6391846888df1a5c15f40d984be0362236c6bf020111a638f8c4e800f409c003901488cb3ffc80a82b91db1080e8eb80590405118e98d85d30702103485240cb82aa032a214d2b11d7d109602c90e521f50cae195924c883717dc783831f1e2d001e76c8f51000e3ffa0fec1fd04050cae195940e875f0ebc546440397822ecc0d98bb887f32c4c65f43e5808a00fc7694043808600fc76143c3a6e22bd20adc15b255d0ef65fa8a8d03662f92150c52d05410ed61fc9196875f30a42ab8c6487431c24150439b82fe539a077c60f01dd0dd61819082826f0eac87e8137079e0bd483491b686cf0bec5ca434d869a46ba1a8c27304ea2d9a1a0c6d51a310cfe234836686671c0c39e41eb8d0e183ca4a85ed04520ff40f543178e3a5242188c16f014b029409281de85d7209ca314069860e01a2077ca45104e0dd2025c8270d61004e00980ef076a2e7c994804b06d10ba60bf931b08e10b861d591f285a3183c05842c98d620b842529506858f1a6c39b429f875e53fa14dc3ab170d0a26144882c85331bc4957428f8e32076a103c2850626081a13fcee5206640847ad9005000f0334003419383263ef212bc1a11ed9016e2d5805a8217095c085427780ea01b425f41cd839a3eea0e2c5c104ee4d22079c1c51f7501fe7bf90251d163cbc821903701e6499403f42558cea0e82123ceef032a3dfa10dc97d1ef5064e0c982178c623cca106c6530cb61b3a0d0c1a11e79064e0c98f5a839b487c7bc41c59ef2065477141c18c363a5a005c00b0dce19348378f630016197c32e864d0caa0a7c2e585cd22b211a42d4800107d21b9c326906f0bf61e020bec27b1c19055e17d82d082973b947ad81991f79052618882ec828f1c1430a86892a2a3304454834d10b24b4c1ec412f85e202f2005c00b00a1045638783090f15021e2948ac28017021c005877f0a2611ac2b68115025e126462d855d20fa2b2a097cab51562206c55d410f821e2ada065c14b0195049e12c87a2822b15b4297810f8a5a2aaa080c0e908c5032e0ab8f388193054c0a38f4c814f05247f385332031027611e82470b7616dc75b82b91f2102663669338810f002c7b1405ba04a16e47ce403b952629941c48a3280572a3c57b8027871a28ba00bc127215d002e00587630435002e013818103061d7c10d801700160f14994836b005a506c2d4802b02fa506c3aa93c50cfe2d84236865b177d00ae3af818103060f14994802d283604048628513262a)))) (q (q (q (ReplayFast.packedGroup 6 0x544120877d29861bc407d801d076652dc2d1877d0c4e32dc00b815100962f6c6288d0f06820a3200ec5a30efa32dc1d994b70096005c0a894c30de203ec120809b196e14ea00bc01d006a0e7c00b40358efa012c0778a8f009600d405d83b30efa2bd4a5b8cb7016202e45e18cd717fe0d4c1c5845a81771df457b40b98efa012c57a852d016202e41d9877d009600d4a6186ef01de20342af8ee918060e2c21e40b9909a0e8453040b18efa012c53c4017803a00d41d9877d0096530c37894b7196e03ec12080170172026e1a583b3296e1df43138af5196e026c5e18cd719aa08b4305900681370ecca5b877d15ea14b42349003045a2bb200ec0350766168c3be804b15ea530c37894b7196e03bc04d801d048202e400b80b1151a319c6138bb7045a14b4053900a81632bd405d8b7d071a02c205dc0bb17222f0c66b838d240d02ee57a852d207602ec1c68b9c8177400c81d822d071a2d9a00bc4410596005c17640b98efa2bd407783f8803b00d41d986a70b461df40258af529861c6ca5b8cb701de11e40c88753070e040405c8bdb190227c46288cdb1a1e2e8c13a845b081e08b40de869306ae0d5440783110be2007417185ef0fca1e8c74385e5058502e60b98a2f01631c0c24e8897211e114423440a78b16159c636409b806a1df402580ef08d228bc5308a8f09122bda01ac3b30d4e168c3be804b15ea530c37886e3296e32dc07787530dae02ec04d83d3079e0f5c17a888729fe076c147932f02de01d41768bf9217a49fc9f883f9006a09bc5cc803b14f21694547409b81761b5c57a8545298e01cc3a290ad051e0f440808a2f158214b4053404b8766530c37185a3296e1a9c65b877d01de06443a980b1056a1b5c05d80b903d6012c0a8810b0a8a5484a63853100e608dc12f90ad107e0a3c1e892d10202050c0a28e8301363b7a085c5a3076632dca5b80bb29861c6c37883d3079e0f5c17a94ff03b60a3c997816f00ea0bb45fc90bd27e209bc0858a63026e0ef20a8c0bb2292541c20b83d700ea0a3a025c5a30efa32dc1d986a7296e530c37180b10dae02ec0f580b90e36054468989790b461df465b83b3296e530c37186d7017607ac38d84a50d0e12cc5fc83fd192207ec1a0804b0bd905463a78151039d07ae332878312f212cc5fc8c91264905460f5886110ea02ec0a8946304de47720e7c1cf189907ee33d932482a31714343860f03d6217c430886910ea111c0fd40b981621b5c2d183b329861c6ca5b80ef151a1a1c05c8b85190619ac30781eb10c221d4164946281730ecca5b8a8d0b46530c38d80b9026f19a434387030c1e07ac430886310ea224496240b98766530c377815081630ecca6186ef296e03bc05c866b026e0b940588a8d06660bac64181518abe3ba463740b1826e02e42d183b329861b8ca5b8cb702a202c466e833f187502c6172838d016233640de8c3882a302e409b82e5196e14ec2d183b329861b8ca5b877d02a20d341c680b105a206f48b58cec85a3168c65b83b3296e530c3718a7b01630e34172868d0cd61c0c16880b1093a181c30a889f112e216484786b5081e1294621927f0e850d3657d8a7d067f04dc1d994b70b46077c0e7c1b319790546172828b0ace157c0a8904b204214b41eb90a71a2608b42734151989a314c296860f204a0dd482f413781de4ae42018bde817302e423440fb873e48cc8ff91af06be41aa05cc3b3298652dc09b80b90696313205cca7b196e0ecc35394c30dde1a3429d85a30de2183c1a58b7f187625fc29680fb1122218c1a694952916073c11483fd02a202e41a4844f067e13a461f40fb90f61c245f3839f01f50d36307886310b2522c35883fd094a1d0a07dc52d01f61b441a68c4686971bbc2af8ee914e10cce614855f1dd2309209bc3b329861c6ca5b80ef026e0d2c546860f148a218c44883af0cd20ccc2db84ba86970d2c09b44e98ace412a1a5c5a30766077ca5b84aa814b0c2c13a87890ffa0b0c052834a86230c2c13a885f10ca41dc3c487fd21e20b0c188834a83bf0c2c13a868d25f2183c522822d02de4ad443281250f122ca40ef44e79f1a40142d99002826f32dc29d85a3076652dc0778aef14622a4457d822d04ce298c1cf8241200a16ac80140ef82c6139c02880ef0abe2b42077c16309ce13a498686f10772014492694b7026e27fc2af8a2914e203bc56644e980a21df40b18c74810f47f404344e78efa2bdc1dc930d0de24934a5b813713fe29f45788afb01de28ca23fc58d0d2a02b423f40c588f2031444a41a1815a1a6491081a10585138618587290ed5136635c8fb8886b10d45c740f78712286c50280f708d106567cb8ec7032a3dca26ac77f0b090896112850b24190b16162875c898b164c29d415582aa18fa0e2c2a90e4a19440e244bd820606bc90141e9839628d20ebc1d703d112ee346860f009629121b7c6a32256068c894836e844b08948c442eb85d6291223fc47f101213e225cc3ad22d507462bc838b03a2011c44b88a520d912d638e9261095b4a1c87b44ab95de29dc0d98ab288e711cc55a446988d22922108c30f04211276338875c89270a4c563872115f912461c68a4a8077050c01d448d81aa4764089444da30a11d20e1c67703850dde1bb844d00590846108831c88f74cbc17644758e46184a239c1b314f1) (ReplayFast.packedGroup 6 0x922078c3c9265102ce337870a80f70ae4078807a8057104401580b281eb03c419a8a5100f701ec0358a6481e301446048a65029e03d45338051057a41cc52b857114c614b440d8a5d0cf21c4c289839714a2028407a8a6700a215c4a8a88a7109a20e4296881b14ba1c7452a810f0a7e017444d825901e10af60288a6300f6299452982b90efe03d453382331152216453083711616297215cc0f509de299a07aca550ef603d2148c55f00a1053e3bf8a6081e303c420f4009829e0a440044037952a29fc01b8af28567401481082b91dc90aae26983e682171bf4085429d86b60fa214cd22d095d0a5e38288a281ef108c07b428f8dee0a62146c59f08c508761ca832a816b02d410e4289853a040213eca69149e0e2c53e4251897a0942135d1f92116406c01a425186fe0c5490141a588361482091c5550f2a42fa082c139027e13440828122833b05ac2a040fb84d603ea083c6191e01015e02b81070336067472e821b1d41041e0a5821b1d0d015e7de8f3d1cc6069410d8eb2808301b42464031862a08da002c4830256162420080048013010412883230062041c02b87ad0012127a08fc177023d006e8a2801a84f315fc2a642558b3e4b32058c0b11dd616ec75b40af87ba118412a406b841601ac556805104f209f42b6856b0cce1a240578615103622a442c85b70d6109f61cb806b0a262ac2035c0510aba01aa13cc77f156a01443bf849884df07840944137813e04da087c4e30e821c2452a408780a2021c08741d98e22298a0d5c4a50aca017a0a3c1ab1561042e8a284d308a6042c0a3411ba0ae2b42088c103005900ae208802a81ef10b4218905480b7016c0ec408f875248a417880670436071202dc26f1436283c0478a070aea09e4234805b1402285c38e80f713fa046c0888a0482370e2414440f7874609bc50d8a0f011e281c50b82331152216496b877f0e2628541b88a10811f09e42348a0f00b628041378a1b011e0444502830901ee27f41d18a170e3a1dac0b78a090aba1d8c50640f780b628040888a05061209bc13c808f01ed04461378a1b00b628045858a171422280c088811a811f283c1378a1b011e15c48398a0a84f309e4137834284f309e44fe839d05020ea417890890bf2019a13cc05b14022c2c50b8a1114064b1c08dc77f1429016e02d89fd074a1a041378a1b0efe285450b8343161609ec92c8a1080b7003c1378a1b141e1dfc50a8a170d1219ac38e8a03068648a4234913505ca09c445492c102361f843f288591422181c15f805b0cf21784283829684df1dec0ecc1d91431012e29d8268803300640254035803200d208fc019023d052600c8148808b0064022423f803208fa130c0190ebd002e00c800a84bf00643c8424f803250e211bc0190769087600c837280a70064029401b8032006a0fdc01908bd07ae00c849683bb006421341cf80320b720dec01904f9061600c843e82ff006416b417980320af20b9c0190811054600c8406828f00641fd414380320fc209bc01907dd042e00c83ec81f7006465840ef80320faa076c01907bd037600c83da817700641e540b980320efa05bc01906d502d600c8368805b00640164079803201e2058c5b90b6e3ad2053c0ed01b9026e04d904b0b7a412204dc5b30981018e20c834880c31cdc124405f8d121e3202ed5150e3a12b200cc05d055623e447a877b11fa01841cb877f0032144c47684a5256e239202ec2ab11f21dec02e83ab09d9017615588f900ba017a030c2ab11f2017e3bd84ec80bb026c457805d02fe236c471855d11a9017615588f911ea082c02f805d00c2018c14d877f11722c2c47688c50222239204dc09b11da0aac3bf88f88137064402f805d03ea0aac47c809b116619ac10588f5072e238c2bc81470a26239204dc27b16c1024633882df08d1016e3458378809741ec0c1818108b216443aa869d0ce6068c1a38091050a10341bb868f08f900d60848657030900ae92b84452256098439a86a3293600ac0bc815f00f200d424d80b5016e0aca01ac02b02f2057c92b87350d46526c222912b04c212dc03c402ba4ae4f8c91d92570d8e1bd4374925722561a8ca3e844f0cf6128c0d182cf06dd009e02d90250b5e3e6a00bc77b002d007634182790345005e02885a3076652dc65b877d01de012c00b8151003a02c45478af5043a2984234835308b62bb200ec0170efa012c077801d070e0f441cf802b14f20ecc2d1877d15ea1c0c3a48cb7296e0544a61871b004e2a345c18bb70b8a1a4c3388271093a08b444f886310ce17c422383fd1f4d009e1a881b308d2009c65d402b8b460ecc1e88387196e52dc00b81510096530c38d877d01de2f6c6408c511a1e09d4013c693045a103c31b880f024a1f9459481dc803b168c1d98cb7296e005c0a8804b0efa03bc120801d004e2f6c6288d0f045a00ac7ff4027803a0ecca5b85a3196e005c0a882410efa012ca6186ef0dc603bc01a8027151a319c5db822d014e00ac80040278172009c04d8bc281732e741c690390b5a40f204dc30b06a22bd43818749004e2d9c2488671093a1e2c44e816f245e452c2658bc8804f08b40138ffe806b2bd43818749184e2ec461b8c4b16fa0d4434985c50ce20e3424e889f113a219c426844710f63e9c303824f19224f4c622401d876652dc2d18cb7002e)) (q (ReplayFast.packedGroup 6 0x19e131846680bf15dc045404baa06012a02ec59b0261013e9f7907910a1009e0138fa2809b0f5c05d4037861600da01fc0470fee11d201bc4cb0c8609e4265884680671aa487d402ba38a0c3421040279da206647a540138f020046008867f00264fa403d40138efe004c01984690d2e004438e8027072e01ac58594990aca1d9c453884d00560d4c5368a79063629d2015c71d09c6051a013c02700220144015855d20ad009e3bf803308d20044009871d00a200dc0278a8f25ae0e8c1e883cf14420b94335848b047a06ac013403780261a5c008871d04ea0ab48818387114a1d8c83b816f231900ce2918013022e004c3b2877f0b0a00cc1d181cb070e19fc008952900f601448fe803720ae114c01f85650ae230cc113403faa2a017445388a50c1e213483b83a114d229dc18482730d4a0db40b7817e8067004c3b284d50026045c008952900f600dc82b949925ae144c2b2804f1f6a00ca01bc55d00a100ce0508a748057045c009c77b041612c2008c77b15fa004c3a5877f15ea2b743bd8a3107462adc00884931586370c26188a72a52298c2898a7b060e083c5734011801a004c5188ab7074623cc477874b0efe2bd456e952927c230cc04692d714c641cc2898a7b02fa016c2b2816f0e020c1c5528ae727ea12a42e18667115222940ba805f10fe202442c81450c2e13242638bcb08d20b9c15b812919ca11fc0f1822b0d92112c0084013801a1dfc57a8add051629ec009802b00b64fd445488a50fca41dca94867f09ca41cc1cb8aa520de238437588528057004c9f0800c802705f453d828b0e961dfc57a8add1586370c45388a520ee54a45318ab7098608d45738b0b09c900365688add0aba2ada003c0130b2a01f402883c9000e0294039400780fa004c0df81b50b3e165402680f507aa0f241e8803303e206440038757023e49dc006837f099e1bac3788b9b04020692003c05107ae094c2aa870f005611a401b800704fa059c39d403780b24dcc0d2402b8aaa019c0f4803b0ce202bc304401380fa013402880f507920f4401983d703e207cc01b802b00f21e04009867504a61554387803f03d200ec33880af096100fe9f682f30c7a084c01f407987a20f2403e8051014a1454039c4b1022e157408d402b80a200ac87e80730a8a1b5ca63825b049a07a403c8538806f0f5c01983d10792013403e805108d2033401593e1006e1dfc05281010962157408b403788d203d43c08219068a0cc41fe8607023e155401b817d0d2e440c88a88a5008e2a3201bcbbb006d03360f981f107ae00cc1e883c907aa013403e80cd27c2193a066c0f503220334802903d20663d6c13f902104da03049b28f2a819b016481e9033063e3fba057c17d046102960c2806a80fb1dec0d8404daa5206c201fc25b047d00ce1e881b9036e06bc0dd83d707aa0134019803f265e052403e403fa222133403e86610cb207ec16d805925a100ce019803e80fb03d484c813d034a019c02c403f87a206e40f880eb07aa0f440dc81bb03e200fc819903d00fa03d4147847a80fb0c6419090991e5500fe028846b002e02ba019c04d07aa0f440dc81b7035e06ec1eb81f103e602947729021206640f401f80cd0232019c02c8fef0552413c019831f03fa080c07a8243209a4b4403e93270a12412a08cc1f303e20f5c0dd81af036e06e41e8804d023240f41ea813d27160cb417683370de2033c02c9201024504f607a9099265a069208cc29b2136003421286ab09e1029602881190c9e0a3405241198776046423440a580a201e60ad84b0809b0f5402883d1037206dc0d781bb024a0f5c0f882d508d20acc09e80790c9e11ac895828d02b62a5456a8afd15e629fc3a7804d0b8a1a4c116830b1ee23fec05292b50a961ce4370415b8ad6160a03cc1f1037606bc0dc83d100a206dc1eb82d508d20acc09e875505d24f8411385710ade2aa494f86e900f104f68af81198efa005c0578bc701d6063432d8381020215a45358aa315422a040ef8aa482032a1c5688a71159e077c56640eb827a05dc11340af8ade159c54d40798dde056a039c1dd0a6210aa024c6bb0d86068a014c02907920f549168519065100a63be802902d6002a014c77d061a00a41c190db009205ac3ab9229075644fc35f86c70d8a0f14214831d00b23d541f1851d090e06f498940298d9a09ec18680490ca60a14039807904be01bc014407980ee110c21d82d30a1d00a632d875704f60404330804900f20d7c19486c700524e82039c04904be01cc024806f03ea1882039c65b0eae09ec1d58101050e0a140778661023e1e7c916816b00e612f40da80eb0a3a10341f093a280e70eac143828501de198408f879f009202e4310825e80930d84039830d06520c7408c86c50d7e1d5c14486c70d9a01240ea822105a605cc14380ae83ab07fc153843282d70c340ea82ed02d60c14132825e849f05940054147828e2ad20ecc2ed0652147c084867305390396a579405049d02ee13d81d9033609ec05d807306ba0eac5b080a88177066c072827b277e02141e4932923e647e423386eb0dfa0c5405d90f9005a0fdc1a493330be61aec28b41d987920e020cdc27b055d05160a28ae515e9053e0ec83c2823b3c0c30d8e8d03360472011d3290045026e04d8fbb0b623ef20a1ce571cba0664731410f8286) (ReplayFast.packedGroup 6 0x1ac55a408b801e001c2ca8755053e077419d830f045d020e1ca808e80d70a0c06640638b420092025ccc92276498a012c06300d6021439993c901061de435486590cb62f1c3a980b90116486c012932921b60df49e886eb07b203fc07c809521a222840af80c700b5009605c8b49279231cc028804b00c601ac399809f010a2f1c077818f004a040c21b40ef81722d249e48c730e6613fa063c61d01d2053a05cc063279201ac028809f296610d4134409f8dfa134426691f9290501ae39993c900d61de204ac0ef05f20bec06e84a123520444292406b82ae1c92031c06b00c6063432c864b0efa005c0ed83bb26ee07e2031c005008b056c8dd402f8dfa47cc0cd83d9013e032c10e80630069008e0b18b648027004c00282610261004e9f0813080070f1c3be83cf00260bdc23482fd004600bc09a80b9065e047c0518003096100be009802307ae0f1c17b830105fa09545a985950261008e1e7877d07ae0112009c6cd002601441e383d70351004e1e7853b005e04c42818505078e016c17b82fd05fe1d542c880c700260f4c01186c103b24f6404a402f878e01441e7805b05fa0bfc1eb802f27e6008c1e986c103b203d49ec931f03ee16ec36940e9883a3a74190811c81830594250401186ca004205ec30d063902560d2833701e901ee3cf933880d700bc02d4021804202f2027c0e10181011e8288a7a80071a5c0e58003027900fe12482c705490016002822680270f5c2054005800a00fa006c68323de04dc0164005801a1c9c051801308d21a5c88188a5000a13ac09e804701ea0e7c03580448027001409e800d01460144002855f00260b340c9403f800a12c201bc7030e1a2ada00fc051003b025408b400d801a28c400280a30022028c0068051000a2bf42b8804f14f500360288005014604f40f480110e06127444b813320ce15c4930400580a2001408985d1000b13ac0c5853b021a016c051830b02560014334800d08d2099c07a801d0e060b141c3819d00a2021c0cc8f58803b00140b58050801b0014086805b02561cbc05184eb0a761d3c1d88051003a0034381803f0a5a00dc43c80f51eb228a41cf80e8803b043402d83b100a215cc09584eb003a165c59b8166803b00140288563156e062c086805b000a0ec402885630256028c275853b0e0600fc296801d10f203d481d839f14490016086805b0256028c275853b000a0ec408d80510ae614b47ac904b028244ec938813f00423de4079806d00ba04ba002c10d00b604ac05184eb031614ec234817f00a215cc002859700f614b408d40058ae61a3413a872f0616034425480ad000a101406b82290d421cc430283fd01c6120400f909482ff09d41858119025e21dc0bf8050833b0e1c1c580e901e9062e051877d034d04363be8051021a005c0ce8aa3076619a455287030e4214b400e875d113a213439e860f15422a5c350818a833b028c0ce81a788e62bd20cec10d033a069c028856327b62ada0d3c0510ac62aca0cec3b3178e166c028810d0ac62ab4028855f021b0ecc00b80d10efa043406b8bc70b3604c2086c0cd08021a44028856f023614b428d40958ac6289200ec051012a0e340d38291033a114c24a8051052211b40ce82c108a61d4c38180eb01ea089c0438563021a21f455884ab23fe1a8439891db003a4c9a0d3ca1f036628920ced05715590666275812b0a5a15cc29d80e90bbd03ae075838b012a0142075c0eb022606cc07141978aba038a0c4ca29022e1584512417f90221f044068839067a16e40958573034d05de36d8afc82eb3e1c7a181991d7905ce56e811b02d7158c55b41678b2e18348b7416182b6430207bc15b248d03268e28c1b238500ee064803b01ee41720adc6ef0ee247b4098414da35206720a4c3ad2499051e0a391b3070901be03782f52925001611686930009051e14091f480bf017c02841238312123c07e817080370c3400d40118022048a09ec0110aa9028e00880a282670044863413180223d8a097c01128dd046e0088afa823300445694117802228ca089c01114f904060088ac481d7004454940e380222ae206bc01115e103460088aa6819b004457b40bf80222bfa057c011074d02a60088ae8814b3e247f985bd1fe9010618a802c807710bc2188132805f035c08981910436010474380a50076003c18c80d5246a3ef47bd8f2b01a20ffc0a687a90f8e07bc112802e8083029401d819101aa010405480e920f60722052d03d1f56065c7bb40418226064406a80410702518490e93c923e901060898191015e02943548041018502963bc8733014902be9e480a5844e15cc028403b8022035c08981910436035405f80af01c229cc06180a5007502be06b81130322086c05780bf8022453401d82f1038902be089819101aa0494008846901ea03845398bbb04fa1cec23a9187062d017e0c8805e8153044c0c880d50152456c0108139231201d40288099013502a6089819101aa035c1ec91c3004202fc07080e3001e089404d8050814b4f24074814126020d9c010812f07b1022e31c864907b1022602d808903320784028802f035216e48bb8ee2811301442dc8f5880ff0584127407d80222ff203dcf6720960f24a11913b01124c041e383c10ee63f24123914b010601fa03cc8a703321132039c0110bb22af2035c0110151))) (q (q (ReplayFast.packedGroup 6 0x11201ac72303ca11dc39f860702aa01b4473402991962aa487a853508ed00560568a6b15522a941a991e500f2005200dc013078a01a413d807b00060094845924d265208740428315006a0fdc03b8236802701a4009400da8ce00340c0801b0dde060c170805b04f60e6486d83c7002e48a4186800f0eae0a2c01c83c9065200f41088179246a01640168097004a00fc014807b00aa012410d824b08ae036c3ad821703a611a4028803b00e202c411e90f5015a232a04bc01700f90036170827b0732436c1e3830d28ce446c01c832901fa0032034c39f072a018a02bc09700ad018e034802100d203d4031805b0146023402881d109610236010813c80d3001409884cd01ea028c053808d017e164c3999201023611a438480eb0d1a20b4407880d10c6213426b80d700d2044a046c0f500c6016c05180510a56229483b8005011a05bc05291b4814f001409884cd014603d4184870f0716421433480a302de20f2031c005002603d41c380af0146018c03e80a708d204f438780a30522012c538916315a9029e05182b5105a43cc4568177293e12c2031c5a107660084031864504ce046c08981df01ad0296075811a80bb00a4001922900ba0184120810b042a081a035c35309c5001e3568006807f00fc035409f817201aa014c02900d50126024806a813b070c0354019803201aa001c00300d5026e22a806a81330834035408787e601aa03dce0d00d501de26f806a80a7014c035407585b201aa037c33900d501b6055806a80cf188c035405d96de01aa02ac1cf00d5013e11c806a80970b340354045854e01aa020c15100d500ce12b806a80631afc035402f8d3e01aa013c69b00d5009633b806a804719d403540218efa01aa00bc77d000f005c0038468802f0eb40109461245203dc5b28183004605a400b402381c2017200bd229075a0084994802301060a04354946102b62d94a6e806f043e52fc0c1801729be332407b84c5062a024c02d80510dfa00cc995807b003e029c3a684d9052a16dc7f6402181ee0eb403583cf07a2122c0288033004245dc0d440218046016c035848b07a20eb45b281ed0096021c0e6401786260102003c007056a056c1e783ad07ae0f4c99480130042009400b9143005e12e40c18181016e00b4269807b00621de45e3865b06fa019c31380f500a2009c0a29235231201540524031875a001c1e79329002e00bc05b8181030600b426984b900f60f5c26281a900a1005e00383cf00260f5c1d682b521160dfc1c08413062a196c09c801700b500be0128007079e0f4c0098021075a4ca488d802f04f6052401a8085253900be00383cf00260ad48a18025075a4ca41eb841306064c44017825d02722124013402f800e0f3c00982b5228600941d6932907ae056c18a810306fa196c12e85ff004f016c0a28362804b001c1e783ad004a0dec0984025800e0f3c1e9801300420f5c1d682b502b600c4181814921161bac0228027275e009426d853b005d01160a486eb0cfa0eb4845827b00ee01d499487570972060c05b826b038201b41fa86a1266610e404f4031800e0f3c1d683d3002600840229329006212e40c180b7013200b402790f90eea1d6a027c3ad000e0f3c9948183005a0f4c009802101ce013c1be86eb173501b60d185e70bc21a8409d80fa809f194ca574045a652422c1bf838105324f64375865321061782018c3ad000e0f3c99483d3002600841eb815b223617741be86eb004e4ebc3bc8bc7082a192c841834f0bc214ec90e93d901ba545c0b640278bba0df437593290eea02d2010c3ad02b605845c3810f0245005e3ab838103ce194c158400780d6001c010801705ca007a010c3d10175001e1d6806b02b6008401393af0ef2196c003803106fa0e1424581030272014413b809a8063056c9d787570dd608940828277005f09a40284027804601ac00b802105ca1d5c01383d9040a1bac0ae4027872a007a003c06b002e05841728007003d0086079806b002e05cc01081e703220b940ad8031275e05840178045079a009c50f835302962dd42bb8b6c808b056c0b08bc7275e01ac1ec80cb054646f425f8114805f056c3bc864b178e4ebc0a48395004a00ba018c775003e0524189803080430644035801705ca0ad40ad8021008a422c00f4045a366165c5a8810902920622010c19101aa4ebc8d94017856a03cc0c8801700421ddc02294d907ca46cc2ce853b009d01163bb8191056a0f441ea804501be29ca022c19124160ad4994823b033e119480780450a320ca407a404586320c8464980c4804303cc0c8802107a2482c1d683d502c24ca405d8045043e324c19280f48043005c0798191056a056c33680d3226e46ca00bc0f303220ad4010806d075a064400b815880db1ddc079819100420ad41118017032a44ec89f93c900a209dc11e404f80a2061c11e402187a20eb41284017802e4f240a380c30dd601b40824017827e05040368020800f01441dc8017056a05241ca909b009a0c4c003817b07b20d9c29d804f01b2032c25f809c81e7008c02d40ef832e0462066c5810891031e2c68484818b13f478a409183220242041c7570105006e1cc801a809b0e540264033876e00ca05cc3930051027e22e82aa812b054c4144091856a0312047c38d0121018e1dd8468800f0ecc003806280d7) (ReplayFast.packedGroup 5 0x52008c00f0036004402882930ce2009401b801b003e016c2bc82310fce29aa012c00f003600440288293003e016c2bc8671000a1d94003802501ea48a41c9846900ba1a5ca7c80b315cd009622c800f0036007c02d80510af200440028007281201bc234401f801e00140068051003e289c012838f01ea29040394025801e0014006801f144e19c45618703000e000c00d829300a21d941188a99073643f423594f908d1007e0078005000e000c006801b00a2007c122910f0d2e11a491490fd01ea04b45528a2320ea2274535884d0541007e4528785001e0014008907501ea29040984011801e0014006801e801f0a440078011075606140984011801e006c3b280630146064c012801103d2014404786710116094c34a85750b1e011a012c59500c6001c001802500d247bc0f5400f80a2003c2e84023805e0a04022400f8036016c2bc8851114a41dc01480a3001a00cc07a80cf01ea48a42348007013e0e4c007805b0af2000c0118035065200e41c180fd27ee180c0724039800e03b404c87350c0e15f457784b5156500d604f800307aa0f141b091e901324f8c0d440338036016c2bc8851114a1e14453884d0e5241d4512806b146100a600d80a1244a28c456884cd000e006c02584691486138200dc007004204ca003c07d000e001400d859316c9006e03e8b6500fa001c6198004802f03d41c7801e802b00340024013a63204c2004c143020e00240ba400d84f61d5c00680150aca01a4026801307560f1c02d819b04360f1400d8121002e020401440178026005400b83ab04f601f402d808700bd00a607480f48037005c03e8069002a1594a2f827b0706004c1d5801700a6075a009c04d0026005c03483d900fa000a009c01300b601a400a856504f61d5c1e980c907aa015c0cd4015802e005413d875700fa00ca00ac01700fa01a400180bb04f6003407a80170026020c234807500b21d5c034807b0436006c001805b00a2005401480351d620c840908e8e806b11a400680f50516078c01a835311de05dc57e88f3154a22a40be87e5007233940d0822d094e2bbc0638027088e027201ac1e303ca044c53588c3117e29ec53f812d0d3205f48f288a9114e1f94404884d006a11bc01cc6470b7611fa01acd0d012a1fb429a84a70e7a049c2404029801a03d402880170026016c034827b010611a4001807500b21d5c03d821b003600541b2828b00863b147578ed71d863b3c1ac81e503c6169c2d482bb05de1fac40a8391025a00a445f8a7b14fe43d429a84708053003409682bb01ea09ec145822d00522bbc01382a48053079417787ed03c600a401a8af3004e)) (q (ReplayFast.packedGroup 4 0x5bc0078005017e046c38e800300b60044068858d0d2a1d9c45587c1114e213445487e50eae003408b800708d246cc13880ad244202441718129035a024c092808901c6486c39693f309c6027c04d80310002002200ac005001e02fc001805b00220344098800b001a045c00383a908d2044c93d80d7004e0102008c005023604c4005800300b6003c05f800d022e001c028857924c222a4453885b10c621340088101003216440e3907b0152035c337870509ba182c14b8bd707fa175429380f50a3a08240154011800a003c05f800300b601442bc811b24c2229c41c80e300ca044a001c00f000a04f4002811b000a01441d58003020206140774003800a003c05f81130e52014400680070a5a000c4538839109a0e8407a8a41053604640b784cb253203341fe804f01a1000e0038003000a003c05f8233048a034434b90fd08d1003e0038020801b001c0108005001a04f2005c007011a0016098805100220e1c0078005000e000c00580bb003e002c905800f000e00441c3800500361d941ea801700ba02f407882208017001c008801500360e1c00780050eca009400e838f01ea01740b880bd21b2002c03f8635212e1d1419380c100ce0182012c011070e003c00283c52652406c1bd802d08ba134c00d800f0eca05340054015801e) (ReplayFast.packedGroup 2 0x50022000c00785a90002004a002c003000e003c0288005017e046c38e805b002203442c6800d022e002423480e3096a181c03680d724f6044a000c0050022034400780bf02361c74001805b02de0024234826f00010026098800b000e008a000c051002a002c09881810306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28570 : (runProg 6 (evenMask 217) (s28570,get4 s28570 0) p28570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 43] [48] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h31 h46 h64 h78 h91 h96 h102 h106 h112 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s28570 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3582,Z7594,(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R (R Z4735 u14 14) u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,Z5388,Z1782,Z1782⟩,⟨Z2662,Z6494,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z186 1),Z3837,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1064 117),(R (R Z4815 u14 14) u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2002,Z5582,Z2002,Z2002⟩,⟨(R u117 Z2788 117),Z6845,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4080,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1228 96),Z4905,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2220,(R Z5854 u124 124),Z2220,Z2220⟩,⟨Z2946,(R Z7073 u31 31),Z2946,Z2946⟩⟩,⟨⟨Z644,(R Z4366 u91 91),Z644,Z644⟩,⟨Z1497,Z5109,Z1497,Z1497⟩,⟨Z2415,Z6178,Z2415,Z2415⟩,⟨(R u128 (R (R Z3311 u112 112) u124 124) 128),Z7395,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7657 u31 31),(R u65 Z28 65)⟩,⟨Z913,(R (R Z4754 u14 14) u78 78),Z913,Z913⟩,⟨(R u4 Z1825 4),(R Z5416 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2696,(R Z6570 u31 31),Z2696,Z2696⟩⟩,⟨⟨(R u102 Z270 102),Z3880,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1114,(R (R Z4854 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2028,Z5748,Z2028,Z2028⟩,⟨(R u117 Z2843 117),(R Z6908 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4174,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1300,Z4975,Z1300,Z1300⟩,⟨Z2239,Z5962,Z2239,Z2239⟩,⟨(R u57 Z3002 57),Z7129,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z718,Z4538,Z718,Z718⟩,⟨(R u96 Z1539 96),Z5186,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2446,Z6250,Z2446,Z2446⟩,⟨Z3382,Z7434,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3726,Z7754,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z968 u91 91),(R (R Z4776 u14 14) u78 78),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2729 53),Z6634,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z330,(R (R (R Z3990 u14 14) u78 78) u91 91),Z330,Z330⟩,⟨(R Z1154 u31 31),(R (R Z4872 u14 14) u78 78),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2083,(R (R Z5786 u106 106) u124 124),Z2083,Z2083⟩,⟨(R u128 Z2894 128),Z6954,(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R Z545 u91 91),Z4270,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1340,Z5025,Z1340,Z1340⟩,⟨(R (R Z2293 u112 112) u124 124),Z6034,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R Z3075 u64 64),Z7200,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z741,(R Z4584 u106 106),Z741,Z741⟩,⟨(R u128 (R u96 Z1636 96) 128),(R Z5275 u106 106),(R u128 (R u96 Z1636 96) 128),(R u128 (R u96 Z1636 96) 128)⟩,⟨Z2507,Z6326,Z2507,Z2507⟩,⟨Z3465,Z7471,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3787,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R (R Z4795 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 Z1951 102),(R (R Z5544 u106 106) u112 112),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2751 117),Z6781,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4023 u14 14) u78 78) u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1182,(R (R (R Z4888 u14 14) u78 78) u112 112),Z1182,Z1182⟩,⟨(R u46 Z2147 46),(R Z5817 u112 112),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2929 57),(R Z7003 u31 31),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4311,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1432 96),Z5052,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u46 Z2354 46),Z6106,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u128 Z3199 128),Z7275,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z758,Z4676,Z758,Z758⟩,⟨(R u65 Z1689 65),(R Z5311 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2608,Z6410,Z2608,Z2608⟩,⟨Z3531,Z7517,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3589,Z7618,(R u1 Z13 1)⟩,⟨Z864,(R (R (R Z4741 u14 14) u78 78) u106 106),Z864,Z864⟩,⟨Z1791,(R Z5397 u112 112),Z1791,Z1791⟩,⟨Z2667,Z6506,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1070,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1070,Z1070⟩,⟨Z2007,(R Z5718 u112 112),Z2007,Z2007⟩,⟨(R u53 Z2808 53),Z6869,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4114,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),(R Z4937 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5859,Z2224,Z2224⟩,⟨(R u57 Z2950 57),Z7089,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z648 u78 78),Z4385,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1505,(R Z5148 u106 106),Z1505,Z1505⟩,⟨Z2419,Z6194,Z2419,Z2419⟩,⟨Z3339,Z7409,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,Z7691,(R u65 Z32 65)⟩,⟨Z917,(R (R Z4760 u14 14) u78 78),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z5429 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2714 u124 124),(R Z6579 u31 31),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z290,Z3884,Z290,Z290⟩,⟨Z1123,(R (R Z4858 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2038,(R (R Z5761 u106 106) u112 112),Z2038,Z2038⟩,⟨(R u117 Z2847 117),Z6915,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z505,(R Z4194 u91 91),Z505,Z505⟩,⟨Z1311,(R Z5005 u112 112),Z1311,Z1311⟩,⟨Z2243,Z5978,Z2243,Z2243⟩,⟨(R u57 Z3012 57),(R Z7140 u31 31),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z729 u31 31),Z4548,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨(R u96 Z1581 96),Z5202,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2452 u112 112),Z6262,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3413,Z7442,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R Z7784 u31 31),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1885 53),(R Z5498 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2736 53),Z6666,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3996 u14 14) u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1160,(R (R (R Z4876 u14 14) u78 78) u112 112),Z1160,Z1160⟩,⟨(R u57 Z2093 57),(R Z5796 u112 112),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u128 Z2903 128),Z6976,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4277,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1364 u31 31),Z5034,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u46 Z2302 46),Z6050,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7235,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z745,Z4614,Z745,Z745⟩,⟨(R u128 (R u96 Z1642 96) 128),Z5288,(R u128 (R u96 Z1642 96) 128),(R u128 (R u96 Z1642 96) 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6350,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3471,Z7480,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3803,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u102 Z1963 102),Z5557,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2755 53),Z6788,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4032 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),(R (R Z4892 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2160,Z5823,Z2160,Z2160⟩,⟨(R u121 Z2933 121),Z7011,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4330 u91 91) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1470 u31 31),Z5071,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2403,Z6122,Z2403,Z2403⟩,⟨(R (R Z3233 u31 31) u64 64),Z7290,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),Z4694,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1712,Z5334,Z1712,Z1712⟩,⟨Z2613,Z6426,Z2613,Z2613⟩,⟨Z3545,Z7528,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3595,Z7635,(R u1 Z18 1)⟩,⟨Z895,(R (R Z4745 u14 14) u78 78),Z895,Z895⟩,⟨Z1808,Z5403,Z1808,Z1808⟩,⟨Z2674,Z6522,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z218 65),Z3862,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1088,(R (R (R Z4823 u14 14) u78 78) u124 124),Z1088,Z1088⟩,⟨Z2012,Z5724,Z2012,Z2012⟩,⟨(R u53 Z2818 53),(R Z6892 u31 31),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4127,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),Z4951,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2230,Z5865,Z2230,Z2230⟩,⟨(R u57 Z2955 57),Z7107,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z705,(R Z4412 u124 124),Z705,Z705⟩,⟨(R (R Z1524 u14 14) u32 32),Z5161,(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2438,Z6210,Z2438,Z2438⟩,⟨Z3353,Z7418,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3689,(R Z7700 u31 31),(R u4 (R u1 Z37 1) 4)⟩,⟨Z940,(R (R (R Z4765 u14 14) u78 78) u124 124),Z940,Z940⟩,⟨(R u4 Z1838 4),(R (R Z5468 u91 91) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2718 u124 124),(R Z6592 u31 31),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨Z303,(R (R Z3978 u14 14) u78 78),Z303,Z303⟩,⟨Z1127,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1127,Z1127⟩,⟨(R Z2056 u38 38),(R (R Z5769 u106 106) u112 112),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2880 u64 64),Z6936,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z517,Z4218,Z517,Z517⟩,⟨Z1328,(R Z5012 u106 106),Z1328,Z1328⟩,⟨Z2256,(R Z5994 u31 31),Z2256,Z2256⟩,⟨(R u121 Z3036 121),Z7176,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z733,(R (R Z4564 u106 106) u112 112),Z733,Z733⟩,⟨(R u96 Z1588 96),(R Z5218 u91 91),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2459,Z6298,Z2459,Z2459⟩,⟨Z3420,Z7448,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3762,Z7809,(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R (R Z4785 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5504 u91 91),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2740 117),Z6716,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4010 u14 14) u78 78) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1172,(R (R (R Z4880 u14 14) u78 78) u124 124),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z5801 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2914 57),(R Z6983 u31 31),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4290,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1397,(R Z5040 u112 112),Z1397,Z1397⟩,⟨Z2336,(R Z6066 u31 31),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7248 u31 31),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z749,Z4642,Z749,Z749⟩,⟨(R u128 (R u96 Z1648 96) 128),(R Z5300 u124 124),(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩,⟨Z2576,Z6370,Z2576,Z2576⟩,⟨Z3491,Z7502,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3826,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u102 Z1973 102),Z5564,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u53 Z2762 53),Z6801,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4038 u14 14) u78 78) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1210 96),(R (R Z4896 u14 14) u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2198,Z5833,Z2198,Z2198⟩,⟨(R u121 Z2938 121),Z7034,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z615,(R (R Z4342 u91 91) u112 112),Z615,Z615⟩,⟨Z1475,Z5079,Z1475,Z1475⟩,⟨Z2407,Z6138,Z2407,Z2407⟩,⟨(R u128 Z3243 128),(R Z7323 u31 31),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨(R u96 Z790 96),Z4713,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1738 u38 38),Z5369,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2639,Z6454,Z2639,Z2639⟩,⟨Z3550,Z7544,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7647,(R u65 Z24 65)⟩,⟨Z903,(R (R Z4749 u14 14) u78 78),Z903,Z903⟩,⟨Z1816,Z5408,Z1816,Z1816⟩,⟨Z2680,Z6542,Z2680,Z2680⟩⟩,⟨⟨(R Z249 u14 14),Z3874,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1103,(R (R Z4850 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2024,(R Z5734 u112 112),Z2024,Z2024⟩,⟨(R u53 Z2822 53),Z6904,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z469,Z4153,Z469,Z469⟩,⟨Z1288,(R Z4964 u91 91),Z1288,Z1288⟩,⟨Z2235,(R Z5869 u124 124),Z2235,Z2235⟩,⟨(R (R Z2998 u106 106) u124 124),Z7120,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z710,(R Z4516 u106 106),Z710,Z710⟩,⟨Z1531,Z5179,Z1531,Z1531⟩,⟨Z2442,Z6234,Z2442,Z2442⟩,⟨Z3373,Z7428,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,(R Z7735 u31 31),(R u68 (R u65 Z63 65) 68)⟩,⟨Z956,(R (R Z4770 u14 14) u78 78),Z956,Z956⟩,⟨(R u68 Z1854 68),(R (R Z5478 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6610,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z322,(R (R Z3986 u14 14) u78 78),Z322,Z322⟩,⟨Z1135,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1135,Z1135⟩,⟨Z2062,(R Z5777 u106 106),Z2062,Z2062⟩,⟨(R Z2885 u64 64),Z6943,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4246,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1336,(R Z5020 u106 106),Z1336,Z1336⟩,⟨Z2268,Z6010,Z2268,Z2268⟩,⟨Z3067,Z7191,Z3067,Z3067⟩⟩,⟨⟨Z737,(R (R Z4578 u106 106) u124 124),Z737,Z737⟩,⟨Z1595,Z5233,Z1595,Z1595⟩,⟨(R u46 Z2467 46),(R Z6314 u31 31),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3427,(R Z7455 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3778,Z7825,(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R (R Z4791 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1911 117),Z5538,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2744 117),Z6750,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4018 u14 14) u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1178,(R (R (R Z4884 u14 14) u78 78) u112 112),Z1178,Z1178⟩,⟨Z2138,(R Z5808 u124 124),Z2138,Z2138⟩,⟨(R u57 Z2921 57),(R Z6992 u31 31),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4306,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1415 u32 32),Z5045,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2346 u110 110),Z6082,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3158,(R Z7260 u31 31),Z3158,Z3158⟩⟩,⟨⟨Z754,(R Z4658 u112 112),Z754,Z754⟩,⟨(R u96 Z1653 96),Z5306,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2600,Z6390,Z2600,Z2600⟩,⟨Z3500,Z7512,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3830,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1056 117),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z5572,Z1977,Z1977⟩,⟨(R u117 Z2784 117),Z6826,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4044 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1219 96),(R (R Z4900 u14 14) u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2215,(R Z5839 u112 112),Z2215,Z2215⟩,⟨(R u121 Z2942 121),Z7050,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z638,(R Z4361 u91 91),Z638,Z638⟩,⟨Z1487,Z5083,Z1487,Z1487⟩,⟨Z2411,Z6158,Z2411,Z2411⟩,⟨Z3263,(R Z7365 u31 31),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z814 1),(R Z4726 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1750 102),(R (R Z5379 u106 106) u124 124),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2649,Z6470,Z2649,Z2649⟩,⟨Z3575,Z7576,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3583,(R Z7600 u31 31),(R u1 Z9 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z5393,Z1787,Z1787⟩,⟨Z2663,(R Z6498 u31 31),Z2663,Z2663⟩⟩,⟨⟨(R u65 Z202 65),Z3840,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1065 117),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2003,(R Z5584 u124 124),Z2003,Z2003⟩,⟨(R u117 (R u102 Z2789 102) 117),Z6846,(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4092,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1231,Z4907,Z1231,Z1231⟩,⟨Z2221,Z5855,Z2221,Z2221⟩,⟨(R u57 Z2947 57),Z7079,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z645,(R Z4368 u91 91),Z645,Z645⟩,⟨Z1498,Z5111,Z1498,Z1498⟩,⟨Z2416,Z6182,Z2416,Z2416⟩,⟨Z3319,Z7400,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,Z7673,(R u65 Z29 65)⟩,⟨Z914,(R (R Z4757 u14 14) u78 78),Z914,Z914⟩,⟨(R u4 Z1827 4),Z5417,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,(R Z6574 u31 31),Z2698,Z2698⟩⟩,⟨⟨(R Z275 u78 78),Z3881,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1115,(R (R Z4855 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2029,(R (R Z5758 u106 106) u124 124),Z2029,Z2029⟩,⟨(R u117 Z2844 117),Z6910,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4178 u124 124),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1302,(R Z4976 u124 124),Z1302,Z1302⟩,⟨Z2240,Z5966,Z2240,Z2240⟩,⟨(R u57 Z3003 57),Z7131,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z720,Z4540,Z720,Z720⟩,⟨(R u96 Z1541 96),Z5188,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2447,Z6254,Z2447,Z2447⟩,⟨Z3384,(R Z7435 u31 31),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,Z7760,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z969 u91 91),(R (R (R Z4777 u14 14) u78 78) u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5494 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2731 53),Z6642,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z332,(R (R (R Z3991 u14 14) u78 78) u91 91),Z332,Z332⟩,⟨(R Z1155 u31 31),(R (R (R Z4873 u14 14) u78 78) u124 124),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u57 Z2086 57),(R (R Z5787 u106 106) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2896 128),Z6960,(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨Z546,Z4272,Z546,Z546⟩,⟨Z1343,(R Z5026 u124 124),Z1343,Z1343⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6038,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3076,(R Z7206 u31 31),Z3076,Z3076⟩⟩,⟨⟨Z742,(R Z4586 u106 106),Z742,Z742⟩,⟨(R u96 Z1637 96),Z5281,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6329,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3467,Z7474,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3789,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u102 Z1954 102),(R Z5547 u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2752 117),(R Z6784 u31 31),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4024 u14 14) u78 78) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1185,(R (R Z4889 u14 14) u78 78),Z1185,Z1185⟩,⟨(R u46 Z2149 46),(R Z5818 u112 112),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2930 121),(R Z7004 u31 31),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4314 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5055 u124 124),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u46 Z2360 46),Z6110,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3209 u110 110),Z7278,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨Z765,Z4678,Z765,Z765⟩,⟨(R u65 Z1698 65),Z5312,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2609,(R Z6414 u31 31),Z2609,Z2609⟩,⟨Z3539,(R Z7522 u31 31),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7624,(R u1 Z14 1)⟩,⟨Z882,(R (R Z4742 u14 14) u78 78),Z882,Z882⟩,⟨Z1799,(R Z5398 u112 112),Z1799,Z1799⟩,⟨Z2668,Z6510,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z212 65),Z3859,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1076,(R (R Z4820 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2008,Z5719,Z2008,Z2008⟩,⟨(R u53 Z2809 53),Z6875,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4116,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R Z4945 u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R Z5860 u124 124),Z2225,Z2225⟩,⟨(R u57 Z2951 57),Z7090,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z649 u78 78),Z4398,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1507,(R Z5151 u106 106),Z1507,Z1507⟩,⟨Z2420,(R Z6198 u31 31),Z2420,Z2420⟩,⟨Z3341,Z7412,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3661,Z7692,(R u65 Z33 65)⟩,⟨Z928,(R (R (R Z4761 u14 14) u78 78) u112 112),Z928,Z928⟩,⟨(R u4 Z1834 4),(R (R Z5454 u91 91) u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2715,(R Z6581 u31 31),Z2715,Z2715⟩⟩,⟨⟨Z295,Z3885,Z295,Z295⟩,⟨Z1124,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1124,Z1124⟩,⟨Z2040,(R Z5762 u106 106),Z2040,Z2040⟩,⟨(R u117 Z2848 117),(R Z6923 u31 31),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z512,Z4198,Z512,Z512⟩,⟨Z1316,Z5008,Z1316,Z1316⟩,⟨Z2245,Z5982,Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z7142 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z730 u31 31),(R Z4558 u106 106),(R Z730 u31 31),(R Z730 u31 31)⟩,⟨(R u96 Z1582 96),Z5206,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u46 Z2455 46),Z6282,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3415,(R Z7444 u31 31),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,(R Z7788 u31 31),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4782 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1887 53),(R Z5499 u91 91),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2737 117),Z6678,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4005 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1161,(R (R Z4877 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u57 Z2095 57),(R Z5797 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2904,Z6977,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z555 4),Z4278,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1367 u31 31),Z5035,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2308,Z6054,Z2308,Z2308⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7239 u31 31),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z746,Z4616,Z746,Z746⟩,⟨(R u96 Z1643 96),Z5290,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,Z7481,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3806,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u102 Z1966 102),Z5558,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2757 53),Z6795,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4034 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1205,(R (R Z4893 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2189,Z5826,Z2189,Z2189⟩,⟨(R u121 Z2934 121),Z7022,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4332 u91 91) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1471 u31 31),(R Z5073 u91 91),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2404,Z6126,Z2404,Z2404⟩,⟨(R (R Z3234 u31 31) u64 64),Z7295,(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4702,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1726,Z5336,Z1726,Z1726⟩,⟨Z2623,Z6429,Z2623,Z2623⟩,⟨Z3546,(R Z7533 u31 31),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3596,Z7641,(R u65 Z20 65)⟩,⟨Z897,(R (R Z4746 u14 14) u78 78),Z897,Z897⟩,⟨Z1813,Z5404,Z1813,Z1813⟩,⟨Z2675,Z6526,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1090,(R (R Z4824 u14 14) u78 78),Z1090,Z1090⟩,⟨Z2013,(R Z5725 u112 112),Z2013,Z2013⟩,⟨(R u53 Z2819 53),Z6894,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4130 u91 91),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1279 121),(R (R Z4956 u91 91) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2232,(R Z5866 u124 124),Z2232,Z2232⟩,⟨(R u121 Z2977 121),Z7108,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z706,Z4414,Z706,Z706⟩,⟨(R u96 Z1527 96),(R Z5162 u124 124),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2439,Z6214,Z2439,Z2439⟩,⟨Z3355,Z7421,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R Z7702 u31 31),(R u4 (R u1 Z38 1) 4)⟩,⟨Z941,(R (R Z4766 u14 14) u78 78),Z941,Z941⟩,⟨(R u68 Z1848 68),(R (R Z5471 u91 91) u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R Z6594 u31 31),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z304,(R (R Z3980 u14 14) u78 78),Z304,Z304⟩,⟨Z1128,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1128,Z1128⟩,⟨(R u102 Z2057 102),(R (R Z5772 u106 106) u112 112),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2881 u64 64),(R Z6937 u31 31),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z518,Z4230,Z518,Z518⟩,⟨Z1330,(R (R Z5014 u106 106) u112 112),Z1330,Z1330⟩,⟨Z2258,Z5998,Z2258,Z2258⟩,⟨(R u121 Z3037 121),(R Z7179 u31 31),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z734,(R Z4566 u106 106),Z734,Z734⟩,⟨(R u96 Z1589 96),(R Z5220 u91 91),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2461,Z6302,Z2461,Z2461⟩,⟨Z3422,Z7450,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3763,Z7818,(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R (R Z4788 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R (R Z5506 u91 91) u124 124),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2741 117),Z6717,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4011 u14 14) u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1174,(R (R Z4881 u14 14) u78 78),Z1174,Z1174⟩,⟨(R u121 Z2126 121),Z5802,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2917 57),Z6985,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4294,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1398,(R Z5041 u112 112),Z1398,Z1398⟩,⟨(R Z2342 u110 110),Z6070,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7252,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z751,Z4644,Z751,Z751⟩,⟨(R u128 (R u96 Z1650 96) 128),Z5302,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩,⟨Z2581,Z6374,Z2581,Z2581⟩,⟨Z3493,Z7507,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3827,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5568 u112 112),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2780 117),Z6803,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4039 u14 14) u78 78) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1212,(R (R Z4897 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2207,(R Z5835 u124 124),Z2207,Z2207⟩,⟨(R u121 Z2939 121),Z7038,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z619,(R Z4346 u91 91),Z619,Z619⟩,⟨Z1476,Z5080,Z1476,Z1476⟩,⟨Z2408,Z6142,Z2408,Z2408⟩,⟨(R u128 Z3244 128),(R Z7334 u31 31),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u96 Z792 96),Z4714,(R u96 Z792 96),(R u96 Z792 96)⟩,⟨(R u102 Z1739 102),Z5371,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2645,(R Z6458 u31 31),Z2645,Z2645⟩,⟨Z3566,Z7555,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,Z7649,(R u65 Z25 65)⟩,⟨Z905,(R (R Z4750 u14 14) u78 78),Z905,Z905⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨Z2681,Z6546,Z2681,Z2681⟩⟩,⟨⟨(R (R Z250 u14 14) u38 38),Z3875,(R (R Z250 u14 14) u38 38),(R (R Z250 u14 14) u38 38)⟩,⟨Z1105,(R (R Z4851 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2025,(R Z5736 u112 112),Z2025,Z2025⟩,⟨(R u117 Z2833 117),Z6905,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4158,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1290,(R Z4965 u91 91),Z1290,Z1290⟩,⟨Z2236,Z5923,Z2236,Z2236⟩,⟨Z2999,Z7122,Z2999,Z2999⟩⟩,⟨⟨Z712,Z4524,Z712,Z712⟩,⟨Z1533,Z5181,Z1533,Z1533⟩,⟨Z2443,Z6238,Z2443,Z2443⟩,⟨Z3375,Z7429,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,(R Z7736 u31 31),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z964 u91 91),(R (R Z4773 u14 14) u78 78),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),(R Z5479 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z6618,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z327,(R (R Z3987 u14 14) u78 78),Z327,Z327⟩,⟨Z1136,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1136,Z1136⟩,⟨(R u102 Z2068 102),(R Z5779 u106 106),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u128 Z2890 128),Z6944,(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨Z541,Z4252,Z541,Z541⟩,⟨Z1337,Z5021,Z1337,Z1337⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6018,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨Z3072,Z7192,Z3072,Z3072⟩⟩,⟨⟨Z738,(R Z4581 u106 106),Z738,Z738⟩,⟨Z1599,Z5234,Z1599,Z1599⟩,⟨(R u46 Z2469 46),(R Z6316 u31 31),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3428,(R Z7456 u31 31),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3780,Z7834,(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z5540,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6753,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4020 u14 14) u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1179,(R (R (R Z4885 u14 14) u78 78) u112 112),Z1179,Z1179⟩,⟨Z2140,Z5812,Z2140,Z2140⟩,⟨(R u57 Z2922 57),Z6996,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4308,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1419 u32 32),Z5046,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2347,Z6090,Z2347,Z2347⟩,⟨(R u46 Z3178 46),(R Z7262 u31 31),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z755,(R (R Z4662 u112 112) u124 124),Z755,Z755⟩,⟨(R u1 Z1663 1),Z5308,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2602,Z6394,Z2602,Z2602⟩,⟨Z3501,(R Z7513 u31 31),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,Z3831,Z175,Z175⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1984,Z5573,Z1984,Z1984⟩,⟨(R u117 (R u102 Z2785 102) 117),Z6827,(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4046 u14 14) u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1222 96),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2216,(R Z5843 u112 112),Z2216,Z2216⟩,⟨(R u121 Z2943 121),Z7068,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z639,(R Z4362 u91 91),Z639,Z639⟩,⟨Z1490,Z5087,Z1490,Z1490⟩,⟨Z2412,Z6162,Z2412,Z2412⟩,⟨(R u128 (R u96 Z3294 96) 128),(R Z7367 u31 31),(R u128 (R u96 Z3294 96) 128),(R u128 (R u96 Z3294 96) 128)⟩⟩,⟨⟨(R u1 Z817 1),Z4730,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1762 u106 106),(R Z5380 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6474,Z2658,Z2658⟩,⟨Z3577,(R Z7579 u31 31),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3585,(R Z7602 u31 31),(R u1 Z10 1)⟩,⟨(R u65 Z854 65),(R (R Z4737 u14 14) u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,Z5395,Z1788,Z1788⟩,⟨Z2665,Z6501,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z206 65),Z3841,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1067 117),(R (R Z4817 u14 14) u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2004,(R Z5585 u124 124),Z2004,Z2004⟩,⟨Z2806,(R Z6850 u31 31),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z427 65),(R Z4096 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1235,(R Z4918 u124 124),Z1235,Z1235⟩,⟨Z2222,Z5856,Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7083,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4380,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1499,Z5113,Z1499,Z1499⟩,⟨Z2417,Z6186,Z2417,Z2417⟩,⟨Z3331,Z7401,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,Z7679,(R u65 Z30 65)⟩,⟨Z915,(R (R (R Z4758 u14 14) u78 78) u106 106),Z915,Z915⟩,⟨(R u4 Z1828 4),(R Z5423 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,(R Z6577 u31 31),Z2699,Z2699⟩⟩,⟨⟨Z281,Z3882,Z281,Z281⟩,⟨Z1116,(R (R (R Z4856 u14 14) u78 78) u124 124),Z1116,Z1116⟩,⟨Z2030,(R Z5759 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2845 117),Z6912,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z493,Z4182,Z493,Z493⟩,⟨Z1305,Z4978,Z1305,Z1305⟩,⟨Z2241,Z5970,Z2241,Z2241⟩,⟨(R u57 Z3010 57),Z7135,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z723,(R Z4544 u124 124),Z723,Z723⟩,⟨Z1544,Z5189,Z1544,Z1544⟩,⟨(R Z2450 u112 112),(R Z6258 u31 31),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3385,Z7439,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3735,(R Z7779 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R Z4778 u14 14) u78 78),Z970,Z970⟩,⟨(R u68 Z1864 68),(R Z5495 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),Z6646,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z333,(R (R (R Z3992 u14 14) u78 78) u91 91),Z333,Z333⟩,⟨Z1156,(R (R Z4874 u14 14) u78 78),Z1156,Z1156⟩,⟨(R u57 Z2089 57),(R Z5789 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u128 Z2899 128),Z6971,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4274 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1349,(R Z5029 u112 112),Z1349,Z1349⟩,⟨(R u46 Z2297 46),Z6042,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R Z3077 u64 64),(R Z7229 u31 31),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z743,Z4592,Z743,Z743⟩,⟨(R u128 (R u96 Z1639 96) 128),Z5283,(R u128 (R u96 Z1639 96) 128),(R u128 (R u96 Z1639 96) 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6330,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3469,Z7476,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3792,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R Z4797 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u102 Z1957 102),(R Z5549 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2753,Z6786,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4028 u14 14) u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,(R (R Z4890 u14 14) u78 78),Z1186,Z1186⟩,⟨Z2151,(R Z5821 u112 112),Z2151,Z2151⟩,⟨(R u121 Z2931 121),(R Z7006 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4326 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1447,(R Z5066 u112 112),Z1447,Z1447⟩,⟨Z2401,Z6114,Z2401,Z2401⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨Z767,(R Z4682 u124 124),Z767,Z767⟩,⟨(R u65 Z1700 65),(R Z5322 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6418,Z2610,Z2610⟩,⟨Z3540,Z7525,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3593,Z7633,(R u1 Z15 1)⟩,⟨Z885,(R (R Z4743 u14 14) u78 78),Z885,Z885⟩,⟨Z1802,(R Z5399 u112 112),Z1802,Z1802⟩,⟨Z2669,Z6513,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z213 65),Z3860,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1077,(R (R Z4821 u14 14) u78 78),Z1077,Z1077⟩,⟨Z2010,Z5721,Z2010,Z2010⟩,⟨(R u53 Z2810 53),Z6884,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z436,Z4122,Z436,Z436⟩,⟨(R u121 Z1268 121),Z4946,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2226,(R Z5861 u124 124),Z2226,Z2226⟩,⟨(R u57 Z2952 57),Z7093,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4406,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1509,(R Z5153 u106 106),Z1509,Z1509⟩,⟨Z2421,Z6202,Z2421,Z2421⟩,⟨Z3351,(R Z7414 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7695,(R u65 Z34 65)⟩,⟨Z935,(R (R Z4762 u14 14) u78 78),Z935,Z935⟩,⟨(R u4 Z1836 4),(R Z5462 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2716 u124 124),(R Z6582 u31 31),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨Z301,Z3886,Z301,Z301⟩,⟨Z1125,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1125,Z1125⟩,⟨Z2047,(R Z5763 u106 106),Z2047,Z2047⟩,⟨Z2859,Z6934,Z2859,Z2859⟩⟩,⟨⟨Z514,Z4210,Z514,Z514⟩,⟨Z1319,Z5010,Z1319,Z1319⟩,⟨Z2248,Z5986,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z7158,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z731 u31 31),(R Z4560 u106 106),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R u96 Z1583 96),Z5207,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u46 Z2456 46),Z6286,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3417,Z7446,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3757,(R Z7794 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4783 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1893 u38 38),(R Z5501 u91 91),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u117 Z2738 117),Z6682,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4008 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1163,(R (R Z4878 u14 14) u78 78),Z1163,Z1163⟩,⟨(R u121 Z2121 121),(R Z5798 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u128 Z2905 128),Z6979,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4282,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1394,(R Z5036 u112 112),Z1394,Z1394⟩,⟨Z2321,Z6058,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7243,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z747,(R Z4624 u112 112),Z747,Z747⟩,⟨(R u128 (R u96 Z1645 96) 128),(R Z5292 u112 112),(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6362,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,Z7486,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3809,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R (R (R Z4803 u14 14) u78 78) u91 91) u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R (R u102 Z1971 102) u110 110),Z5562,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u53 Z2758 53),Z6796,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4036 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1207 u32 32),(R (R Z4894 u14 14) u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2194,(R Z5829 u124 124),Z2194,Z2194⟩,⟨(R u121 Z2936 121),Z7024,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z595,(R Z4334 u91 91),Z595,Z595⟩,⟨Z1472,Z5077,Z1472,Z1472⟩,⟨Z2405,Z6130,Z2405,Z2405⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7298 u31 31),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4704,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R Z1734 u38 38),Z5338,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2634,Z6438,Z2634,Z2634⟩,⟨Z3547,(R Z7534 u31 31),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3599,(R Z7643 u31 31),(R u65 Z21 65)⟩,⟨Z899,(R (R Z4747 u14 14) u78 78),Z899,Z899⟩,⟨Z1814,Z5406,Z1814,Z1814⟩,⟨Z2677,(R Z6534 u31 31),Z2677,Z2677⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨Z1093,(R (R Z4825 u14 14) u78 78),Z1093,Z1093⟩,⟨Z2014,Z5730,Z2014,Z2014⟩,⟨(R u53 Z2820 53),Z6896,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z464,Z4134,Z464,Z464⟩,⟨(R u121 Z1280 121),(R Z4957 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z5867 u124 124),Z2233,Z2233⟩,⟨(R u121 Z2979 121),(R Z7109 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z707,Z4416,Z707,Z707⟩,⟨(R u96 Z1528 96),Z5163,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2440,Z6222,Z2440,Z2440⟩,⟨Z3357,Z7423,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3710,Z7712,(R u4 (R u1 Z39 1) 4)⟩,⟨Z942,(R (R Z4767 u14 14) u78 78),Z942,Z942⟩,⟨(R u68 Z1851 68),(R Z5476 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z6602,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z316,(R (R Z3982 u14 14) u78 78),Z316,Z316⟩,⟨Z1129,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1129,Z1129⟩,⟨(R u102 Z2059 102),(R Z5774 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2883 u64 64),Z6940,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z526,Z4238,Z526,Z526⟩,⟨Z1331,(R (R Z5018 u106 106) u124 124),Z1331,Z1331⟩,⟨Z2259,Z6002,Z2259,Z2259⟩,⟨(R u121 Z3039 121),Z7186,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z735,(R Z4570 u106 106),Z735,Z735⟩,⟨Z1593,Z5229,Z1593,Z1593⟩,⟨Z2463,Z6306,Z2463,Z2463⟩,⟨Z3424,(R Z7453 u31 31),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3775,Z7821,(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R (R Z4789 u14 14) u78 78) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u102 Z1907 102) 117),(R (R Z5507 u91 91) u124 124),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u117 Z2742 117),Z6719,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4012 u14 14) u78 78) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1176,(R (R Z4882 u14 14) u78 78),Z1176,Z1176⟩,⟨(R u121 Z2128 121),Z5803,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z6987,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4298,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨(R Z2344 u110 110),Z6074,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7254,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z752,(R Z4650 u112 112),Z752,Z752⟩,⟨(R u128 (R u96 Z1651 96) 128),Z5303,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩,⟨Z2582,Z6378,Z2582,Z2582⟩,⟨Z3495,Z7509,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3828,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5570 u112 112),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 (R u102 Z2782 102) 117),Z6818,(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4040 u14 14) u78 78) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u96 Z1213 96),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2210,(R Z5836 u124 124),Z2210,Z2210⟩,⟨(R u121 Z2940 121),Z7042,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4350 u91 91),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1479,(R Z5081 u112 112),Z1479,Z1479⟩,⟨Z2409,Z6146,Z2409,Z2409⟩,⟨(R u128 Z3245 128),Z7340,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4722 u124 124),(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1741,(R Z5377 u106 106),Z1741,Z1741⟩,⟨Z2647,Z6462,Z2647,Z2647⟩,⟨Z3572,Z7559,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3637,Z7650,(R u65 Z26 65)⟩,⟨Z908,(R (R Z4752 u14 14) u78 78),Z908,Z908⟩,⟨Z1818,Z5411,Z1818,Z1818⟩,⟨Z2690,Z6558,Z2690,Z2690⟩⟩,⟨⟨(R (R Z254 u14 14) u38 38),Z3876,(R (R Z254 u14 14) u38 38),(R (R Z254 u14 14) u38 38)⟩,⟨Z1108,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1108,Z1108⟩,⟨Z2026,(R Z5737 u112 112),Z2026,Z2026⟩,⟨(R u117 Z2835 117),Z6906,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4162 u112 112),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1291,Z4970,Z1291,Z1291⟩,⟨Z2237,Z5954,Z2237,Z2237⟩,⟨(R u57 Z3000 57),Z7126,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z714,(R Z4528 u112 112),Z714,Z714⟩,⟨Z1535,Z5183,Z1535,Z1535⟩,⟨Z2444,Z6242,Z2444,Z2444⟩,⟨Z3376,Z7431,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3722,(R Z7738 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨Z966,(R (R (R Z4774 u14 14) u78 78) u106 106),Z966,Z966⟩,⟨(R u68 Z1859 68),(R Z5484 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z6622,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z328,(R (R Z3988 u14 14) u78 78),Z328,Z328⟩,⟨(R Z1151 u31 31),(R (R Z4868 u14 14) u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u102 Z2072 102),(R Z5781 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2891,(R Z6950 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R Z543 u91 91),(R Z4254 u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1338,(R Z5022 u112 112),Z1338,Z1338⟩,⟨(R (R Z2290 u106 106) u112 112),Z6022,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3073 u64 64),(R Z7193 u31 31),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z739,(R Z4582 u106 106),Z739,Z739⟩,⟨(R Z1605 u91 91),(R Z5261 u112 112),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2472,Z6318,Z2472,Z2472⟩,⟨Z3430,(R Z7458 u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3784,Z7835,(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R (R Z4793 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),(R Z5542 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2747 117),(R Z6755 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4021 u14 14) u78 78) u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1180,(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),Z1180,Z1180⟩,⟨(R u46 Z2141 46),(R Z5814 u124 124),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 Z2927 57),Z6998,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4309,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1420 u32 32),(R Z5048 u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2349 46),Z6094,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R Z3180 u64 64),(R Z7263 u31 31),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z756,(R Z4666 u112 112),Z756,Z756⟩,⟨(R u1 Z1666 1),Z5309,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2606,Z6402,Z2606,Z2606⟩,⟨Z3503,Z7514,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1059 117),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1998,Z5576,Z1998,Z1998⟩,⟨(R u117 Z2786 117),Z6831,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4048 u14 14) u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1223 96),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2217,(R Z5845 u112 112),Z2217,Z2217⟩,⟨(R u121 Z2944 121),Z7071,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z640,(R Z4363 u91 91),Z640,Z640⟩,⟨Z1495,(R Z5098 u91 91),Z1495,Z1495⟩,⟨Z2413,Z6170,Z2413,Z2413⟩,⟨(R u128 (R u96 Z3299 96) 128),(R Z7368 u31 31),(R u128 (R u96 Z3299 96) 128),(R u128 (R u96 Z3299 96) 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4733 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R Z5383 u112 112),Z1765,Z1765⟩,⟨Z2660,Z6482,Z2660,Z2660⟩,⟨Z3579,Z7586,Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3586,(R Z7603 u31 31),(R u1 Z12 1)⟩,⟨Z859,(R (R Z4740 u14 14) u78 78),Z859,Z859⟩,⟨Z1789,Z5396,Z1789,Z1789⟩,⟨Z2666,Z6502,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1069 117),(R (R Z4818 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2005,(R Z5715 u106 106),Z2005,Z2005⟩,⟨(R u53 Z2807 53),(R Z6853 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4106,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1239 57),(R Z4930 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,Z5858,Z2223,Z2223⟩,⟨(R u57 Z2949 57),(R Z7086 u31 31),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4382 u106 106),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1500,Z5146,Z1500,Z1500⟩,⟨Z2418,Z6190,Z2418,Z2418⟩,⟨Z3337,(R Z7402 u31 31),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3647,(R Z7688 u31 31),(R u65 Z31 65)⟩,⟨Z916,(R (R Z4759 u14 14) u78 78),Z916,Z916⟩,⟨(R u4 Z1831 4),(R Z5427 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2713 u124 124),(R Z6578 u31 31),(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨Z1119,(R (R Z4857 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2035,(R Z5760 u106 106),Z2035,Z2035⟩,⟨(R u117 Z2846 117),Z6914,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z499,Z4190,Z499,Z499⟩,⟨Z1310,Z5004,Z1310,Z1310⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨(R u57 Z3011 57),(R Z7139 u31 31),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z728 u31 31),Z4546,(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R Z1551 u78 78),(R Z5201 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2451 u112 112),(R Z6260 u31 31),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3412,Z7441,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3737,(R Z7782 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z4780 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,(R Z5497 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6654,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z334,(R (R Z3994 u14 14) u78 78),Z334,Z334⟩,⟨Z1158,(R (R Z4875 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u57 Z2091 57),Z5794,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u128 Z2902 128),(R Z6973 u31 31),(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4276 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1363 u31 31),Z5030,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u46 Z2299 46),Z6046,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R Z3078 u64 64),Z7233,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z744,Z4606,Z744,Z744⟩,⟨(R u128 (R u96 Z1641 96) 128),(R Z5285 u112 112),(R u128 (R u96 Z1641 96) 128),(R u128 (R u96 Z1641 96) 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6342,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3470,Z7477,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3799,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),(R (R Z4798 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u102 Z1962 102),Z5555,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2754 53),Z6787,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4029 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1192,(R (R (R Z4891 u14 14) u78 78) u124 124),Z1192,Z1192⟩,⟨(R u46 Z2154 46),(R Z5822 u112 112),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z2932 121),(R Z7007 u31 31),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4328 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1469 u31 31),Z5069,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2402,Z6118,Z2402,Z2402⟩,⟨(R Z3232 u64 64),Z7284,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4686,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1706,(R Z5325 u91 91),Z1706,Z1706⟩,⟨Z2611,Z6422,Z2611,Z2611⟩,⟨Z3543,Z7526,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3594,(R Z7634 u31 31),(R u1 Z17 1)⟩,⟨Z888,(R (R (R Z4744 u14 14) u78 78) u112 112),Z888,Z888⟩,⟨Z1805,(R Z5401 u112 112),Z1805,Z1805⟩,⟨Z2671,Z6514,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1087,(R (R Z4822 u14 14) u78 78),Z1087,Z1087⟩,⟨Z2011,Z5723,Z2011,Z2011⟩,⟨(R u53 Z2817 53),Z6886,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z440,Z4126,Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z4949 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2228,Z5864,Z2228,Z2228⟩,⟨(R u57 Z2953 57),(R Z7098 u31 31),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z651,(R Z4410 u124 124),Z651,Z651⟩,⟨Z1518,(R (R Z5154 u106 106) u124 124),Z1518,Z1518⟩,⟨Z2423,Z6206,Z2423,Z2423⟩,⟨Z3352,Z7417,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3686,(R Z7699 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨Z938,(R (R Z4764 u14 14) u78 78),Z938,Z938⟩,⟨(R u4 Z1837 4),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2717 u124 124),(R Z6590 u31 31),(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z302,(R (R Z3976 u14 14) u78 78),Z302,Z302⟩,⟨Z1126,(R (R (R (R Z4861 u14 14) u78 78) u106 106) u112 112),Z1126,Z1126⟩,⟨(R Z2052 u38 38),(R Z5766 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2878,Z6935,Z2878,Z2878⟩⟩,⟨⟨Z515,(R Z4214 u106 106),Z515,Z515⟩,⟨Z1326,Z5011,Z1326,Z1326⟩,⟨Z2254,Z5990,Z2254,Z2254⟩,⟨(R u57 Z3015 57),Z7164,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z732,(R (R Z4562 u106 106) u112 112),Z732,Z732⟩,⟨(R u96 Z1587 96),(R Z5216 u91 91),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨(R u46 Z2458 46),Z6294,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3418,Z7447,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3758,Z7803,(R u4 Z144 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5502 u91 91),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u117 Z2739 117),Z6702,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4009 u14 14) u78 78) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1167,(R (R Z4879 u14 14) u78 78),Z1167,Z1167⟩,⟨(R u121 Z2123 121),(R Z5800 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2908,Z6982,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),(R Z4286 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1396,(R Z5038 u112 112),Z1396,Z1396⟩,⟨Z2334,Z6062,Z2334,Z2334⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7245,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z748,(R Z4638 u124 124),Z748,Z748⟩,⟨(R u128 (R u96 Z1647 96) 128),(R Z5297 u112 112),(R u128 (R u96 Z1647 96) 128),(R u128 (R u96 Z1647 96) 128)⟩,⟨Z2560,(R Z6366 u31 31),Z2560,Z2560⟩,⟨Z3489,Z7501,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3823,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1023,(R (R (R Z4804 u14 14) u78 78) u91 91),Z1023,Z1023⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5563 u124 124),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u53 Z2760 53),Z6799,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z387,(R (R (R Z4037 u14 14) u78 78) u124 124),Z387,Z387⟩,⟨(R Z1208 u32 32),(R (R (R Z4895 u14 14) u78 78) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2196,Z5830,Z2196,Z2196⟩,⟨(R u121 Z2937 121),Z7028,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z599,(R Z4338 u91 91),Z599,Z599⟩,⟨(R Z1473 u31 31),(R Z5078 u106 106),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨Z2406,(R Z6134 u31 31),Z2406,Z2406⟩,⟨(R Z3237 u31 31),Z7305,(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4708,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1735 u38 38),Z5339,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2635,Z6442,Z2635,Z2635⟩,⟨Z3548,(R Z7536 u31 31),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,Z7644,(R u65 Z22 65)⟩,⟨Z901,(R (R (R Z4748 u14 14) u78 78) u124 124),Z901,Z901⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨Z2678,Z6538,Z2678,Z2678⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨Z1099,(R (R (R Z4849 u14 14) u78 78) u106 106),Z1099,Z1099⟩,⟨Z2021,Z5731,Z2021,Z2021⟩,⟨(R u53 Z2821 53),Z6898,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4150 u106 106),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1282 u91 91),(R Z4960 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2234,Z5868,Z2234,Z2234⟩,⟨(R u121 Z2981 121),(R Z7119 u31 31),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z709,Z4418,Z709,Z709⟩,⟨(R u96 Z1530 96),Z5170,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2441,Z6226,Z2441,Z2441⟩,⟨Z3359,(R Z7425 u31 31),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3718,Z7724,(R u68 (R u65 Z62 65) 68)⟩,⟨Z944,(R (R (R Z4769 u14 14) u78 78) u91 91),Z944,Z944⟩,⟨(R u68 Z1853 68),(R Z5477 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2723 53),Z6606,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z317,(R (R Z3984 u14 14) u78 78),Z317,Z317⟩,⟨Z1132,(R (R (R (R Z4865 u14 14) u78 78) u106 106) u124 124),Z1132,Z1132⟩,⟨(R u102 Z2060 102),(R Z5775 u106 106),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2884 u64 64),Z6941,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z532,(R Z4242 u124 124),Z532,Z532⟩,⟨Z1335,(R Z5019 u106 106),Z1335,Z1335⟩,⟨Z2264,Z6006,Z2264,Z2264⟩,⟨(R (R Z3050 u91 91) u124 124),Z7190,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z736,(R Z4574 u106 106),Z736,Z736⟩,⟨Z1594,Z5231,Z1594,Z1594⟩,⟨(R u46 Z2465 46),Z6310,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3425,(R Z7454 u31 31),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3776,Z7824,(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R Z4790 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1909 117),(R Z5532 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2743 117),(R Z6722 u31 31),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4016 u14 14) u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1177,(R (R (R Z4883 u14 14) u78 78) u112 112),Z1177,Z1177⟩,⟨(R u46 Z2137 46),Z5807,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2920 57),Z6989,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4304 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1404,(R Z5044 u124 124),Z1404,Z1404⟩,⟨(R Z2345 u110 110),Z6078,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7259 u31 31),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z753,(R Z4652 u112 112),Z753,Z753⟩,⟨(R u128 (R u96 Z1652 96) 128),Z5305,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩,⟨Z2585,Z6382,Z2585,Z2585⟩,⟨Z3498,Z7510,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3829,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5571 u112 112),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2783 117),Z6824,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4042 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u96 Z1217 96),(R (R Z4899 u14 14) u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2212,(R Z5838 u112 112),Z2212,Z2212⟩,⟨(R u121 Z2941 121),(R Z7044 u31 31),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z637,(R Z4354 u91 91),Z637,Z637⟩,⟨Z1481,Z5082,Z1481,Z1481⟩,⟨Z2410,Z6150,Z2410,Z2410⟩,⟨(R u128 Z3247 128),(R Z7353 u31 31),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨Z811,(R Z4724 u124 124),Z811,Z811⟩,⟨(R u102 Z1744 102),(R Z5378 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2648,Z6466,Z2648,Z2648⟩,⟨Z3574,Z7567,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7655 u31 31),(R u65 Z27 65)⟩,⟨Z911,(R (R (R Z4753 u14 14) u78 78) u91 91),Z911,Z911⟩,⟨(R u4 Z1822 4),Z5414,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2693,Z6562,Z2693,Z2693⟩⟩,⟨⟨(R u102 Z264 102),Z3877,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1113,(R (R Z4853 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2027,Z5745,Z2027,Z2027⟩,⟨(R u117 Z2836 117),Z6907,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4166,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1299,Z4973,Z1299,Z1299⟩,⟨Z2238,Z5958,Z2238,Z2238⟩,⟨(R u57 Z3001 57),(R Z7128 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z716,Z4532,Z716,Z716⟩,⟨(R u96 Z1537 96),Z5185,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2445,Z6246,Z2445,Z2445⟩,⟨Z3378,Z7432,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3724,Z7749,(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z967 u91 91),(R (R Z4775 u14 14) u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R Z5486 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2728 53),Z6630,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z329,(R (R (R Z3989 u14 14) u78 78) u91 91),Z329,Z329⟩,⟨(R Z1153 u31 31),(R (R (R Z4869 u14 14) u78 78) u112 112),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2081 u112 112),(R Z5784 u106 106),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u128 Z2893 128),Z6952,(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R Z544 u91 91),Z4258,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1339,Z5023,Z1339,Z1339⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),Z6030,(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨(R Z3074 u64 64),Z7197,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z740,(R Z4583 u106 106),Z740,Z740⟩,⟨(R u96 Z1635 96),Z5266,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R Z2479 u64 64),Z6322,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3441,(R Z7459 u31 31),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3786,Z7846,(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R (R Z4794 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R Z5543 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2748 117),Z6759,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4022 u14 14) u78 78) u112 112),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1181,(R (R (R Z4887 u14 14) u78 78) u112 112),Z1181,Z1181⟩,⟨Z2145,(R Z5815 u124 124),Z2145,Z2145⟩,⟨(R u57 Z2928 57),Z6999,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4310,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1431 96),Z5049,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u46 Z2351 46),Z6102,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u128 Z3197 128),Z7273,(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨Z757,Z4674,Z757,Z757⟩,⟨(R u1 Z1668 1),(R Z5310 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2607,Z6406,Z2607,Z2607⟩,⟨Z3505,Z7516,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1062 117),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2001,Z5579,Z2001,Z2001⟩,⟨(R u117 (R u102 Z2787 102) 117),Z6843,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4054,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1226 96),(R (R Z4903 u14 14) u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2219,(R (R Z5851 u112 112) u124 124),Z2219,Z2219⟩,⟨(R u121 Z2945 121),Z7072,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z641,(R Z4364 u91 91),Z641,Z641⟩,⟨Z1496,(R Z5100 u91 91),Z1496,Z1496⟩,⟨Z2414,Z6174,Z2414,Z2414⟩,⟨(R u128 (R u96 Z3305 96) 128),Z7389,(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4734 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,Z5386,Z1773,Z1773⟩,⟨Z2661,Z6486,Z2661,Z2661⟩,⟨Z3581,(R Z7588 u31 31),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28570 ok28570)
