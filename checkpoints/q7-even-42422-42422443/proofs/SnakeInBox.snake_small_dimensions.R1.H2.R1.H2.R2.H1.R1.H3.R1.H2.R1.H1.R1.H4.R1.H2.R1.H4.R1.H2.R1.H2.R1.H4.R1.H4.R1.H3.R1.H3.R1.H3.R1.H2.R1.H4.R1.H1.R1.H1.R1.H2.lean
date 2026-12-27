import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37149 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293463) (lf 6494001593950499291158) (lf 155653)) (node (lf 11208532131) (lf 126452897726564) (lf 11208532131) (lf 11208532131)) (node (lf 1135011022429913260) (lf 9150422830154240180278) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1135030266232520908) (lf 1022413882771505178) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 1138699) (lf 3457357) (lf 6789149504627947126816) (lf 1138699)) (node (lf 3959808043) (lf 98963563118620) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 927853680941187148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 1022438074040942648) (lf 1908841) (lf 1908841))) (node (node (lf 14027202705) (lf 3383707) (lf 8117504232420335550502) (lf 14027202705)) (node (lf 62125695688749) (lf 1117019159478976540) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 9371954913417183887446) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449927759) (lf 6789122472035066576908) (lf 7449927759) (lf 7449927759))) (node (node (lf 12550627475) (lf 927840488345157684) (lf 12550627475) (lf 12550627475)) (node (lf 855785096552530070) (lf 918829989012013102) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 118761350267028) (lf 1022398488668962828) (lf 118761350267028) (lf 118761350267028)) (node (lf 114852565098911132447113276) (lf 8117414147233648443406) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204363) (lf 3309861) (lf 7674701301061115166742) (lf 1204363)) (node (lf 99517413499043) (lf 1144040758250029158) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819325103) (lf 9150593966940080570422) (lf 12819325103) (lf 12819325103)) (node (lf 2089175) (lf 1022420480244023328) (lf 2089175) (lf 2089175))) (node (node (lf 80999653353768227677749252) (lf 3342681) (lf 7674674284960909033504) (lf 80999653353768227677749252)) (node (lf 90671650296583557193433100) (lf 963872580610506780) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5973286981) (lf 112157703045196) (lf 5973286981) (lf 5973286981)) (node (lf 136355080093896) (lf 1022435875420307518) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1220629) (lf 102263507337244) (lf 7674728336952530599984) (lf 1220629)) (node (lf 3691421747) (lf 8264961094718503436332) (lf 3691421747) (lf 3691421747)) (node (lf 13893165199) (lf 9371954915616207143002) (lf 13893165199) (lf 13893165199)) (node (lf 7583965233) (lf 8117360102938608271372) (lf 7583965233) (lf 7583965233))) (node (node (lf 51129237069837) (lf 918836587491065914) (lf 51129237069837) (lf 51129237069837)) (node (lf 1116994424628740264) (lf 1135002771931398190) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 66526963769431) (lf 1022398488803180558) (lf 66526963769431) (lf 66526963769431)) (node (lf 1040505) (lf 8117261028144852451348) (lf 1040505) (lf 1040505)))) (node (node (node (lf 1105927) (lf 3424565) (lf 7010510430214329516058) (lf 1105927)) (node (lf 127005338427555) (lf 819749693805658140) (lf 127005338427555) (lf 127005338427555)) (node (lf 516129) (lf 918836586081779770) (lf 516129) (lf 516129)) (node (lf 15101305041) (lf 1022424878559035428) (lf 15101305041) (lf 15101305041))) (node (node (lf 9961593089371192508422) (lf 3408231) (lf 8117450185926272122912) (lf 9961593089371192508422)) (node (lf 130304812884133) (lf 963883575726948380) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 9150548944137946316878) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 1044959922616074328) (lf 2056429) (lf 2056429))) (node (node (lf 10256777044238889312262) (lf 9060614172) (lf 8117504242315940200504) (lf 10256777044238889312262)) (node (lf 33538661720085) (lf 963864885774172204) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085573321) (lf 1144037459110953056) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566565) (lf 8117504218126684389388) (lf 8389566565) (lf 8389566565))) (node (node (lf 12819112091) (lf 1135019265209892940) (lf 12819112091) (lf 12819112091)) (node (lf 105015911211163) (lf 8265069185507607035956) (lf 105015911211163) (lf 105015911211163)) (node (lf 136904298930377) (lf 1022401787740766228) (lf 136904298930377) (lf 136904298930377)) (node (lf 3416479) (lf 6789194534027151147028) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014184452) (lf 3408193) (lf 7231979445490303877146) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 963865983540641820) (lf 3825606697) (lf 3825606697)) (node (lf 13624713411) (lf 8486511182484352008250) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1022418282294476848) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 5435957263) (lf 3441009) (lf 8117504231320823922724) (lf 5435957263)) (node (lf 97318524510351) (lf 119853479051292) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132458639373) (lf 1144027563506303054) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 7969660049559096819724) (lf 7584194605) (lf 7584194605))) (node (node (lf 5973155865) (lf 1144008872412823596) (lf 8117504248913009967172) (lf 5973155865)) (node (lf 846776247694688404) (lf 1135001672419770412) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134467) (lf 138546787516516) (lf 14430134467) (lf 14430134467)) (node (lf 136904835801273) (lf 6936696425724523053070) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1564823) (lf 123154362826848) (lf 1564823) (lf 1564823)) (node (lf 4094074909) (lf 1035926877187637300) (lf 4094074909) (lf 4094074909)) (node (lf 53332555816989) (lf 1022407285433204758) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326221) (lf 7969930269934786052116) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3375389) (lf 6936768487716607623190) (lf 286731)) (node (lf 12013854883) (lf 136348368306276) (lf 12013854883) (lf 12013854883)) (node (lf 4228341807) (lf 9371864823832450269238) (lf 4228341807) (lf 4228341807)) (node (lf 17114603735) (lf 1022421579353014298) (lf 17114603735) (lf 17114603735))) (node (node (lf 9597722763) (lf 3178833) (lf 8560036935707285307424) (lf 9597722763)) (node (lf 12550774955) (lf 837769590141796380) (lf 12550774955) (lf 12550774955)) (node (lf 127008023109831) (lf 963882477960216652) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731273498665) (lf 1022424880169648188) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 3506559) (lf 7674674293757002055728) (lf 1812111379)) (node (lf 7583703085) (lf 139646433361948) (lf 7583703085) (lf 7583703085)) (node (lf 1695823) (lf 1144031961552814166) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 7969714092754625363980) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698373275) (lf 1116991672560844852) (lf 14698373275) (lf 14698373275)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 48934106587207) (lf 1022407284762116108) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104999932092) (lf 5903633724897170210836) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 1597587) (lf 3260711) (lf 6051252716781923729434) (lf 1597587)) (node (lf 810740302977712260) (lf 139646903238768) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 140200551833775) (lf 100063075139638) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332555800657) (lf 1022425977802244128) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 81000834017453136398098436) (lf 3473755) (lf 7674692299359418548256) (lf 81000834017453136398098436)) (node (lf 90673421238059478307602444) (lf 102262098051100) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7047159881) (lf 9150621000632472748108) (lf 7047159881) (lf 7047159881)) (node (lf 1117020816129196200) (lf 1022431477776384068) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10182836929063844724740) (lf 113258757996572) (lf 7969930285327948841008) (lf 10182836929063844724740)) (node (lf 12550840499) (lf 837764096207568940) (lf 12550840499) (lf 12550840499)) (node (lf 53331750412365) (lf 1144034160576069722) (lf 53331750412365) (lf 53331750412365)) (node (lf 974899) (lf 7674674273965792755724) (lf 974899) (lf 974899))) (node (node (lf 51129505521685) (lf 1008908580038639674) (lf 51129505521685) (lf 51129505521685)) (node (lf 1116994424494424216) (lf 6863008549512073887796) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12691900407449987383320) (lf 1022407284896333838) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389599345) (lf 6936696429023057936404) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 581639) (lf 3473719) (lf 7231916395095520575514) (lf 581639)) (node (lf 8486285992611741450374) (lf 963864884028997660) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4094042145) (lf 927843785336537146) (lf 4094042145) (lf 4094042145)) (node (lf 15101206689) (lf 1022438072698765348) (lf 15101206689) (lf 15101206689))) (node (node (lf 9731956875) (lf 3539303) (lf 7969930276531855818784) (lf 9731956875)) (node (lf 8707709976289488486540) (lf 1035941170838618140) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 8486484171881704013902) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 6493893502061884063756) (lf 1958091) (lf 1958091))) (node (node (lf 14429905047) (lf 138547525812252) (lf 7969849227131725791292) (lf 14429905047)) (node (lf 103916265447603) (lf 9371927868729675431980) (lf 103916265447603) (lf 103916265447603)) (node (lf 8265082710607389065360) (lf 9371981940512506298464) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8121147447) (lf 6124985643284297842702) (lf 8121147447) (lf 8121147447))) (node (node (lf 1319063) (lf 113258758275150) (lf 1319063) (lf 1319063)) (node (lf 9224218816401005428890) (lf 963869283820683316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696388745191374922) (lf 1022413882368851988) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3383707) (lf 8117360107336654782484) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646727) (lf 3195205) (lf 7969930273233320935450) (lf 1646727)) (node (lf 11879653543) (lf 1035923578652311580) (lf 11879653543) (lf 11879653543)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 1022424879364341808) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288604689) (lf 3424627) (lf 7674638259462424887334) (lf 3288604689)) (node (lf 131404458762415) (lf 1144034160575987740) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724082885) (lf 1144027563506401358) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389501005) (lf 6936651388628737638412) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877015) (lf 981880385338818606) (lf 14563877015) (lf 14563877015)) (node (lf 34638441930791) (lf 810743597954924590) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832836819) (lf 1144052852273938532) (lf 14832836819) (lf 14832836819)) (node (lf 136904768684216) (lf 6789149494732342476814) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 2214830105) (lf 123154228707424) (lf 2214830105) (lf 2214830105)) (node (lf 8389107741) (lf 1035926877858742324) (lf 8389107741) (lf 8389107741)) (node (lf 68725987057741) (lf 1022420479572934678) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260687) (lf 6493947550754970746902) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211553) (lf 7674674279463350894614) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 126452763590758) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341871) (lf 963870383332311094) (lf 8523341871) (lf 8523341871)) (node (lf 2089185) (lf 1022435873004388378) (lf 2089185) (lf 2089185))) (node (node (lf 10403045515) (lf 3342673) (lf 7305703374689027883040) (lf 10403045515)) (node (lf 11745452171) (lf 1008906378532012060) (lf 11745452171) (lf 11745452171)) (node (lf 8486466157489772093574) (lf 9371927886321861476428) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 66528037642341) (lf 1022435875286089788) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013707411) (lf 126452897726469) (lf 7231970450385677025328) (lf 12013707411)) (node (lf 97318524526737) (lf 7527055302971760164908) (lf 97318524526737) (lf 97318524526737)) (node (lf 12322920481182758551566) (lf 1144031961552912470) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718415) (lf 7674584201973245181964) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143888236565) (lf 981884783385329718) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120639541) (lf 1008901980754280494) (lf 8120639541) (lf 8120639541)) (node (lf 12618104419007622332438) (lf 1022420478901846028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114718399) (lf 5903651739295679725588) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 106501) (lf 3457325) (lf 6936696432321592819738) (lf 106501)) (node (lf 30239724216359) (lf 1135043454599921784) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228358201) (lf 9371981917422762115126) (lf 4228358201) (lf 4228358201)) (node (lf 53332555735073) (lf 1022438072430329888) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 112711552868493) (lf 3342685) (lf 7231979448788838760480) (lf 112711552868493)) (node (lf 103915460059301) (lf 981896874993221660) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012103) (lf 1144026463994773580) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 1022431477910601798) (lf 893003) (lf 893003))) (node (node (lf 12147925139) (lf 123154362794012) (lf 7010609525898806263864) (lf 12147925139)) (node (lf 12282388643) (lf 8265060173910305767468) (lf 12282388643) (lf 12282388643)) (node (lf 62127843434513) (lf 1135026961187209306) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056419) (lf 7969840193544191967244) (lf 2056419) (lf 2056419))) (node (node (lf 33537050976269) (lf 102263641997370) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 7600896326860307644468) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930391) (lf 1022420479036063758) (lf 136904298930391) (lf 136904298930391)) (node (lf 1024113) (lf 7969714097152671875092) (lf 1024113) (lf 1024113)))) (node (node (node (lf 1630343) (lf 3309881) (lf 8560081968405024210970) (lf 1630343)) (node (lf 1384489) (lf 94565516541980) (lf 1384489) (lf 1384489)) (node (lf 466993) (lf 8265105217603160948794) (lf 466993) (lf 466993)) (node (lf 123709622460577) (lf 1022420480646676518) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13892706443) (lf 3359083) (lf 8560280130087163756576) (lf 13892706443)) (node (lf 34637904994343) (lf 1144027563506122780) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197963) (lf 1008919572940324942) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 5682263784414951669772) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 837764097616855084) (lf 7969930291925018607676) (lf 2214797335)) (node (lf 99517816152213) (lf 9150593961442522431532) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 9298276029010826690656) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986798679) (lf 6124994650483552600078) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111055) (lf 117656804786262) (lf 10403111055) (lf 10403111055)) (node (lf 4094124077) (lf 981883682330198068) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388194831515674) (lf 1022424877485293588) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260681) (lf 7010609506107596963860) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646725) (lf 3342661) (lf 6125057710773940551712) (lf 1646725)) (node (lf 12416524453) (lf 1144009971319816220) (lf 12416524453) (lf 12416524453)) (node (lf 13758931139) (lf 1135009369001164858) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1022438073504071728) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715087) (lf 3449251) (lf 7674674288259443916838) (lf 10805715087)) (node (lf 7010555477762724118670) (lf 1117015860944044060) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323589) (lf 8265123247394833252438) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484269) (lf 6789095450437302304780) (lf 16980484269) (lf 16980484269))) (node (node (lf 12416458905) (lf 1035923580733145134) (lf 12416458905) (lf 12416458905)) (node (lf 93696104730989123407855654) (lf 819750797209681966) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14832787605) (lf 9298276032309361573990) (lf 14832787605) (lf 14832787605)) (node (lf 1007707) (lf 7010555459613533536270) (lf 1007707) (lf 1007707))) (node (node (lf 6509830169) (lf 1117015861950873696) (lf 6509830169) (lf 6509830169)) (node (lf 103916399665325) (lf 1116991671688364084) (lf 103916399665325) (lf 103916399665325)) (node (lf 12839492374438441746460) (lf 1022431474689376278) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3195157) (lf 6493974572352735019030) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 7674692293861860409366) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 1117019159478976519) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 981884781841825846) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794255) (lf 1022407286104293408) (lf 1794255) (lf 1794255))) (node (node (lf 13624369291) (lf 3178841) (lf 8560081971703559094304) (lf 13624369291)) (node (lf 33538393350181) (lf 1135007169977434140) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 9150593979034708475980) (lf 5436416071) (lf 5436416071)) (node (lf 108807751488355205487591464) (lf 1044959920737026108) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14161207443) (lf 95666571690012) (lf 7305766433879904206896) (lf 14161207443)) (node (lf 97318457409680) (lf 9371729710346070769708) (lf 97318457409680) (lf 97318457409680)) (node (lf 131405666967751) (lf 8486511200076538052698) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194641) (lf 6936768482219049484300) (lf 7584194641) (lf 7584194641))) (node (node (lf 15944730714125) (lf 1116992772072472630) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297241) (lf 9298167915131978907694) (lf 136901614297241) (lf 136901614297241)) (node (lf 119311441649815) (lf 1022431474018287628) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523849825) (lf 6936669407425293664276) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1155205) (lf 3457327) (lf 8117288053041151606810) (lf 1155205)) (node (lf 88859811084653856798556166) (lf 1144052852743716988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4228325409) (lf 9372062982216054931510) (lf 4228325409) (lf 4228325409)) (node (lf 6510288929) (lf 1022413883442593828) (lf 6510288929) (lf 6510288929))) (node (node (lf 918828891648401540) (lf 3375461) (lf 8117423164328507850784) (lf 918828891648401540)) (node (lf 130304007577765) (lf 112157702848540) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564335817) (lf 8265105228598277226574) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 1022435876628267088) (lf 614443) (lf 614443))) (node (node (lf 47832447000599) (lf 126450682527751) (lf 8117414170323392626744) (lf 47832447000599)) (node (lf 6863008549520194945170) (lf 8265069181109560524844) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 101553901283135817486237712) (lf 1035951066443448416) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 7969849200743446724620) (lf 1728691) (lf 1728691))) (node (node (lf 85837127663781805736280076) (lf 1008918475643289676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105016045559963) (lf 7600977391653600460852) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950553) (lf 1022435872199081998) (lf 16711950553) (lf 16711950553)) (node (lf 991329) (lf 7674584206371291693076) (lf 991329) (lf 991329)))) (node (node (node (lf 598033) (lf 3473723) (lf 7010609509406131847194) (lf 598033)) (node (lf 7046766631) (lf 819750793317302300) (lf 7046766631) (lf 7046766631)) (node (lf 1597507) (lf 8265123232001670463546) (lf 1597507) (lf 1597507)) (node (lf 843875) (lf 1022431475763118118) (lf 843875) (lf 843875))) (node (node (lf 1187857) (lf 3506539) (lf 7010609514903689986084) (lf 1187857)) (node (lf 34637770711055) (lf 1035945568885194780) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 9298167932724164952142) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 6936642381429482881036) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 94567060602924) (lf 8117504245614475083838) (lf 3825410069)) (node (lf 103915996881045) (lf 1144008871808630828) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794259) (lf 1117019159478976612) (lf 1794259) (lf 1794259)) (node (lf 8121032793) (lf 6125012664882062114830) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269903) (lf 119855693824090) (lf 1269903) (lf 1269903)) (node (lf 68723570860085) (lf 1008905280094470196) (lf 68723570860085) (lf 68723570860085)) (node (lf 9224362949183415074970) (lf 1022438071625023508) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195149) (lf 8560136008302017871892) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1384601) (lf 3293511) (lf 7674584212968361459744) (lf 1384601)) (node (lf 15637881001) (lf 981883680853491740) (lf 15637881001) (lf 15637881001)) (node (lf 47834057990211) (lf 7896134317226884448332) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071984270166999238) (lf 1022424879901212728) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11879456909) (lf 3416479) (lf 8117414160427787976742) (lf 11879456909)) (node (lf 8781505959783715618958) (lf 136347495727132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 8486511197877514797142) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523751535) (lf 7969687071156861091852) (lf 8523751535) (lf 8523751535))) (node (node (lf 50031738724379) (lf 1135002772535476270) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091751) (lf 9371783754641110941742) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564237461) (lf 1144050653250650224) (lf 14564237461) (lf 14564237461)) (node (lf 2056411) (lf 7674674275065304383502) (lf 2056411) (lf 2056411))) (node (node (lf 15100813457) (lf 1144037459580928096) (lf 15100813457) (lf 15100813457)) (node (lf 103916332548268) (lf 9372080995515052818484) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101305037) (lf 1022405086678351898) (lf 15101305037) (lf 15101305037)) (node (lf 3162391) (lf 7674566193072293806102) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 286725) (lf 3326231) (lf 6936723451720333836310) (lf 286725)) (node (lf 11476967587) (lf 8926396516) (lf 11476967587) (lf 11476967587)) (node (lf 138551150149804) (lf 9297996782744185028662) (lf 138551150149804) (lf 138551150149804)) (node (lf 17114603739) (lf 1022418280818081818) (lf 17114603739) (lf 17114603739))) (node (node (lf 1006739467) (lf 3408207) (lf 7010510433512864399392) (lf 1006739467)) (node (lf 3959775243) (lf 1116991671687872540) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768226848774) (lf 9150512914241415659596) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454243941) (lf 1044959920468590648) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 6936804530807277813808) (lf 7674638256168252850316)) (node (lf 7583703087) (lf 1144040757645852700) (lf 7583703087) (lf 7583703087)) (node (lf 8707854109071898132620) (lf 1035945568885309526) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927727) (lf 6936696424625011425292) (lf 7449927727) (lf 7449927727))) (node (node (lf 14698111123) (lf 1008905281503756340) (lf 14698111123) (lf 14698111123)) (node (lf 828762948696850582) (lf 8265069182209072152622) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 120960373522580) (lf 1022399588180606988) (lf 120960373522580) (lf 120960373522580)) (node (lf 139104127525053) (lf 7969849201842958352398) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1335435) (lf 3162407) (lf 7969849206241004863510) (lf 1335435)) (node (lf 99517413531813) (lf 138547391594608) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866543) (lf 9298167919530025418806) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089167) (lf 1130506871300915232) (lf 2089167) (lf 2089167))) (node (node (lf 81000833945388945089052676) (lf 3359067) (lf 8117396142730743578656) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 981886979388424220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 7047028805) (lf 1117004865827799116) (lf 7047028805) (lf 7047028805)) (node (lf 136355080093864) (lf 1130524465500487742) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 29139004497941) (lf 102263641554972) (lf 8117450194722365145136) (lf 29139004497941)) (node (lf 3959857203) (lf 819749697698054188) (lf 3959857203) (lf 3959857203)) (node (lf 8781587041621250719886) (lf 1035947767908565082) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 111225344864161882050265136) (lf 8560081960708442816524) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 51131384569883) (lf 927843786880041018) (lf 51131384569883) (lf 51131384569883)) (node (lf 1116994424628740248) (lf 1144009971320356910) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12691792317210438467608) (lf 1022399588314824718) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523751521) (lf 8559982885914686996500) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 122887) (lf 3473717) (lf 6789194537325686030362) (lf 122887)) (node (lf 127005875298467) (lf 837764092583575580) (lf 127005875298467) (lf 127005875298467)) (node (lf 4094107697) (lf 9150503897146556252218) (lf 4094107697) (lf 4094107697)) (node (lf 15101304993) (lf 1022425978070679588) (lf 15101304993) (lf 15101304993))) (node (node (lf 81605370723237347941498886) (lf 3424615) (lf 8560172043696106668064) (lf 81605370723237347941498886)) (node (lf 6936768500368374268044) (lf 981897974504865820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107537483) (lf 9371909873022863589454) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1044959922884509788) (lf 1941707) (lf 1941707))) (node (node (lf 12282175639) (lf 136348368306204) (lf 7231979464182001549372) (lf 12282175639)) (node (lf 93091568025198314593337380) (lf 9371909854331165917228) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709085556937) (lf 1035951067114553440) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566517) (lf 8560226075896518934540) (lf 8389566517) (lf 8389566517))) (node (node (lf 1319067) (lf 1135019265344110668) (lf 1319067) (lf 1319067)) (node (lf 9224227824150620029098) (lf 8486430114392524308532) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930329) (lf 1022405086275698708) (lf 136904298930329) (lf 136904298930329)) (node (lf 3449251) (lf 6936768486617095995412) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187975) (lf 3522881) (lf 7674701303260138422298) (lf 1187975)) (node (lf 7046832169) (lf 981880382318559260) (lf 7046832169) (lf 7046832169)) (node (lf 13624729795) (lf 1008908578629353530) (lf 13624729795) (lf 13624729795)) (node (lf 64328208785445) (lf 846773493613166640) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 2214731789) (lf 3457393) (lf 6789194543922755797030) (lf 2214731789)) (node (lf 105015240155303) (lf 1035947767908483100) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 1035941171509903438) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 8117234002149041668108) (lf 8389501029) (lf 8389501029))) (node (node (lf 10268893333) (lf 837765197128482862) (lf 8117504250012521594950) (lf 10268893333)) (node (lf 846777897163456660) (lf 1144008871808729132) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14430134419) (lf 139646433362020) (lf 14430134419) (lf 14430134419)) (node (lf 16712007896) (lf 7010483402019495477262) (lf 16712007896) (lf 16712007896))) (node (node (lf 1564815) (lf 1035951068523839584) (lf 1564815) (lf 1564815)) (node (lf 8389107765) (lf 98963563511860) (lf 8389107765) (lf 8389107765)) (node (lf 68725718605901) (lf 1022408384944848918) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162383) (lf 8117504222524730900500) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286739) (lf 3490077) (lf 7010555464011580047382) (lf 286739)) (node (lf 12013887651) (lf 136347495727111) (lf 12013887651) (lf 12013887651)) (node (lf 8523341883) (lf 927841586313281590) (lf 8523341883) (lf 8523341883)) (node (lf 1843415) (lf 1022424877887946778) (lf 1843415) (lf 1843415))) (node (node (lf 10403029131) (lf 3211601) (lf 6789194540624220913696) (lf 10403029131)) (node (lf 11611234443) (lf 927841584031383580) (lf 11611234443) (lf 11611234443)) (node (lf 7896134315035445444742) (lf 8265123241897275113548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66528037642343) (lf 1022425979681292348) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 3539327) (lf 8117396151526836600880) (lf 1812127763)) (node (lf 7583703081) (lf 1135043453861691420) (lf 7583703081) (lf 7583703081)) (node (lf 44535523139599) (lf 9150621006130030886998) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114718439) (lf 8117288045344570212364) (lf 17114718439) (lf 17114718439))) (node (node (lf 120409073868947) (lf 1135006071070359604) (lf 120409073868947) (lf 120409073868947)) (node (lf 3825655861) (lf 963865985285799982) (lf 3825655861) (lf 3825655861)) (node (lf 48934106488855) (lf 1022408384273760268) (lf 48934106488855) (lf 48934106488855)) (node (lf 1139548160517701820) (lf 6493929535256949604372) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 1597603) (lf 3309863) (lf 6125039693076896153626) (lf 1597603)) (node (lf 810742502000967812) (lf 139646433361927) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325175) (lf 1116992771199893558) (lf 17114325175) (lf 17114325175)) (node (lf 6510321753) (lf 936836690067718176) (lf 6510321753) (lf 6510321753))) (node (node (lf 95117487743115) (lf 3490139) (lf 7969840204539308245024) (lf 95117487743115)) (node (lf 97318390292645) (lf 1135009369000722460) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512069) (lf 9371981929517390020684) (lf 13490512069) (lf 13490512069)) (node (lf 136355079848104) (lf 1022435875822960708) (lf 136355079848104) (lf 136355079848104))) (node (node (lf 10182836931262867980292) (lf 117656804573212) (lf 8117504237917893689392) (lf 10182836931262867980292)) (node (lf 12148170915) (lf 9150422824656682041388) (lf 12148170915) (lf 12148170915)) (node (lf 62127843434573) (lf 1035947768579670106) (lf 62127843434573) (lf 62127843434573)) (node (lf 811059) (lf 8117396131735627300876) (lf 811059) (lf 811059))) (node (node (lf 33537319477261) (lf 1008908580172857402) (lf 33537319477261) (lf 33537319477261)) (node (lf 1531963) (lf 8264961099116549947444) (lf 1531963) (lf 1531963)) (node (lf 15101272279) (lf 1022408384407977998) (lf 15101272279) (lf 15101272279)) (node (lf 8389599329) (lf 7010483405318030360596) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 1171591) (lf 3522871) (lf 7305703371390492999706) (lf 1171591)) (node (lf 8486322021408760414342) (lf 981879282806915100) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 499761) (lf 9150512904345811009594) (lf 499761) (lf 499761)) (node (lf 123709890961617) (lf 1044959919126413348) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 96216999387275) (lf 3211625) (lf 8117504229121800667168) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 113257214492700) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698520779) (lf 981897975981359182) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 6936615359831718608908) (lf 1958059) (lf 1958059))) (node (node (lf 7896026202252887867526) (lf 139647037456412) (lf 8117423179721670639676) (lf 7896026202252887867526)) (node (lf 101716973740197) (lf 1008900881242652716) (lf 101716973740197) (lf 101716973740197)) (node (lf 941365585509941392) (lf 1117015860944175200) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8523800679) (lf 6493920524759159963662) (lf 8523800679) (lf 8523800679))) (node (node (lf 12819112079) (lf 981902375571374166) (lf 12819112079) (lf 12819112079)) (node (lf 9224227823600260169882) (lf 9150548929844295155764) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388745191374874) (lf 1022418280415428628) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3178761) (lf 8560081965106489327636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187973) (lf 3227973) (lf 8117504225823265783834) (lf 1187973)) (node (lf 12416524455) (lf 95665028186140) (lf 12416524455) (lf 12416524455)) (node (lf 11953832472922519257092) (lf 1035930176393625658) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892455) (lf 1022425978875985968) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 3473779) (lf 8117360117232259432486) (lf 5436088337)) (node (lf 131403519221903) (lf 123152013983772) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 9298276019115222040654) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389500973) (lf 7010438364923710062604) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780629) (lf 1008901982968873006) (lf 10805780629) (lf 10805780629)) (node (lf 34638441930775) (lf 9371756733043346669614) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564352197) (lf 1117019159479058534) (lf 14564352197) (lf 14564352197)) (node (lf 136904768684216) (lf 6936723447322287325198) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 53328528777241) (lf 123152819290119) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 9150620987438333214772) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555702301) (lf 1130506870629826582) (lf 53332555702301) (lf 53332555702301)) (node (lf 3293455) (lf 6936669408524805292054) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1138821) (lf 3244321) (lf 7010609507207108591638) (lf 1138821)) (node (lf 55528357437477) (lf 126452897808486) (lf 55528357437477) (lf 55528357437477)) (node (lf 34638576148527) (lf 9150548930943806783542) (lf 34638576148527) (lf 34638576148527)) (node (lf 14698602703) (lf 1022438072027676698) (lf 14698602703) (lf 14698602703))) (node (node (lf 11476787339) (lf 3424599) (lf 7674638256163890004000) (lf 11476787339)) (node (lf 12550758563) (lf 1035927976698888220) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489704943750) (lf 1008918473428697164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738633) (lf 1130522266342981692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161191059) (lf 9060614149) (lf 7674692308155511570480) (lf 14161191059)) (node (lf 797232803100295312) (lf 8043564137036567134252) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12322920480632667160590) (lf 9372062999808240975958) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718383) (lf 6789149493632830849036) (lf 17114718383) (lf 17114718383))) (node (node (lf 18143888236557) (lf 1008906381015384118) (lf 18143888236557) (lf 18143888236557)) (node (lf 94300641405253634983526424) (lf 8486511175887282241582) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14564384979) (lf 1022421578413490188) (lf 14564384979) (lf 14564384979)) (node (lf 140204511707326) (lf 6051225691885624573972) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 172037) (lf 3522861) (lf 7010483408616565243930) (lf 172037)) (node (lf 56628540153895) (lf 1144050653720461432) (lf 56628540153895) (lf 56628540153895)) (node (lf 4228358193) (lf 1116992771199991862) (lf 4228358193) (lf 4228358193)) (node (lf 6510321697) (lf 1130524463487221792) (lf 6510321697) (lf 6510321697))) (node (node (lf 774698310208405636) (lf 3318163) (lf 7305766425083811184672) (lf 774698310208405636)) (node (lf 103915460059277) (lf 1008918473160097820) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399365) (lf 9298276018015710412876) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971))) (node (node (lf 12147957909) (lf 8926298140) (lf 7231970454783723536440) (lf 12147957909)) (node (lf 12282388627) (lf 918828889500385324) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 1144034160576168026) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056371) (lf 8117414146134136815628) (lf 2056371) (lf 2056371))) (node (node (lf 51129237020685) (lf 1116994971229945914) (lf 51129237020685) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 8264979113515059462196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136903762043081) (lf 1022424877082640398) (lf 136903762043081) (lf 136903762043081)) (node (lf 1024097) (lf 8117288049742616723476) (lf 1024097) (lf 1024097)))) (node (node (node (lf 139271) (lf 3359035) (lf 6936804518712649908250) (lf 139271)) (node (lf 2751782949) (lf 1135001672419213340) (lf 2751782949) (lf 2751782949)) (node (lf 466977) (lf 963872582355566650) (lf 466977) (lf 466977)) (node (lf 1013430876934635680) (lf 1022421580158320678) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 113811198697611) (lf 3391851) (lf 6789194542823244169252) (lf 113811198697611)) (node (lf 26941189316623) (lf 981902372551442460) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698504387) (lf 8486511193479468286030) (lf 14698504387) (lf 14698504387)) (node (lf 2056363) (lf 5903624713299868942348) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 1008900883457245228) (lf 8117504244514963456060) (lf 3825410071)) (node (lf 103916265447589) (lf 9298167914032467279916) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 9372063005305799114848) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 6936651389728249266190) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819062935) (lf 1008926172224684122) (lf 12819062935) (lf 12819062935)) (node (lf 4094124061) (lf 9371927873127721943092) (lf 4094124061) (lf 4094124061)) (node (lf 14832853147) (lf 1022425976996937748) (lf 14832853147) (lf 14832853147)) (node (lf 3293449) (lf 7674692292762348781588) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1253521) (lf 3162439) (lf 6493992592248802672672) (lf 1253521)) (node (lf 15637749925) (lf 819754091852234780) (lf 15637749925) (lf 15637749925)) (node (lf 13758963909) (lf 1144016568390123578) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 1044959919931719728) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879456911) (lf 3187075) (lf 7010609516003201613862) (lf 11879456911)) (node (lf 8781505959783715651750) (lf 1135030259721961500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724033677) (lf 981902374027870294) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906480301) (lf 6936669403027247153164) (lf 15906480301) (lf 15906480301))) (node (node (lf 14563942553) (lf 95666438012974) (lf 14563942553) (lf 14563942553)) (node (lf 105015777091763) (lf 9371765740242601426990) (lf 105015777091763) (lf 105015777091763)) (node (lf 14161584277) (lf 9372063008604333998182) (lf 14161584277) (lf 14161584277)) (node (lf 1007675) (lf 7674638246268285353998) (lf 1007675) (lf 1007675))) (node (node (lf 6509830161) (lf 1135030260326170720) (lf 6509830161) (lf 6509830161)) (node (lf 139100906021045) (lf 1135006070466281524) (lf 139100906021045) (lf 139100906021045)) (node (lf 14832853197) (lf 1022435872735952918) (lf 14832853197) (lf 14832853197)) (node (lf 3227925) (lf 6789122477532624715798) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 7969840199041750106134) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 1135033558861054054) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911309487) (lf 9150566945342316298294) (lf 105015911309487) (lf 105015911309487)) (node (lf 2089179) (lf 1022408385615937568) (lf 2089179) (lf 2089179))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 6936804522011184791584) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1144014369366392860) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 9298167931624653324364) (lf 5973286983) (lf 5973286983)) (node (lf 108807751488355205353373736) (lf 1022424880303865918) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013756563) (lf 98964972404764) (lf 7674701315354766327856) (lf 12013756563)) (node (lf 97318457376912) (lf 6862999537914772619308) (lf 97318457376912) (lf 97318457376912)) (node (lf 114912858267791) (lf 1008926170815397978) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584161873) (lf 7010555458514021908492) (lf 7584161873) (lf 7584161873))) (node (node (lf 33537051025429) (lf 1135007170581987382) (lf 33537051025429) (lf 33537051025429)) (node (lf 136901614280873) (lf 9371954891426951331886) (lf 136901614280873) (lf 136901614280873)) (node (lf 14430036119) (lf 1022435872064864268) (lf 14430036119) (lf 14430036119)) (node (lf 1040509) (lf 7010456383720266088468) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1220741) (lf 3522863) (lf 8560009910810986151962) (lf 1220741)) (node (lf 88859811120682653817520134) (lf 1144052852877934716) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516153) (lf 9372080996614564446262) (lf 516153) (lf 516153)) (node (lf 6510223393) (lf 1022418281489170468) (lf 6510223393) (lf 6510223393))) (node (node (lf 1171471) (lf 3424613) (lf 8560145022098342395936) (lf 1171471)) (node (lf 103915728511117) (lf 1117004865827602460) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638077641) (lf 963883576666538062) (lf 15638077641) (lf 15638077641)) (node (lf 109412288176133264657432618) (lf 1022438075651555408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256632912558071889926) (lf 126452897726492) (lf 7674701319752812838968) (lf 10256632912558071889926)) (node (lf 1482805) (lf 927836088755142700) (lf 1482805) (lf 1482805)) (node (lf 101553901350691461298454544) (lf 123152819322976) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 137454121795762) (lf 8117423153333391573004) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 85837127663781805736230924) (lf 1008918475777507404) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648939) (lf 8265060178308352278580) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101272217) (lf 1022438071222370318) (lf 15101272217) (lf 15101272217)) (node (lf 925793) (lf 6789149498030877360148) (lf 925793) (lf 925793)))) (node (node (node (lf 335897) (lf 3506491) (lf 7674692296060883664922) (lf 335897)) (node (lf 3288670245) (lf 837765192095219740) (lf 3288670245) (lf 3288670245)) (node (lf 4765294659) (lf 9298140900131284402234) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 1022435873809694758) (lf 1892579) (lf 1892579))) (node (node (lf 1140973581) (lf 3539307) (lf 7674692301558441803812) (lf 1140973581)) (node (lf 91277957943850287122169894) (lf 117655261069340) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 51132727140421) (lf 9371954909019137376334) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 7010429357724455305228) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893717) (lf 1116987274514333740) (lf 8117540274411494113342) (lf 5972893717)) (node (lf 846777897163571364) (lf 9298194935630231552044) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1728707) (lf 1135033558256894052) (lf 1728707) (lf 1728707)) (node (lf 8121032761) (lf 6493947546356924235790) (lf 8121032761) (lf 8121032761))) (node (node (lf 1564827) (lf 1117012563281772634) (lf 1564827) (lf 1564827)) (node (lf 33539064438813) (lf 9150593965840568942644) (lf 33539064438813) (lf 33539064438813)) (node (lf 1810525) (lf 1044959918052671508) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 7674701299961603538964) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1646745) (lf 3342663) (lf 8117306070738196004896) (lf 1646745)) (node (lf 1400875) (lf 1008905279020367900) (lf 1400875) (lf 1400875)) (node (lf 56630687948871) (lf 8043708269816829296716) (lf 56630687948871) (lf 56630687948871)) (node (lf 1071984270166999206) (lf 1022425979412856888) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14026940557) (lf 3441021) (lf 7674701309857208188966) (lf 14026940557)) (node (lf 8781505959233624260750) (lf 138546787418140) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 1008923971792142422) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211023) (lf 8117261023746805940236) (lf 7584211023) (lf 7584211023))) (node (node (lf 50031738707979) (lf 1144009971790233646) (lf 50031738707979) (lf 50031738707979)) (node (lf 105015777091735) (lf 7600977388355065577518) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832672917) (lf 1144052852273938544) (lf 14832672917) (lf 14832672917)) (node (lf 2056379) (lf 7010609502809062080526) (lf 2056379) (lf 2056379))) (node (node (lf 123156108083344) (lf 1144037459110920199) (lf 123156108083344) (lf 123156108083344)) (node (lf 1135011022429913260) (lf 7896044233139708969014) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16980386013) (lf 1130491477735243802) (lf 16980386013) (lf 16980386013)) (node (lf 3211543) (lf 8560009908611962896406) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 548869) (lf 3162395) (lf 7674593214670058078230) (lf 548869)) (node (lf 12013838499) (lf 9060614244) (lf 12013838499) (lf 12013838499)) (node (lf 1564735) (lf 9371783759039157452854) (lf 1564735) (lf 1564735)) (node (lf 1843419) (lf 1022420479841370138) (lf 1843419) (lf 1843419))) (node (node (lf 1812045835) (lf 3440975) (lf 7674593220167616217120) (lf 1812045835)) (node (lf 11745468587) (lf 1135006070465789980) (lf 11745468587) (lf 11745468587)) (node (lf 127007486173379) (lf 9298086866831360507980) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 1022421581634715708) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3441023) (lf 7010591507102250238000) (lf 1204243)) (node (lf 62125695672361) (lf 136347495825436) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854107422429315212) (lf 117655261184086) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 7010483400919983849484) (lf 8523735119) (lf 8523735119))) (node (node (lf 12550627467) (lf 1035926879402246196) (lf 12550627467) (lf 12550627467)) (node (lf 855785096552431766) (lf 8486430111093989425198) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 120960776175764) (lf 1022401787203895308) (lf 120960776175764) (lf 120960776175764)) (node (lf 139105000063196) (lf 8117423154432903200782) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1597579) (lf 3211559) (lf 8117423158830949711894) (lf 1597579)) (node (lf 6641602578041397330052) (lf 138547525812336) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 9371954895824997842998) (lf 17114325179) (lf 17114325179)) (node (lf 1144037465285902542) (lf 1022421579755667488) (lf 1144037465285902542) (lf 1144037465285902542))) (node (node (lf 81000834017446539126980612) (lf 3391835) (lf 8560118000500578123808) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 1008908577555300380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5973352521) (lf 1144026463994675276) (lf 5973352521) (lf 5973352521)) (node (lf 128108541313192) (lf 1044959920871243838) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 83417800140907063963435012) (lf 112159246352412) (lf 8560172052492199690288) (lf 83417800140907063963435012)) (node (lf 3959873587) (lf 9371765739143089799212) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 119854284439642) (lf 1712209) (lf 1712209)) (node (lf 958563) (lf 6936804511016068513804) (lf 958563) (lf 958563))) (node (node (lf 18143888187405) (lf 963872583899070522) (lf 18143888187405) (lf 18143888187405)) (node (lf 9150418326558640242840) (lf 9372062977818008420398) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12691900403601495359512) (lf 1022401787338113038) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 1040497) (lf 6493974571253223391252) (lf 1040497) (lf 1040497)))) (node (node (node (lf 188423) (lf 3522869) (lf 6936768489915630878746) (lf 188423)) (node (lf 127005875364007) (lf 918828887084204060) (lf 127005875364007) (lf 127005875364007)) (node (lf 4094107681) (lf 7896134307331279798330) (lf 4094107681) (lf 4094107681)) (node (lf 15101272273) (lf 1022431475628900388) (lf 15101272273) (lf 15101272273))) (node (node (lf 9961593105863934074886) (lf 3457383) (lf 7674737335355692335136) (lf 9961593105863934074886)) (node (lf 8707709976289488486564) (lf 1008919572671741980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107553867) (lf 8265123242996786741326) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 5903597691702104670220) (lf 1941675) (lf 1941675))) (node (node (lf 14429659287) (lf 136347495137287) (lf 7305766440476973973564) (lf 14429659287)) (node (lf 93091568025198314593337364) (lf 8265123224305089069100) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123709085556881) (lf 9150621011627589025888) (lf 123709085556881) (lf 123709085556881)) (node (lf 7852564533) (lf 8560280119092047478796) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805764239) (lf 963883579015348302) (lf 10805764239) (lf 10805764239)) (node (lf 9224227824150620029082) (lf 927840486801653812) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9150593986187843141784) (lf 1022407285298987028) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3514795) (lf 7010555462912068419604) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253511) (lf 3547567) (lf 7969849208440028119066) (lf 1253511)) (node (lf 7046897705) (lf 1008901980485435420) (lf 7046897705) (lf 7046897705)) (node (lf 14161600707) (lf 9150593969139103825978) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 1022420481317765168) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288473613) (lf 3482023) (lf 6936768496512700645414) (lf 3288473613)) (node (lf 97318524477583) (lf 119854284357660) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 1117005965339525198) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 8559955859918876213260) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780631) (lf 918829990421299246) (lf 8117540284307098763344) (lf 10805780631)) (node (lf 1499191) (lf 9372062976718496792620) (lf 1499191) (lf 1499191)) (node (lf 14698569923) (lf 1135043453861691492) (lf 14698569923) (lf 14698569923)) (node (lf 16712007864) (lf 7674566188674247294990) (lf 16712007864) (lf 16712007864))) (node (node (lf 855771900466610318) (lf 1035951068658057312) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4094009373) (lf 1116991671688265780) (lf 4094009373) (lf 4094009373)) (node (lf 51133398229021) (lf 1022413882503069718) (lf 51133398229021) (lf 51133398229021)) (node (lf 3211535) (lf 8560226080294565445652) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3522845) (lf 7674638250666331865110) (lf 548883)) (node (lf 8338730055520019054755) (lf 138547391594596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228309039) (lf 9371873831031705026614) (lf 4228309039) (lf 4228309039)) (node (lf 17114603727) (lf 1022425977399590938) (lf 17114603727) (lf 17114603727))) (node (node (lf 11476770955) (lf 3244369) (lf 6936768493214165762080) (lf 11476770955)) (node (lf 11745452195) (lf 963870381587218460) (lf 11745452195) (lf 11745452195)) (node (lf 8486430125394151096454) (lf 981896876469731404) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 1022431477239513148) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10134659219) (lf 113258757996549) (lf 8560118009296671146032) (lf 10134659219)) (node (lf 91882494582086001678942224) (lf 1144050653250650140) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 44535523106831) (lf 1117010363386036310) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 8560009903114404757516) (lf 16040911055) (lf 16040911055))) (node (node (lf 120409073868939) (lf 1144013270325116980) (lf 120409073868939) (lf 120409073868939)) (node (lf 66524279136309) (lf 8265123225404600696878) (lf 66524279136309) (lf 66524279136309)) (node (lf 12618104419557713788998) (lf 1022413881831981068) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2089087) (lf 6789077440436839301140) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7158066364012550996100) (lf 3375405) (lf 6493974574551758274586) (lf 7158066364012550996100)) (node (lf 810742502202318980) (lf 139647037456496) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17114325167) (lf 1144014369366769718) (lf 17114325167) (lf 17114325167)) (node (lf 53332555800609) (lf 1022431475360464928) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 112709673787531) (lf 3539291) (lf 8117414157129253093408) (lf 112709673787531)) (node (lf 103915728511147) (lf 1144016568389681180) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027399367) (lf 1117004865827897420) (lf 14027399367) (lf 14027399367)) (node (lf 893027) (lf 1022438074846249028) (lf 893027) (lf 893027))) (node (node (lf 10182836931263069331460) (lf 123154228576284) (lf 8560226095687728234544) (lf 10182836931263069331460)) (node (lf 12148170899) (lf 9297996777246626889772) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434569) (lf 9371981937213971415130) (lf 62127843434569) (lf 62127843434569)) (node (lf 679987) (lf 7010609501709550452748) (lf 679987) (lf 679987))) (node (node (lf 51129505521677) (lf 102263641899066) (lf 51129505521677) (lf 51129505521677)) (node (lf 34638710399003) (lf 819754095744565300) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885015) (lf 1022413881966198798) (lf 16711885015) (lf 16711885015)) (node (lf 1024121) (lf 7305631310497920057364) (lf 1024121) (lf 1024121)))) (node (node (node (lf 1237127) (lf 3178809) (lf 7674638252865355120666) (lf 1237127)) (node (lf 8486322024707362447494) (lf 1008900880973791260) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 499745) (lf 9298086856935755857978) (lf 499745) (lf 499745)) (node (lf 123709890961569) (lf 1022413883576811558) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 11745239183) (lf 3260777) (lf 8560226086891635212320) (lf 11745239183)) (node (lf 8707709976289488437388) (lf 1117005965339246620) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758980235) (lf 9150566958536455831630) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 7010402336126691033100) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 783720902088310828) (lf 8560145037491505184828) (lf 1253401)) (node (lf 101716973740181) (lf 8486511174787770613804) (lf 101716973740181) (lf 101716973740181)) (node (lf 1008921229322190992) (lf 1135030259722092640) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523800663) (lf 7010429358823966933006) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319055) (lf 1008923973335646294) (lf 1319055) (lf 1319055)) (node (lf 1548349) (lf 9371909858729212428340) (lf 1548349) (lf 1548349)) (node (lf 12765696388745191309338) (lf 1022420479438716948) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211529) (lf 6936804515414115024916) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253509) (lf 3260741) (lf 8560226083593100328986) (lf 1253509)) (node (lf 15637749927) (lf 1116988373152940060) (lf 15637749927) (lf 15637749927)) (node (lf 11953940559313576148996) (lf 9371981919621785370682) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273252903) (lf 1022431476434206768) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 3539315) (lf 8560081975002093977638) (lf 5436219409)) (node (lf 105015105872015) (lf 1035951066443415580) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849485) (lf 9372062995410194464846) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315497005) (lf 5903651734897633214476) (lf 7315497005) (lf 7315497005))) (node (node (lf 12416393365) (lf 1008901983103090734) (lf 12416393365) (lf 12416393365)) (node (lf 31339772698647) (lf 6863008546213539004462) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564352149) (lf 1135033558256975974) (lf 14564352149) (lf 14564352149)) (node (lf 1024123) (lf 8117315068041846112270) (lf 1024123) (lf 1024123))) (node (node (lf 53328528777233) (lf 123154362925152) (lf 53328528777233) (lf 53328528777233)) (node (lf 68723570810909) (lf 9298194940028278063156) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057693) (lf 1022424877619511318) (lf 68725987057693) (lf 68725987057693)) (node (lf 3326223) (lf 7010456384819777716246) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 7231970436092025864214) (lf 1204357)) (node (lf 55528894308389) (lf 1117019159478976517) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216705591) (lf 9371909859828724056118) (lf 69823216705591) (lf 69823216705591)) (node (lf 1794263) (lf 1130524463084568602) (lf 1794263) (lf 1794263))) (node (node (lf 13624270987) (lf 3473751) (lf 7969786161343779700768) (lf 13624270987)) (node (lf 12550758539) (lf 100063074762780) (lf 12550758539) (lf 12550758539)) (node (lf 1646665) (lf 8486511192379956658252) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 1022438074309378108) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10403111059) (lf 94567060045852) (lf 7969840213335401267248) (lf 10403111059)) (node (lf 97318457409704) (lf 8264925065921484406828) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912858300615) (lf 9372081014206750490710) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 7010510422517748121612) (lf 16040714415) (lf 16040714415))) (node (node (lf 33537319477275) (lf 1008906381149601846) (lf 33537319477275) (lf 33537319477275)) (node (lf 136901614297269) (lf 1008901981559586862) (lf 136901614297269) (lf 136901614297269)) (node (lf 14564384967) (lf 1022424876948422668) (lf 14564384967) (lf 14564384967)) (node (lf 8523849849) (lf 6493947549655459119124) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 303109) (lf 3408175) (lf 7674566195271317061658) (lf 303109)) (node (lf 56628540203047) (lf 1144050653854679160) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228358177) (lf 1135007169977909302) (lf 4228358177) (lf 4228358177)) (node (lf 6510288977) (lf 1044959918857977888) (lf 6510288977) (lf 6510288977))) (node (node (lf 918813498284261508) (lf 3375457) (lf 7674701306558673305632) (lf 918813498284261508)) (node (lf 103915728511141) (lf 112156897542172) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270277) (lf 9372062994310682837068) (lf 14564270277) (lf 14564270277)) (node (lf 909387) (lf 1022438074980466758) (lf 909387) (lf 909387))) (node (node (lf 810731505810817156) (lf 6711115783) (lf 7674692312553558081592) (lf 810731505810817156)) (node (lf 12550824099) (lf 9371864818334892130348) (lf 12550824099) (lf 12550824099)) (node (lf 62127843418129) (lf 9372063002007264231514) (lf 62127843418129) (lf 62127843418129)) (node (lf 1859795) (lf 8560136003903971360780) (lf 1859795) (lf 1859795))) (node (node (lf 51131384569877) (lf 1135009369739460666) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 837768494254080052) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043033) (lf 1022425976594284558) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121098337) (lf 8560009907512451268628) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 204817) (lf 3391803) (lf 7010591495007622332442) (lf 204817)) (node (lf 3288670247) (lf 1144008871808172060) (lf 3288670247) (lf 3288670247)) (node (lf 401441) (lf 9150548933142830039098) (lf 401441) (lf 401441)) (node (lf 1859683) (lf 1022424878693253158) (lf 1859683) (lf 1859683))) (node (node (lf 13892968591) (lf 3441003) (lf 6936768495413189017636) (lf 13892968591)) (node (lf 34637904994319) (lf 1008923970718318620) (lf 34637904994319) (lf 34637904994319)) (node (lf 8043708269824413548682) (lf 1008919573745631310) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1663147) (lf 6493920523659648335884) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 94566926286892) (lf 8117450202418946539582) (lf 5972893719)) (node (lf 103916265447573) (lf 9371954890327439704108) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107619411) (lf 9372081019704308629600) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 7305586271203111387150) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269911) (lf 1008926172358901850) (lf 1269911) (lf 1269911)) (node (lf 8389107771) (lf 1008905279289163828) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 1022431474555158548) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326217) (lf 7969840197942238478356) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1384593) (lf 3211591) (lf 6789140497428692369440) (lf 1384593)) (node (lf 12416589993) (lf 837768490630152220) (lf 12416589993) (lf 12416589993)) (node (lf 918844288368394372) (lf 9372062984415078187066) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777095) (lf 1022420481854636088) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940559) (lf 3219847) (lf 7674692302657953431590) (lf 14026940559)) (node (lf 8781442908838841073806) (lf 1144037459110920220) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301325) (lf 9298140915524447191126) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 7010456379322219577356) (lf 1957999) (lf 1957999))) (node (node (lf 14564139161) (lf 95666572230702) (lf 14564139161) (lf 14564139161)) (node (lf 101717107957927) (lf 8264979110216524578862) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832836805) (lf 9372081023002843512934) (lf 14832836805) (lf 14832836805)) (node (lf 2072827) (lf 8117360104038119899150) (lf 2072827) (lf 2072827))) (node (node (lf 10625756950164750401552) (lf 1135030260460388448) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100906021037) (lf 1144013269855240244) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980353243) (lf 1022438071759241238) (lf 16980353243) (lf 16980353243)) (node (lf 3277077) (lf 6936696430122569564182) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 8117414151631694954518) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1135033558995271782) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819325111) (lf 9371927874227233570870) (lf 12819325111) (lf 12819325111)) (node (lf 17114521807) (lf 1022413883174158368) (lf 17114521807) (lf 17114521807))) (node (node (lf 1155085) (lf 3227993) (lf 7010591498306157215776) (lf 1155085)) (node (lf 33538393350157) (lf 918836583665713180) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 9371954907919625748556) (lf 7047028807) (lf 7047028807)) (node (lf 136904835915977) (lf 1022425979815510078) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 98965106622492) (lf 7969849220534656024624) (lf 14161240211)) (node (lf 97318323159184) (lf 810742498443296812) (lf 97318323159184) (lf 97318323159184)) (node (lf 16040730831) (lf 9150593986731289870426) (lf 16040730831) (lf 16040730831)) (node (lf 7584161841) (lf 7231916387398939181068) (lf 7584161841) (lf 7584161841))) (node (node (lf 51129237069845) (lf 1144014369836744758) (lf 51129237069845) (lf 51129237069845)) (node (lf 136901614280857) (lf 1144009971320258606) (lf 136901614280857) (lf 136901614280857)) (node (lf 972895731106496662) (lf 1022438071088152588) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523817073) (lf 7674539170375017906196) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1351813) (lf 3309873) (lf 6494001596149522546714) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 783720896249823260) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4228259873) (lf 7600977394952135344186) (lf 4228259873) (lf 4228259873)) (node (lf 12986944727638820388896) (lf 1022420480512458788) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 43433863553039) (lf 3457381) (lf 7305793446681575456800) (lf 43433863553039)) (node (lf 130304007577741) (lf 1135019264605519900) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638143177) (lf 8486466157483194499150) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1044959922079203408) (lf 1958125) (lf 1958125))) (node (node (lf 10256777027746147745798) (lf 8926396444) (lf 7969849224932702535736) (lf 10256777027746147745798)) (node (lf 33538930286629) (lf 9371873825534146887724) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553901350691461164236816) (lf 1117015860944076896) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8121131109) (lf 8560145011103226118156) (lf 8121131109) (lf 8121131109))) (node (node (lf 10805797015) (lf 112159112429644) (lf 10805797015) (lf 10805797015)) (node (lf 103916399648923) (lf 918833287546896436) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711885001) (lf 1044959917650018318) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 7010510426915794632724) (lf 3195139) (lf 3195139)))) (node (node (node (lf 598041) (lf 3522875) (lf 7969840201240773361690) (lf 598041)) (node (lf 3825541157) (lf 918829986595848220) (lf 3825541157) (lf 3825541157)) (node (lf 5033730115) (lf 9371927876426256826426) (lf 5033730115) (lf 5033730115)) (node (lf 1859779) (lf 1022438072832983078) (lf 1859779) (lf 1859779))) (node (node (lf 2214731791) (lf 3285391) (lf 8117414159328276348964) (lf 2214731791)) (node (lf 91277957943850287122169870) (lf 1144031961552699420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535388872717) (lf 113257214672974) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 7231790286609372577804) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825475609) (lf 1135001673023848492) (lf 8560280146579838173246) (lf 3825475609)) (node (lf 846777897163571348) (lf 9371981911925203976236) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1728659) (lf 1144040757645852772) (lf 1728659) (lf 1728659)) (node (lf 8120901689) (lf 7010456380421731205134) (lf 8120901689) (lf 8120901689))) (node (node (lf 12819030159) (lf 1135026961925505114) (lf 12819030159) (lf 12819030159)) (node (lf 68723570860061) (lf 9298167918430513791028) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 1022401787874983958) (lf 53332555817037) (lf 53332555817037)) (node (lf 3260685) (lf 7969849205141493235732) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1646761) (lf 3375437) (lf 8560027928508030550048) (lf 1646761)) (node (lf 3154485291) (lf 98962757812252) (lf 3154485291) (lf 3154485291)) (node (lf 98530627489893313900199942) (lf 8265069198701746569292) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8781695141208057757862) (lf 1022431476971077688) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11879587985) (lf 3506557) (lf 7969849215037097885734) (lf 11879587985)) (node (lf 1450033) (lf 139646433263644) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9150593984532266614870) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584210991) (lf 8559982881516640485388) (lf 7584210991) (lf 7584210991))) (node (node (lf 10404224881745549475850) (lf 1144009971924451374) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 101717107859607) (lf 8043699246124900122670) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776290500) (lf 9372081032898448162936) (lf 120960776290500) (lf 120960776290500)) (node (lf 2072701) (lf 7674692289463813898254) (lf 2072701) (lf 2072701))) (node (node (lf 1335331) (lf 1144037459715145824) (lf 1335331) (lf 1335331)) (node (lf 138551150198964) (lf 8043618185729653817398) (lf 138551150198964) (lf 138551150198964)) (node (lf 139103322218701) (lf 1022407285701640218) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227927) (lf 6493992586751244533782) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 155659) (lf 3244315) (lf 6789194535126662774806) (lf 155659)) (node (lf 11476983971) (lf 136347495727109) (lf 11476983971) (lf 11476983971)) (node (lf 4228341815) (lf 918834387058524214) (lf 4228341815) (lf 4228341815)) (node (lf 15101255887) (lf 1130506870898262042) (lf 15101255887) (lf 15101255887))) (node (node (lf 1812062219) (lf 3457359) (lf 8117315077937450762272) (lf 1812062219)) (node (lf 11611234467) (lf 1144013269854748700) (lf 11611234467) (lf 11611234467)) (node (lf 127008023044291) (lf 8265105227498765598796) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 1130507972691607612) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1543675923) (lf 3473791) (lf 7231952435987167510576) (lf 1543675923)) (node (lf 3288702993) (lf 138546787516444) (lf 3288702993) (lf 3288702993)) (node (lf 8707854109071898083468) (lf 1117010363385938006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 7674566187574735667212) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698111115) (lf 98964972896308) (lf 14698111115) (lf 14698111115)) (node (lf 855784546461073558) (lf 927837188266770478) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1761367) (lf 1022405085738827788) (lf 1761367) (lf 1761367)) (node (lf 139105000063164) (lf 8117504219226196017166) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1335443) (lf 3227943) (lf 8117504223624242528278) (lf 1335443)) (node (lf 774711505958748292) (lf 139646433361925) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819292335) (lf 1035927976699265078) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 1022424878290599968) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017453136196747268) (lf 3440987) (lf 7010609512704666730528) (lf 81000834017453136196747268)) (node (lf 90673421238057828838834188) (lf 102261292744732) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047094345) (lf 1035940071998275660) (lf 7047094345) (lf 7047094345)) (node (lf 1117020816129196200) (lf 1022425980218163268) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10182728842672787832836) (lf 113254932381701) (lf 7674737344151785357360) (lf 10182728842672787832836)) (node (lf 12282405043) (lf 8264979109117012951084) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 1135026961187111002) (lf 44535523156041) (lf 44535523156041)) (node (lf 958547) (lf 7010591487311040937996) (lf 958547) (lf 958547))) (node (node (lf 33537319477269) (lf 981886982408585274) (lf 33537319477269) (lf 33537319477269)) (node (lf 1116994424628641944) (lf 9372080992216517935150) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 103972048137830297584074776) (lf 1022405085873045518) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040481) (lf 6789122476433113088020) (lf 1040481) (lf 1040481)))) (node (node (node (lf 319495) (lf 3424567) (lf 7010555466210603302938) (lf 319495)) (node (lf 6715398561535624495238) (lf 927836086473162780) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 499769) (lf 8265069188806141919290) (lf 499769) (lf 499769)) (node (lf 15101272225) (lf 1022435873675477028) (lf 15101272225) (lf 15101272225))) (node (node (lf 9961593105863866925062) (lf 3506535) (lf 8560181050895361425440) (lf 9961593105863866925062)) (node (lf 8707655931444491223180) (lf 113256409186332) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 981897975176052814) (lf 13893214411) (lf 13893214411)) (node (lf 1958115) (lf 6124958620587021942796) (lf 1958115) (lf 1958115))) (node (node (lf 118209782145171) (lf 136348502523932) (lf 7674701321951836094524) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 981879284283686956) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1008921229322191048) (lf 9298194964217533874272) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147479) (lf 5903624714399380570126) (lf 8121147479) (lf 8121147479))) (node (node (lf 12819112087) (lf 113258624057422) (lf 12819112087) (lf 12819112087)) (node (lf 9224227824150619963546) (lf 9371873829932193398836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1794139) (lf 1022408384810631188) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 7674638249566820237332) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1384583) (lf 3178821) (lf 8117423161029972967450) (lf 1384583)) (node (lf 11342766245) (lf 95664222879772) (lf 11342766245) (lf 11342766245)) (node (lf 8338874188302428700867) (lf 9298167921729048674362) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280612) (lf 1022421580829409328) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5435957261) (lf 3391859) (lf 7010555472807673069606) (lf 5435957261)) (node (lf 105015240155279) (lf 1135026961187029020) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344827939107644646129676) (lf 1135020364117442638) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315693613) (lf 5903633720499123699724) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393367) (lf 981880385204600878) (lf 8560280156475442823248) (lf 12416393367)) (node (lf 31339772796967) (lf 9372080991117006307372) (lf 31339772796967) (lf 31339772796967)) (node (lf 14698569875) (lf 1144050653250650212) (lf 14698569875) (lf 14698569875)) (node (lf 16711876792) (lf 8560009904213916385294) (lf 16711876792) (lf 16711876792))) (node (node (lf 1318945) (lf 123152819290117) (lf 1318945) (lf 1318945)) (node (lf 8389107757) (lf 1144013269855141940) (lf 8389107757) (lf 8389107757)) (node (lf 68725718605853) (lf 1022418280549646358) (lf 68725718605853) (lf 68725718605853)) (node (lf 3244303) (lf 8560280123490093989908) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548899) (lf 3178785) (lf 6936804516513626652694) (lf 548899)) (node (lf 1351717) (lf 139646903238756) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 8265105215404137693238) (lf 8523341879) (lf 8523341879)) (node (lf 1843407) (lf 1022431474957811738) (lf 1843407) (lf 1843407))) (node (node (lf 13624254603) (lf 3260753) (lf 7010555469509138186272) (lf 13624254603)) (node (lf 12550791339) (lf 981884780365135900) (lf 12550791339) (lf 12550791339)) (node (lf 8486466154191170060422) (lf 9298140910026889052236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500754985) (lf 1130517868296405052) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 10403094675) (lf 9060515845) (lf 7010609521500759752752) (lf 10403094675)) (node (lf 97318524526761) (lf 1144052852273938460) (lf 97318524526761) (lf 97318524526761)) (node (lf 12322920481182758551622) (lf 1135024762163953750) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911023) (lf 6789140486433576091660) (lf 16040911023) (lf 16040911023))) (node (node (lf 981886983751221386) (lf 963870384875814966) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 8120639543) (lf 981880383795314734) (lf 8120639543) (lf 8120639543)) (node (lf 12618104419557713788950) (lf 1022418279878557708) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 14093884496544902529086) (lf 6936651393026784149524) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1089541) (lf 3440941) (lf 6789122479731647971354) (lf 1089541)) (node (lf 1368103) (lf 1135043454465704056) (lf 1368103) (lf 1368103)) (node (lf 1144019321196298414) (lf 9150620988537844842550) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 6510321745) (lf 1022435873407041568) (lf 6510321745) (lf 6510321745))) (node (node (lf 112711552835723) (lf 3195229) (lf 8560136014899087638560) (lf 112711552835723)) (node (lf 97318390292621) (lf 927853678659469340) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270279) (lf 1135019264605814860) (lf 14564270279) (lf 14564270279)) (node (lf 1007725) (lf 1044959921273897028) (lf 1007725) (lf 1007725))) (node (node (lf 10268876947) (lf 123151744991239) (lf 8560280138883256778800) (lf 10268876947)) (node (lf 12550856883) (lf 9371783753541599313964) (lf 12550856883) (lf 12550856883)) (node (lf 62128917192783) (lf 1117012562409291866) (lf 62128917192783) (lf 62128917192783)) (node (lf 111830139851395718072385586) (lf 7674692288364302270476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51131384602653) (lf 102263507779642) (lf 51131384602653) (lf 51131384602653)) (node (lf 34638576115755) (lf 9371765743541136310324) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384921) (lf 1022418280012775438) (lf 14564384921) (lf 14564384921)) (node (lf 8389533793) (lf 7674566191972782178324) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1368199) (lf 3277113) (lf 8117360110635189665818) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1035922479140667420) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 3825606689) (lf 9371873833230728282170) (lf 3825606689) (lf 3825606689)) (node (lf 123709890896033) (lf 1022418281623388198) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 11745222795) (lf 3309929) (lf 8117540257918819696672) (lf 11745222795)) (node (lf 1433647) (lf 1135020364117164060) (lf 1433647) (lf 1433647)) (node (lf 13893198019) (lf 9298140911126400680014) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 7674485122781442850828) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 783720902222528556) (lf 7969876248729490063420) (lf 1677910037)) (node (lf 103915996995733) (lf 1008900882047959084) (lf 103915996995733) (lf 103915996995733)) (node (lf 1008921229322158224) (lf 1144037459111051360) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 7674512145478718750734) (lf 8523800631) (lf 8523800631))) (node (node (lf 1564833) (lf 117656670568534) (lf 1564833) (lf 1564833)) (node (lf 4094124085) (lf 8265123228703135580212) (lf 4094124085) (lf 4094124085)) (node (lf 104576584816600607743361050) (lf 1022421578950361108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227913) (lf 7674674278363839266836) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384581) (lf 3293509) (lf 8560280126788628873242) (lf 1384581)) (node (lf 11879653541) (lf 1135002771930857500) (lf 11879653541) (lf 11879653541)) (node (lf 11953940561512800755716) (lf 1116994970223247418) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 108203214782563847118798918) (lf 1022435874480783408) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731956877) (lf 3252619) (lf 6936804525309719674918) (lf 9731956877)) (node (lf 131403384938639) (lf 123152819290140) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510062301381) (lf 9372081009808703979598) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980484301) (lf 6493947545257412608012) (lf 16980484301) (lf 16980484301))) (node (node (lf 14563877013) (lf 95666437914670) (lf 14563877013) (lf 14563877013)) (node (lf 34638307581975) (lf 8264961095818015064110) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832787653) (lf 1144040757645934694) (lf 14832787653) (lf 14832787653)) (node (lf 1040507) (lf 6936768483318561112078) (lf 1040507) (lf 1040507))) (node (node (lf 6509830173) (lf 1117015861816655968) (lf 6509830173) (lf 6509830173)) (node (lf 68723570745373) (lf 9371981916323250487348) (lf 68723570745373) (lf 68723570745373)) (node (lf 68725718491165) (lf 1022425977131155478) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178773) (lf 6051252714582900473878) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3326241) (lf 7305757412386998288406) (lf 1335429)) (node (lf 55528894341157) (lf 1117019160351539302) (lf 55528894341157) (lf 55528894341157)) (node (lf 69823216705583) (lf 8265123229802647207990) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114554575) (lf 1044959918455324698) (lf 17114554575) (lf 17114554575))) (node (node (lf 11476885643) (lf 3490135) (lf 8117360113933724549152) (lf 11476885643)) (node (lf 1417261) (lf 1116992771199516700) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 1008918474234003532) (lf 4899528773) (lf 4899528773)) (node (lf 108807751456828358694338600) (lf 1130524465366270012) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12013723795) (lf 95666437472284) (lf 8117414165925346115632) (lf 12013723795)) (node (lf 797232803100295312) (lf 9297942734051098345516) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14027448519) (lf 1008926170010091610) (lf 14027448519) (lf 14027448519)) (node (lf 62129722695761) (lf 6789194529629104635916) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51129505521691) (lf 100064484524086) (lf 51129505521691) (lf 51129505521691)) (node (lf 136901614297257) (lf 9150593962542034059310) (lf 136901614297257) (lf 136901614297257)) (node (lf 14564384919) (lf 1022425976460066828) (lf 14564384919) (lf 14564384919)) (node (lf 8523849841) (lf 6789095454835348815892) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 565253) (lf 3440943) (lf 7969714100451206758426) (lf 565253)) (node (lf 88858040197222780681601030) (lf 1144052852273938437) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 4228325425) (lf 1144014369366868022) (lf 4228325425) (lf 4228325425)) (node (lf 53332287299617) (lf 1022408385884373028) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828891447050372) (lf 3514795) (lf 7969849211738563002400) (lf 918828891447050372)) (node (lf 97318390243469) (lf 1035940071326973980) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012101) (lf 9372081008709192351820) (lf 15638012101) (lf 15638012101)) (node (lf 909355) (lf 1044959921408114758) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 9060515868) (lf 7969840217733447778360) (lf 1237015)) (node (lf 12550824083) (lf 8043708252224643252268) (lf 12550824083) (lf 12550824083)) (node (lf 101553310987325458780586000) (lf 9372081016405773746266) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 7674701295563557027852) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569869) (lf 1144016568994218042) (lf 51131384569869) (lf 51131384569869)) (node (lf 94905178115550791936065562) (lf 9150422829054728552500) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272265) (lf 1022431474152505358) (lf 15101272265) (lf 15101272265)) (node (lf 991345) (lf 7231862348601457147924) (lf 991345) (lf 991345)))) (node (node (node (lf 335889) (lf 3440955) (lf 8117396139432208695322) (lf 335889)) (node (lf 3825541159) (lf 810743593928343580) (lf 3825541159) (lf 3825541159)) (node (lf 11806195463340117327904) (lf 9298122885732774887482) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 827491) (lf 1022425978204897318) (lf 827491) (lf 827491))) (node (node (lf 7600842263877932630150) (lf 3457387) (lf 6936804524210208047140) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 117654455762972) (lf 25841409253391) (lf 25841409253391)) (node (lf 1679437) (lf 9150593980134220103758) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 6789068428839538032652) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 94566926385196) (lf 7969930293024530235454) (lf 2214797333)) (node (lf 101716973625493) (lf 94565517000748) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761491) (lf 126451354222692) (lf 1761491) (lf 1761491)) (node (lf 2039929) (lf 5903651735997144842254) (lf 2039929) (lf 2039929))) (node (node (lf 12819062927) (lf 1035947770123173978) (lf 12819062927) (lf 12819062927)) (node (lf 33539064504365) (lf 8486511179185817124916) (lf 33539064504365) (lf 33539064504365)) (node (lf 14698504347) (lf 1022435872601735188) (lf 14698504347) (lf 14698504347)) (node (lf 3178765) (lf 8117414150532183326740) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1646737) (lf 3260743) (lf 7010501426313609642016) (lf 1646737)) (node (lf 15637815465) (lf 918833285130780700) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 9372080998813587701818) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022421581366280248) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715085) (lf 3375485) (lf 7969840207837843128358) (lf 10805715085)) (node (lf 8781505959783715651726) (lf 7517011996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 1008923970986836054) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211047) (lf 7674539165976971395084) (lf 7584211047) (lf 7584211047))) (node (node (lf 1269787) (lf 1116988374025961518) (lf 1269787) (lf 1269787)) (node (lf 101717107957911) (lf 837765195719196718) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832836757) (lf 1135043453861691504) (lf 14832836757) (lf 14832836757)) (node (lf 2089211) (lf 6936804512115580141582) (lf 2089211) (lf 2089211))) (node (node (lf 15100813465) (lf 1144037459110920197) (lf 15100813465) (lf 15100813465)) (node (lf 139100905971885) (lf 9372062981116543303732) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053766861) (lf 1044959918186889238) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293461) (lf 7231844335302459260950) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 8560136009401529499670) (lf 1597575)) (node (lf 88255274414894044227608580) (lf 1144040758115811430) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 140200551866551) (lf 1008906379606097974) (lf 140200551866551) (lf 140200551866551)) (node (lf 1761487) (lf 1022418281220735008) (lf 1761487) (lf 1761487))) (node (node (lf 42334217805837) (lf 3277145) (lf 7231952427191074488352) (lf 42334217805837)) (node (lf 33538124849165) (lf 927843783054671900) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 1035940071327170636) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915945) (lf 1022431477373730878) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7748434236364146507923) (lf 100064618266652) (lf 8117423173124600873008) (lf 7748434236364146507923)) (node (lf 1466419) (lf 9371756731943835041836) (lf 1466419) (lf 1466419)) (node (lf 14027448463) (lf 9298167939321234718810) (lf 14027448463) (lf 14027448463)) (node (lf 62129454063665) (lf 7674638245168773726220) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 33537051025421) (lf 1144014369970962486) (lf 33537051025421) (lf 33537051025421)) (node (lf 833265998702641304) (lf 1116988373153480750) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1777753) (lf 1044959917515800588) (lf 1777753) (lf 1777753)) (node (lf 8523817057) (lf 7969687075554907602964) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1613957) (lf 3375413) (lf 6789149501329412243482) (lf 1613957)) (node (lf 100617059360931) (lf 810742494416699420) (lf 100617059360931) (lf 100617059360931)) (node (lf 516145) (lf 8265060181606887161914) (lf 516145) (lf 516145)) (node (lf 15101305049) (lf 1022421580024102948) (lf 15101305049) (lf 15101305049))) (node (node (lf 9961448974183116652550) (lf 3539301) (lf 7674728328156437577760) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 1144026463994478620) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769540) (lf 963883577471844430) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 1022438076188426328) (lf 1941731) (lf 1941731))) (node (node (lf 84023517546404981246148614) (lf 7516422151) (lf 8117423177522647384120) (lf 84023517546404981246148614)) (node (lf 31339638464533) (lf 8265105209906579554348) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573325) (lf 1135030259721994336) (lf 123709085573325) (lf 123709085573325)) (node (lf 8121131061) (lf 7969930265536739541004) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805797007) (lf 1117004866700378188) (lf 10805797007) (lf 10805797007)) (node (lf 103916399583387) (lf 9371864822732938641460) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711884953) (lf 1022399588717477908) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 7674593213570546450452) (lf 3326211) (lf 3326211)))) (node (node (node (lf 598057) (lf 3350935) (lf 8117414153830718210074) (lf 598057)) (node (lf 7046766629) (lf 927837185984806940) (lf 7046766629) (lf 7046766629)) (node (lf 13356277955) (lf 1008908577824047162) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 1044959919260631078) (lf 1859747) (lf 1859747))) (node (node (lf 3288473615) (lf 3375473) (lf 8117423166527531106340) (lf 3288473615)) (node (lf 105015240155307) (lf 1008926169741606940) (lf 105015240155307) (lf 105015240155307)) (node (lf 51132727140365) (lf 1117005965339426894) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 7674512144379207122956) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972959257) (lf 1144008872278605868) (lf 8560181070686570725444) (lf 5972959257)) (node (lf 828761849185206420) (lf 1116987273641852972) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14698602707) (lf 136347495825508) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 6493974567954688507918) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237135) (lf 123154228609120) (lf 1237135) (lf 1237135)) (node (lf 4094074925) (lf 9371954894725486215220) (lf 4094074925) (lf 4094074925)) (node (lf 68725987057755) (lf 1022405086409916438) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293453) (lf 8117423157731438084116) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7379454317793767374980) (lf 3440973) (lf 6494001599448057430048) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 1035926877187244060) (lf 3959791659) (lf 3959791659)) (node (lf 98531217785703672605851654) (lf 927853680135880780) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071983720075411622) (lf 1022435875017654328) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 14027071633) (lf 3359103) (lf 8117423167627042734118) (lf 14027071633)) (node (lf 3288719405) (lf 126451354222620) (lf 3288719405) (lf 3288719405)) (node (lf 8117504253868195217548) (lf 9298167937122211463254) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 6493974566855176880140) (lf 8523735143) (lf 8523735143))) (node (node (lf 10404368996933625331722) (lf 819754097153851444) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 855785096552530086) (lf 8265060175009817395246) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 120960776290452) (lf 1022395190134030348) (lf 120960776290452) (lf 120960776290452)) (node (lf 8389369917) (lf 7969840194643703595022) (lf 8389369917) (lf 8389369917))) (node (node (lf 2617548835) (lf 126452763508836) (lf 2617548835) (lf 2617548835)) (node (lf 138551150198956) (lf 8264979114614571089974) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353229) (lf 1022408385213284378) (lf 16980353229) (lf 16980353229)) (node (lf 3277079) (lf 6936714444521079078934) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p37149 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42cc7b1850d21694a3e0e18652a51b01340278386a51716f43b141438732050c1c052898cb21c0c3a982350ce1214e01d803f25111f263e48852906f20dc16d483f8cae22e441f866706861a041c487649087210c418c8e510614a262dc8584a3a706646fc517d807600f48be5173a05a3e940cc8efea1030a048e9503f850245ca7ddd03f1f76064484052878aaa172a8a6d2872299221e4728886a50f19848a15285a5063c0c0cc9030a50706440d28ef2a4e7085c9395281807600e493fcdcf1b260694712527d86721cea93dc64d237949e64249270917b22f44728842a4ef09fc1e891d2a4eb1dbc37f878ea4e71d1432b86e705fe09f41ef8667054620be45d88f1105d496617f9258a4e30c841c58370a4df077c1c3526d90722162935c3fd059546268c4872ea4d300ec01e9267864e0e541af52658ca207ea931c2171c7949861298e5ea48f491c030525f85c20b9c1e5525d80c2491c054525b80d601bc189525984fa0b6a92bc8e5117949562dc85808fc7010c47987e301811f3e47787cf00c1205e44881f510be205a90fc53b243e0182915c06124560862929c8bb11e223ea171c2e30491494644c87f991e61fe22e1c5c300fd493e46288a8a46b05c491a48e791f2239c397524d8a1a162c4e2523f83ea48fc3fe47f191ea1fc2925c79b0f6627f2924c4a10b51491e91c87cc907b20f445987eaa48b041c09e47d99a32331423d8cf08227044c3ec484791e2211a474c74511e223a4397489d91de2272921c80f248323cc3f1523f91de204a91ec2f503c60bca91dc8c510b147763a8858d23ba19ba91cc8f50fb148de0b9923581fa01fa919c7a713e948c625c8762a45f03fc03f522d87b22bea4efc9df13c201fa915c81b0f9948a62d487d180c21f4444f522786aa0ff2912c0610a7a487e90f87cea44712940af86370b5214f4910c89d243f23bc446521d80960bea90dc7e7103b23bc40e521981ea01fa90bc17500fd22ae3a685550b9622ac45b885b12120ed435b878ea3ab1c1c3a691d4a42b0ed442e85d0a4270cdc19a91e8a3e31ddc38991f090bb217443288aca4231ddc3858792a3a31de48e851cf8eea473a449c8f11125483e080807ea31b1dcc0bc85e523194836432885c90932124462c8e51189475e35d91d710b1482e8c288f6a3a71dcc20391d2a41304042a8807d0639481e8f386d6a3bf19648ef52058d9a1cd42ec520388f619ba8c1c5eb0dda027c8c15201832e06a47cd51ff84ea0ea28fec4b700fd17ce26585590be617628fdc5550b9120164798804a3f31f440304851916621423e4c7c91059235e46b86ba8f8f0cbc3e34901851e1b5a451c901114547de3bd832f083a0f1218cc55b0aba00b218ac31900ea0c528fac149070d47ce26884cf005919ce32c8672a3e3108c3c9442988521e4a469c65b0cbe0922468c7c911a21aea41ac6bb05b6234c47c88348f8b1f1445551ef8ef610841e551ed91f222928f5c0990316134c01651e9899a1324016454d8a9a22928f3c65d0cbe00b2440c8e511014796370852b0982027c27251c983020614016507d8de641f242ac0d5051e108417b483b851e0bda3e3c14907011f0e3e3883a8f831dbc3c789050f86211c48187c110aa0a0419291c90762478e2218370906f20dc461c8f11185478614082da87470e8c35d51df88f619ca8eec8c511ca22528edc0f9063547263c791c905b5476635d88a923af239446b51d58ee20a0420b817922ef45dc3c751d3864a0ec28e8c5f50f09473e2fd878490fb172427288a3120221f28e6c1750751472e451890111ed20e64728838a39320e44728906a38f091c387824aa38b013c123870f23251f4646e87d0a387117c24651c1807a099c1008228a37f0dec1cf51bd81fa07ea059c039057602ca8ddc7f1022723d440841118226044439d51b986520f0a8dbc327070146d601d8327066604d22c9c5930e7546ce01d816d00fd469e33b84b1234d46c61008226a35f014423184c70915431e32e8474a18709a413382c4a17b38a424c8e2ca113422486384972185422624e84a3217941f63bd82890dad41c6838908904a641f2838c25904be41c28d3c04f234d46b6027826b00fd46ae0878134a353043c0b68134a34f092c015848ea34b145c2a751a380a212c403f51a18e3a1c84866519f85760c728cec65b0eee1cea8cdc2bf232946661b0839ea32f465405a86f30589465601c80b2903723d440d519384ce013c100824aa32303dc07e8f16a31f013c134824c90e723cc43945438a8601fa358c76d10a6216c3e487c511ee22ac2e585cd0e4e1ac43c0517f8ee6130c0bc917f0f92214c451918d876e1cb42e7517f901221f48bf81b8a31712ec03f46ad8d5a1acc39783b1231323a4478885690ff20bc43f82a7854e1ae427351878306061c01651859202214a0e8c1d1070d15363e089028a8f151c03b854ca30714a426084e4a303450c79684dd228d0a9e37682a6a2ef45dc1da51718cae1d143739170a2ff18ec272517d86520d828bdc7fd11de1f9a431c7c710c545e63d38d6ea2ef240c8bac8f910a90a9e04f82a6a2e70c8c1d85171842e19a21d1c8f911a50e861d18079074145be1978335049523fe48088fea2db0f9404f81b8a2d7196c38782450cfd45a6260847b0a1d1a8e039807906391a86350807d0d45) (ReplayFast.packedGroup 6 0x85c3a286668e531ca43c75335864e0d72999d3070f0d10a63898428a6630cc4124532f872a1d9a996c28505ed4cae14286d6a653085c1a153278f66353a992c4c50e12144a991c3bd0e754c863d98aeea61f0f740bc930ea63f022401652d982f222aa8e5c74325b11ba637491caa63b08d416d484990920dc298dc32907894c6698c87ab0f2a353a98ccd790f32352a8cfc709233d4c5e3e787e6a62b21742e653138daa0b22988c32507654c3e35883b2a61b03dc280530b908a1cba984c26b04994c1e35e8792a40f481c5774b61a60e0fb41f58b60a60f2fcc1f78b1ca40f2c1c3d58b04831b082c016418b831a062c1e09206a60b01dc23a530382e20e9a980c0730aa10b0616086d6a5ff1fc43e552fd87a24bee13f83b4a5f30ca439d52f7851246e297ac3cb25e70a4c14a8318a5e302348ca52ef84420b12976c80b03714bae0118338a5d315642be52e781ea0bda972c45f09154b8e2fe929ca5c31c2c25784bd0cf1032e14880cb05ed4b7e1368246a5bb082412352db82220d3409a52d987da1db296bc46b10e2018296ac4af09621d8a969c5f909f94b4614782faa59f1d94966c4bd0ecd4b2e13c86a4a59309d41cf52c78bf615fa962c2f705f20a3412552c38b1a224c45352c182da04d295fc28f07854af60888134a397472c3b652bb8ff21efa94ec6ef0f094a562ee84c311ad488e2ee922291e314a44785287910e22a2941c6ef0f0d497e377925d8bfe1e12922c5950b8948d62aa85e32447130c2e4521f84ee1a9290ac4c50b91480e26185cca3f71a0433251dd8dc61db28dfc2770d51221644288930b19467e13e88cea32f117c247483f8e8a20fa8bfc5e522fd4636024921ea2ef00c492e51698ee6485243ec77110f91f0620b87c0a07f19648ee48f989864632455c77311551abe01c91968d5b1abc35648f581d6488a479c751240523c6380916891df1de494a44298eee10a2476c1a9253923ae3bd925e91cb069c94148e38ee640fa46ec04524890b8e02782e291b709d491a48d98ede4a1a46bc77123f523360b391be916f03e48cf43b58ee60ed2332c6570cc9049601981248cdf1964337421b806a086a10ec0350439086601a821888d700dc235446d806e11b2052c0310149029e01880a6814300c405040a38062028a054c031015104fe022813e827b011409e4141808a050209dc045027504a60198128817f010c05f40c38086030a060c0430181031e02180c6818b010c0624239808e08e211dc047047508de0238236825b00cc096446f806e11ba10fc035043d08f6023823c825700cc09541278066049a23fc04908fd1206024848088fb012423e44838092120a338c6590ce121b646e886c90532374414481f91ba207a3eec8dd0fb9223e46e88cc8fd323743f4487791ba223a435c8dd10ed2196477886a904f23bc41347fd91de1ff23f9c8ef0fe5212e432884a908b2194422483390ca20ca406c8651019225e45b8896901722dc40548cf91ca235a45dc8e511c521064788840916323c445d485f90be22c2438c85f10e1228642f88a09123217c448487b90be21ea459c8b3119d20ae459882a904322cc41047bd91ea1ef2457c8f5115d21a647a8868904723cc411472f91da1cba46ac8eb0e5d1aee46d86ba8fab236435d47d391aa1aea030c7d500c11f363e980608f971f3403047bf8f960182008c7bf00211ef63de8010914b105c383876f02f20a048bb4781920623e445285d087631dcc1d843b38ee60eca1dbc773076d1db63b687808f1f1dbc3c745cd8ee217322e8c7710ba117263b885c88b971dc42e545cf8ee2173a333c6570ccd19a632b8668a55f014495752b180a24ac28e2c2672389471e02791c6816703e405951c380a2470a42ac71510a946e63bd91b8a363099c8d851a9807646a28d3c26d234d46ae01d91aaa337022c8cd4247809e091a124c04f0491092e027824a849f013c127448f80a2123a249c05109251236028848c89170144245449180a212423c9c7770f250936027824c844f00f4113516f809e45ba1e5c77b079517663bc85d88f131dd43c440b7807202da05ac0390169083632f820c88cf19742334135807604d206bc04b01ad19fe32d867e829701340a540b9807202e233ec65b0cf919ee32d867a8cf3196c33c4225807a0892116c03d045908a601e8228845700f41154475807e11d21e1c77b07850f163bd83c4878f1dec1e343c98ef60f223c5c7750f151e1e3ba87868f0b1dd43c245f38ef217ca902c7792409234e02788d2a18f00fc863521f81da487a95cc88d0a79487e24c921e812b025436b4b17a5720c0c1848b16a5732e8417f8b60a56f123c32e84650e754ad639d811f2565158e712863b1d3d15862b08563005945468a890a90c6a42aa8a8c63b0c724542959c6cf0d9a026c8f3509ba566426c228908ca567114c22a9102a5631454957c46309194ab6025804f05e94aae3738217054547d6197841d23e94aa632f86cf04520b1a953c5bf0ecd4a4e1cc9292a54b114c22a8f170326410a951c5ad0ecd4306860866120f54a8679d8fdf034a42e2068c4d101a2026a94fc17303f5170e2e085c2a53b06440d28efaa53705a40b38766a53316d42ce52978ec61d940ba839ea52b156439d5293872e01fa7d6cfaf1e8e14347d652919e0a3eac0d990b89ec7)) (q (ReplayFast.packedGroup 6 0x43ca40c08b23cd51fe32d807b00f21a92a3ec07501fa03dc954520387ee2f7ca3983cd0e6e1bc42ed947d290237e49019353080a101ca3f8c2501e2050c0fd548197be0c8ca40547d87ee2f7c1919473079a1bc4a3e9481a90211049a954818bb635045ef874510ae2104a4084530689520642d87c510b222046a08735024206948e8925f1a42327437284c309ce173c23485550b0216b4680547d8bb60fdc5ef94730de251f40e081bf28fe480c9a9547f8d8e1cdc2038409184a2e6c0a191bd265951f62ed83f717be350432d8d4913fa51cc39a87370de2480c9a98405080e102421f843b184a2e6c70e8e1f02860c3c18891a91a9e1a0c71a876123fa1602901c85b0f8a474492f8d2124063272a3dc8ad241a0ecaa39d4731a9551e626285cca8ef186c68e54739a7a196c6a286830d4251cca3ac7a51aa551ce32d8d450cba188c3108cd7092633f423d8eb6a8e312eca37c1010a9d51b63e885a2a8d71af436282f6a8d309ac12554678cee1d8aa32c0f92329439616c90e4a8c705ac09a52df8cfe4b7c33c4b7b8a6614bc5bd546182de46aaa2fc0f902021402986c0ff2619517607e929ea8b7076c1e454598cb648d2a2bc58109ee15faa2ac3f30f0d48d62ab873a868f0d1c53546e9a46a178c3745453842e296a479c65911e5514638d850ea7db4fb403b929ea883424c85a843721410d1e3dd87b1068d29be124837e868f29941a38a6ea6170cb4088836085470c2415151fb865e0f0a1a3c34714d529b6468882c91ab233c46a4347868e1edc5364a5ba7460c849854a5791461722116c27304590d1e97187750bf616e48e787890d7e1b6437883cd147a299c52d8a57042e0d1c334c57d0b0a15749608766868f299ca208469289619a42bf88bf024221141a3831f0e75296e533878928824cbc1f9944714b2296c234944b24ee15fc42c835524ae47ec3b55441a882299453387410e7a1d145378a6d14ae1dd42dc85fb25c6473ca27c7890d7e5136a23944b0afe0d3c39d544b8ab61d8ca24c4b708e9511e2c2944586aa1d9aa21c8870a1d51063dd8a6aa87f1ddca1ec3270e7550ee13f8a3ca873080412344d38996134c23a54378aae1712a1ac2cd05920884145802ca8670e548db52dd8d3e4b7433f543185b208daa17c33f04314dbe247848b235e4dba08cc14b022f046408b873aa85b50743df542b820e04a2283c6bd0d92140227fc67f0d4913ee28386c309fd13b627d84ed0dad205e07588170a6d50a61958331073d509e19a829307915096410886ea84719b411c542181d6507e40981f4a83b1fe409d44f189e211d2a0dc0e30062011408387cb0fe2504aa0cc6c50daa140aa0bc1a50151505625d8550a8270694093541182120644093480390f6200aa07c45b08d550360908580980b1044204840d1809502e2b4873aa81312ec25c807d00f6501e3b183a6a80b04042a8540380e61712a00c4f50aa14ffe07d854ea69f01e49a753fd8276002c11b53c7810e4f1c9ca53fb82e207ea9fcc31b04ea09dc3b553f784ea0c6a9fac4b109214fce35e86c90a054fc6379932aa7df48e405353ed82e61712685c6831a154fae03e80750a9d1aa63b086a88fc7021c3f153e981fa0c6c03c81faa7cf03dc94f53e5893a1f3a9f1c07d06354f86193837ea7bf1c3c122867aa7bb1bc43c553db84ba00d4022815323f14f6613c84bd0ec21aaa9ebc15b020e162c09f53d58ad61cea08dc11b01160ef40c753d382361cea9e8c107024d4f3e10282288fef0d4409a47df80ba016402f821910421fdc3ef93cd824a001c05053cb80ba0164004800b27950dde1bb873aa79702849aa8126a79304240cc8126a78f4edc05253c580b2017c16980830472029491c8824a78713cc9e0c08b01694efe11d882310314ef641087f6a7770db40ff823aa773020c06080a3276f48e43f253b5824a4dc409e53b38106030a9d8d09d08a2423a9d7c10b02fe04f43fe8806a75b165424553ab8e6e0e0a9d4c26f04514e9e8f9936ea74b09c411353a386420e2c1a153a18bc6179c55951fd807e47f2006d1f900c21ffc43d813f001a11f29cfc0d5085d4e7659383e718cd4e6e18c8580a4a7494c332539981be0374849539782da0d541d45395810e03029c9c0eb01c23d7a7dbc033006e00d47db5391894a3af29c7c16d06c14e367598e5b0cda3b029c5c7cd11661a6a16ec28105b9465e2559196a71307fc10c5387856e089a9c2cddb0682392a9c1c3cf07be0f84521538185ce03cc189537f87ce0f541f18b1aa6fb11dc2c8537b8ef60ca41e486cf0e754de63d38b08a66f1dec99b537785120f1a0ddc09f03754d36197934ca6eb03dc05c5373824a4dc63f887faa6df1c3436b536d81de02e29b5c84106894da61f983290f0e1b141e453678a522e029b2c52919114d8e3d98d1aa6c3097c8fc535f8f4e1ee46bc535d8f4e34ca9adc7050e9a1e3a99dc32f083e4cec99e5359878e1b2c3c953578f4e31ca9aac7dd0fe94d4e19183cf07654d461e983e516514d3e039831aa69b106c9a5c28f07954d2626184e69013228c404534797b234ec10b8b4ea68b2c243d38aeea6871bc41fa8786a68309141c34c49989235ea993c79b264d4cfe1ca933498931e6c3d38d4c988331242948c40a67b107c3c9533b8d960f2a99cc6f10f0d4cde197873a8ccf) (q (ReplayFast.packedGroup 6 0x6640798df91b4e148ca5b850d19d1306e7148e2d00ee1b1c366865d01de02c46d3852308ea1434713866119b9158e37883f70dfe52cc5db8c1b0ac6500491884bd24f207bc9fcce2d0c6a38ba93cd401259e0fdca3f807d073e197c11484bd0d9e1bc4a4e927908524b049fc802124be528aa00c65b2596487ca4952798e6a12f425b85808ac7306c3b18577297e49e4a00807d24624a5c220949d0856158aa00cc1b280249e2a4ec7bb26f150063b2876302ea50043dd893d128201faa00c6cf00ce01bc13a94a72802115431d8e6ca4f31d8c3b286c70cb638d43dd87a715fe2c2493c8793293a01f413594bd2976386aa5fc7630eca1b3c32d81ef1c6a370c3dd87a7006649e470e843f04c63894a4e807d00ce01bc13594a71c3650040238e2d094e03b4a5e8e290cda2fa434c812311661f32a5ec65b0cba1654247549d9c6a1d943b181750d9e196c32f8229252e386416383790072386ca4e807f00a2284ca5dc66d1c51527632d92d5096a38a4713866d0cc2355a93cce350eca1d8c0ba82b504ea386418d9297085228a46b18a2d0cc201fc25a8e269837527ca4e491d8c7218ec75c491b8ea61034944823524f1246648d891d00fd245e48b891900fd2ede37f8bb7183552e6277935f896611d260dc7bb16092ede37f83f507ee07bc5db8c018f764d7a5dbc6c70f2652dc60d8bb70856073c1d08c010716387a60dc65b0cbe10ac21681cf0c3607841d0824f1bf2377c70f8e1b02f20db460d54b78d8e52d60ed8792a9671bc43c254b186da377aa41c03b290552b639b865b0cbe0e041c18427049152967258ddb067e3a0aa4fc06b00da07ea580c65b15f22c143418b0090e30184438846e94ff196c5408a7f0d0629f2a4bc4b301f613cc2a854738cb601a403386a48fb33b0c71a81970352229470b8ddb00ca46aa37fd4730dfe1f62a46d48d1b3a06946ec548d835206b46c054899d06113c73954859c76198473c54619c623a042278e70a5034a047188d9d034a064c6ec94611c254a069408d87032e06a46c294611b014a060d681a1036637e4a308dc2932b2bb43418aee92db52340b8806b03f52296761819729091bfe1fb86f12912229494086ff0576102c733845108aa39dca468e248f833af43908e728dff522445286f107ee1bfca4f92ce8dff2294a4483f70e6e196c3789497295a52944f2928d12da26543a586ff046a1f02a56d2810cb601d4954921f0eca527e940949f29571e9457754a5a92e5224452928107ee1b3c378949d294a529c2058e2508a639daa53c17500fe09d4a5654a5a502196c32f87630ece09e494982490816527c7298aed14ca08d454854a1846a394aa4fc40b1c115276a46929f0ecd4a06035806d03f64a02a4bc8a529120fdc39b865b0de252741878311243e1d8c94b928d292e4a7c940549d8d8e1b3c16391c105e5525e32d83112526487c3b25281925a102c94048a587ee1b3c32d865f0de25284a5588a5292e08a4163921f29392296a55949f294252243c683f507ee0f3436386cd0cb61974378842f294e078c30c861f072e229424792a90a460404a529292a957527ca5086f10f0a1e341fa86c70d9a196c32e8039295610bca5381e30c3e123c29180fb09ea02d400d9292a957527ca5086f10f0a1b1c36694ab01aa148ca57c0fb280152ae32d865d0c3e123aa4fd4a10f1a1cd432d865d091a527c31281e1295316b42ce549fa93e196ca50865d091a1bc43c283f70bee52a4a5594978d9e1bc4a4b830f295b09c416354ab8d8e1b3c32d865f04520b1c17184ff293b1d9494b949d0f4a27b2a54d49f29420fdc36386cf00720aec95694a9016a022417a94ab28fe01e43b28399252d52aea50807f235a525aa54c6c70d9e196c03a80ef0d4a0bd43b28379252d527e32d94a1294e527c965876293a703ec2a448a593c624b44b588a513a5529e1fa878d03c210bc39b865b0cbe525c1248382a93f1e3437887850b5a527aa52c9e5126225b44ea88a58e962292a50d28b07ee01f496788cd24624b5437887850d8e1b3439a87610b3a52840f18522a94702d416354a18f1a527e2fa8624a46312ec9184187830e060c8f3549d8cbe0de41cb8229293a0c4494987a513d1527636386cf058e0bd401c80ef2525526e13882289b9311546e4549982ae0964a0d54978ece1d9403a8277253e524aa4ace1f1c320cfc6e15493a91e524670f84511c39523e22984551cc13826a468e2508aa399c15d8d930326069470491a91b9d5236a3e93faa917073470e548987ea480e3d28c628fb30fd436387d918d21e4c32d8c610cbe1974215842d0c4618845ff824f16ea311c2498c51046a11ec72b47d987ee0f3436386550cb61bc43ec8aed15d629ec57a87450f261e142fa8adf080a0c8c3b9842b085a18845488a6515aa1d4c471855523111f66378920302f21b1c32d865f0cba1e143ec94890f2610ac216861b0c46188460b824f171a346424982351cad52262fa8d208fb3196c3ec8d491a42185430c8d0108f6336a3ecc65b0c36188c31087d8a40751cc1fb86c70cb6197c32e92030f2610ac21681db039e188c310824f1bf2124c6ff8e0d08a6380ca44817500f601e43528762a913196c1cf948704ea385c700866d0e3a350aa43c279073d480e37892030f09521670b8ec3035206b46ed8d9f2907) (ReplayFast.packedGroup 6 0x4ec09e817f02fa07d4a8880a30aaa49dc42e9222ab3b14242c3848aab371d642d45599a21e0dac88155978ebe1692acad1f9102a07d2a83c0fb2a0d564e0c881f4ab1b13cc23a53d382ea55a2166c4bd2b19047608e93d285870b0c36282ccab231374889539b8042007400a8027273555de010801d002a009c18c95770451563e09f880309014f5e8bd813a90db116c9eb886d08d956360b99542ab170664abe55898962123aac3c55d0e75561638d853cab0713dc05a558181ee4652abfc0e709ba028aabec085014548fe0a8923f027955ee13c807eaa3715642ec485190a22002170c14f05c2546aabcc08301b60302abbc32d0e7555d60ba91acaae712bc24545f18a7a1ec42f85571820e54d2ab7c08901de02d2ab6c4f301690dce1b9873aaad709cc8d1556984f20ea2ab3c08b0d5d559602493e4aac7005400e807eaac3004c00d807eaabf0d2c39d53cda4724f32aaec07300ea0dcc1a4839eaab712e407f8548aab3118423a555791ce230433953ad8972145c9d655558092116c96b5553869608a2a0ac2790d4d16ee386867a803f09cc01f80fb09e611d400f807f0b765052aa8c355258150460ab9410aa9f04742ac818eaa9b0d548d4554b811a023c36b55498efe17c2a8ac50d018148b616980be954f00cca8a4a7d954e48b453e447f88b619b423f55478bf61e22aa2c0ef2329550e01c80f700fd55061e7840911c554fe215842d048d54f61fb93dcaa77162c09e553982120cfc09246b385360292154c02b090a0922150c2a10d660aa2957c4b10cee4abaa9bc4b70d551f36023849d0cda1f349b8c82b04754d8601a8155008a12a49b0421d84a607fc10e486b8aae16b42c042e1a6e2049a002c86b23f2001423e409381260b8406b5535835246ee0fa91bb024d462e080918aaa67021c05f48e591ca3b440ca8ed88ac71bc42b18786aa27544c0d581951b0954c616282cb01f202d2a97c58b1bed430e86182e30702092aa96d52d1cca113c73a541781c6505aa96c44508923982a95c09123cd26564ca8aeaaa53384431b8e0ea90353dca4055218d9e5482a93c39529355496026804f2755548e06e8db6aa430b2c9d482c8aa3f11a42c04bc38cda2f0aa8ec14f2a37041c09d4be58e6e072c0e2838697c71a0c6544be18cb62f845f2868b17c55416a808eaf093e3af2930d50524c2392aa8cc3412711545e0af81571bad54568fc87f5024d544e70281931b215446071950f810a02829d4c65f2751543607680df1b6d542e2ff84749a17196c6868d0b1a0d54260b581fa9c13073417d4beb9c122faaa83c4f501694e3e1d0938f074d541612f82591c6d540e01b80351c81540625384a31d5148ae0ff922aa9ff53fc0d381951b8153fe6e681911c0953f607180eb1b314f363f893cca9f72adc3428ab4a9f300cc01b8dd0a9d753ac6c881a51b9953ae0d394eaa9ef006c03180b4a9eb2c0470b54f386ae526aa78cebd0c6e3b02a77c047008636aaa76c08901ad53ae0d58d80a9d353a473982551cbd53a613182591c9952f625794bca9cf375c31b8dd4a9cb389c0c88e0aa9bf38b40c88e0ea99b233c42c83b6a98701d403983a8a9670b4c6de54a580f601f41d454a39d76527e38f8e70a92305440ab8df31756375aa3ec13d24a2168a580cb010f6e528a704c68317e134e644f85a897ab46ac03294829757058c5d54113822607d25d5c10d0269158e2b1896d8de2473a2b1c3f70cb61bc42b18757296638244b68bd51756387c71a8d390d4e12f43ae8e2e9a73382437883f70ac652cc4b68bd5175638d413b949097571d5c32d865f293e51f40fd807b00f205940b582290d4e52b4a528e83071e2eaa5eac96d1c1252cc2b183f70de21a045ea8e1f293e51f494f94b697ab196c69c868507222f5269cc39117ad25b670494b30ac61d5c1fb865b0de225b4a618e351a72382437883f712da158c3ab94c31c6a52cca6f54c38cb609e4353807b07513826a59856307ee1bc4a6694e92986537c704549b8cbe526a704c65b13c61d5c1d087a1088235242158e08a987158ca5994cd29d253941fb865b29ce530c2bb94df17ae0e446c781a51b9553a632d8aed0d0a2baaa73c1e7250253740d68d9b0ebe363aa6ece810ebe3afaa66d4e529ba158c1fb86f129ce53443ab8275075201ec0ba86ff2999539e367865f058e526ca4454e5a9ba52cc2b182bb29c2538e22a8e72a9c3196ca6f8d399a721a446a154df8d0a1a2c69d54dd8ac61d5ca6dc65b0d41536601080b4a9af380c6fe833f1b8153563308e26a9a7054409e486d90da1ffaa68c4531d05533e02480451bdd53363ab8735296e4e5c2c054cb816a53260108134a98f1cd432d865d0b3a531628b848ca96f52dca61c7590eb639faa5bce830eba3b02a59c7b90ac5528e32d8aff0d0a2bda9fcd3f90c6e18c475f53f99d7618b475c5279923a4fe2863c65f04e608a260dc273058d2ede2aa85ca8dff497c8634563976e52cc37f83f70cbe1bc42b1807700ea01aca3e940104521d8c93c8c1b0aea52dca5d94bf2946530631d8ea8a97f18ec75e54bb8c763912a5bce351c32389ca51c7bb0cc22bda60dd27900d651f403b940103de38d43dd87a7183549e6035807501f604049544c1b8aee01aca3e8dc30cbe01d41148e1900ee1b1c3668e2d297a38a460d8d872552)))) (q (q (ReplayFast.packedGroup 6 0x4054251901f05364f2c3ef833b067e55a480744e9803e405424b9017093e406424a80fb2349117e19f812c859b125400f9015093e406424b9017234a007c80a849f203203fc07d8ff52b9a3ba2116c0ff03f5017e00f90150946407c250901b0ec2403c02f81fd88a63fd2049c0fb09ea4f0202fc01f202a127c80c80ff09424a7c80d401f80ba016424a805f202e126c24c901b2032007c7f585790aea3e3c80e8109033a049c3fa87dd03fa08b404995cb1ea5024e02f9017093240640fe809301fe125402c801f1fd6126c80d85791f1e01740848575203a067409387f50fba08b42a485090fc61fba116c4d709e6562c774409380ba007c7f5805f202e126c80d85791f1e04242ba901d033a049c3f8881100b2024c7fa408d8ca2023200fc1fd003d082e35e86cb058907f602f90170932406424d864520350636080831c803f017c80b849d203e126480c849b203615e42b585751f1e407400f8fff031a01d413c826d04ee403c8019009067e07fc0fe93c31dd107f60d99576831b017c80b849b2036127480f818d0ec2403c21d8453202607047fa418d892a017c80b849d0d56407a00fc05f202e127480f84992032126c80d8495003e09cc77481b32a6e125424d901b0932406424e901f04e6017402c8deb1bd21d8439d900f040a4f3c113833b052e04b43fa87dd0152114426b94052011024e31981f4811b03fc94f405f811a117c2d7808d092a024c02f8ee901f613cc2a5405f892a024c8e18677200619ac02f81fd0046117c04684f10a3208b47ff8deb1bd213a416686d709ae0a1c146867520120a6c9e28f5301ea035a049c5170119017e24a845f011a13c428c8deb1bd2017c77480fb2a9655b202fc49508be0234278851904163fac1168fff007e016402f8deb1bd2021427486d7059a135c277901d0342024c0518f8f0fb61f5c41392410a2e470c3358677200607fc11c82cf0a4e40240c682d11ea6078c809452788be014401f86750516044401642cd811a145c166451584ee462a166c495011a08b47ff91c30a9619ac33b82cc89d302341168fff092a13a428a92b10a964abc33582cd820203fc07a90030a8e40247fa8f5303fe189c14d85272789082e046845f00a200fc24a8deb1bd20b347c7810f0af2406c254901f0a3213c49d68573041600b49e4c099012e1b5a105c45f092a023480d84a9203e13c428c8deb1bd2008c39d820b0dae14542eb84d4a75b125422f808d1bd237ac2bc901b0952407c2788519021e014401f84e90dae025c016820b0b2b15cc39d42cd859a407c254901b08be4eb404642cd82420b342ca4675820209dc18b45958b2a37ac24a845f011a14646f484f10dae00fc0288097005a0a4c105954f0e751656046845f092a13a428a809925ca575426a85570baa15fa28cc6750a321232049c1b300a2017402c93c90fea1f74ad380a91ea60a6c07a851b01264022166cdeb1bd20472046c45f092a11d422f84952032129480d84a7203e08b47ff8051007e017402c8deb1bd24f642ba84f9203a15e49ea8f8f011a00840828595059a3fd431895348b2b3e3c02e805f00ea09b413c9003201e0cfc09487f5103e56920c6c05900be125416980870472030c3358509091902360288595011a06329ecd019094a406c2ba93d8aba30cac01653d9845a40747749019094a406c7ff803f0af23e3c0d993d88b2b16549b7557785361f7a9ecc4d7094e407c252901b00ba016424a93d9201e0cfc09687f50fba569c0548f53053640240798277234616fc355422d88be014401f84951bd637a4ae9822d20321294253901b203e11d413993d50aea0814abb93f32832089c8f486f30dad16be80f84a9275a406a116c5172ba2125497291c3045a117c2788051007e37ac6f484e90b5e407c254901b0b564f54102802d065a4fac9e745af88be014401f82730cea1b5c1019577005908b624a845f09e2574c6f58de90a2e4b948e1822d05160b24080826f2ac216bc80d84a92ba2407c27486750dad08b6116849525ca155c22f95d1275a13bc2bf422d892a4b942ab8deb1bd215e480d873b09520d44116901eabab117c9d655d388be1254ae9958d2031574e22f8051007e12546f58de9094a129c80d901f08ea09ccabb93d5040a089c057802ca79306cc9e481271fd6041404b802caba31254ae7c45f08e9149eae6808300ba016426b81f5101e204492092390182028428485272032573c05f82ff2011573e24a81010a9557360d281ad1f1e40742bb901b094215ec80a55cb8a3e03d42a4522f82ca48ba97cc77b25f15726389842d0f25571e195832d23e5138e26084e2a80712b424653d7a72a042c9eb42f980ee500a178c2f90d960bc2ae2d1b92b871b143c555b7ab6e13f2ae0d1e708be1cec19a802ca57f0cbc95f55bf81ee56f60459194ab7702bcadcc28b013556de379919509f540fe23d8683207d56d60e185d8a1ab085c86a55b388f61a1481f42e1820e0b829e8c14f27a156c68fc889f0b4d2f2e3af833f179556be14b822a90a30e4c428813aab5b122c2dd848eab4f020cad355ab8c9207eaad4c07900ea07eaad3c0db014556969c482972329568e0ff8236ab43007400a816f097201faacfc1130145488e257807e900b021ca8a417d8326021401880eb02a201143df91f90f961fe440288152472) (ReplayFast.packedGroup 6 0x4e722b2d2050aca1762b41c26704915a063db8d4eacff153490a567d8f42353ab3dc41116e959e6067809aacef0f541e78bdcaceb1e843d68d54ace7102c2048b9aace309a4189566f87aa0f445a956598f5a35329f1c07727c558e60bc91688acf59641e545658aca159cb1c86d6962b0c241818b14a3f70fd48fd5373820e053c9b9561da7925872b36c1b11dd9163e09b858eacd75824b34c833115919e63858678a6571bc42b1932aaccf188c5c356658c462f12b31c063005959862658502acbf196438084c5119d5976197841d2b160614946818123cd596e13e82ff2c1159661448402ac17582c1db46738b2219cc09b822f070d595e1ca8768acab0f2c1e396538652100a885d6352215594692395a6ac9f0664785564d851e10841e3564b96b21a0c5ae564986a60ff2b23c709119d591602780510cfd590e36a82c6ac8308dc414c8290ffd58fe13e9608ac6b58d488f563da48607d2acfc08501c6064cacf563b886e113c85c5373a6e604eaab4c3312ad149f6014802b24f958e6148828d0059138e29584e2a3131dcc19292770eaa4622b1bc1792c6558d621c9096ac67102414083b4ac632314479562f87a609fcb0483d3013e4bf421e81b8ac5b101c988562b8cb21c04467455f8abe1ceab14c3330059589e35c83b4ac4b022c0c75623a55e0bd4b10c37905ed587e075923eac3b04740c7561b84d60bc2b0cc22f237d54e61959538ac2f1c2c33d56158f9e5082a9cc2872a71584e36186d50595083614682410419584601e80390585294e1e983d114a5583e29f84c70a05583622484332171582e39588ceac13027c37682a4ac0f01e40398312ac0b3f1482381991e35580e7eb8f33034a42b2b00c6ed119d57fe13a8312abfb06c40d990acabf70a2419483f107914bde1f892f6abf313142e855f780ea01cc1d355f59aee57ce6b086851ad913e63488d7089d713ac27c86d6a697108c9a555f1a0ae428c0c98f2aabdf069c0d58ee48b9f130c2e755edaa9602d2af5d53101160b2aaf4c2770635579e07c80b8ab871af436484fca57f09d41d352a1ab860f22827c3e507c22c7a7e4cfc9209e06a4950441b88364afaaeed5dd211955b6210956cabcb40b40cf8efeabbb3c640c99044a543413c0ce902ca5234a8494881a9035a3b6a827cf95032e3e927e4d0971f92064482755d1abba57445b150d587be4352af1c26b049156968d882f305f609bcad255e18d0635d2aefc2770639577618482ff1745576e3458d5cabb302640458502abaf0b24ab782f0abab0b24ab7932caba710dc88a55d186062c62ae6c09f2a75572e37082a4ab8b0e9c1af55bb85f65696079831cab272314339558b865e10741e551ef851e47baabbc4c30d76233c90688a911f155c642c885b1062202c15284550371237e04580b691a3234446f52ef850e4bbaab6c28f237120de3818303106d55a6146823f0419556e01e806f007601b48cc8362aaaf00ac2329510aa73088410645438a8a150a41bc235106e54e2a66c773299955561ef82ff04fa4aaaaa9d33d0d964692aa7c38b081a44c28fdc28923f54f7e8b593df2a8b12c4245553b860209f453682a4aa731a0c94445198eb21462a9bc6592aad54d632d873aa74f196c9d3400d808a00320c5c77b031546ee0ab91baaa430544ab85519892e5552428c15310a11f3612c87cc800b0124002544b8ad6512a95bc051256d21f6261887ca47f042c91f486d893621b20bec10b02f948b6043922caa2b0544ac953c781b64f1aa0dc15128354c3e2f3930ea5531afc95455118e164b7a09fc155027d07f625481fc88bf056422f522f809a48baa76c1592a71201607088048d670394359549181c2545223fc4a308fd52060aa953aa8e3094ca8c543982be5242a17c0392901504e0ab9412a773036c9dc542384b2508aa12c25d285d1aa613c86a8a743177c9d053278f624c9a447c0f9111d4f661f995c4a7971334add539b82624e6a9e2c2712aa54f0e328955aa713094c9c453b38d7e54829d6c1932a214e661ca93e091e71c04479539381b64eca9c3c26f270d4b960709398a56303b49c948dd829e2372171c26905c522de13a88b6a55f0224aa2524984ce50e2922c0ef29d9485e25592e4a38b08048e251c38956470a8d8c03d236146fe38a80d505f5469620f91faa3170cb4ae8501f88561e4a80bc85d076d40562a6878e9fff09d490b488f84de0adc18e469b84de089233ac4bb0b5f09dc3554573894a03b43df452781f602e2237c4a30cc202d48ca84d7052e11bca12821a8a33128438d86350d364924447889e827f162c085813e801b003400280010ffe04fa278c04502aa1f3a277c07d00ee0c7210dc2590cc207fc10d42ef85220bbc04a44e98e2a148a244c10902b6067409342cd82c21f3a0fec1610ebe16a202fc0f92b79007e00f9015093e4064250901b0c8a007c80a8497202e128480d805f092a07f47c7816f248907f602f801f202a125c80b80510942406c251901f093e406424a8deb1bd20b3401e827303fa17148d1918b0aae03fc8048ff5089e403caaf94c283fb007c80a84a1203605d40b981fd201d0b3602f801f202a128c80f84951ffe0b3403c86aa859b017c00f90150942406c24b90170946407c24f9019092a1714166900928e212248df42cd89d23ba4166805f003e)) (q (ReplayFast.packedGroup 6 0xf2a1dfc3bf23e2477a1dfd1df0d360efc1f99716877f0efc5ed89f126760e824f8c3bf13e24cec61049f1884a46945a88b9705fe27c41c5831522091a6e5cb93d9234a2d4417f83bf13e247dc610869b084a0f1488783292c0e47fcaa78bda8d370efc8fb8c21284e4f648d28b5105fe4bd45ed83a10716440c34d90d7042e34f297ad2f52dd54f668d28b51077e0f7c1f38bdb26d2354297ac3bf26d1230e2618808877f230cb8d8d53084a58c46a88af12e36354c4f891a516a2352c18492f50bb617949ec8c9925060ef41df9647062a5c747e281a90366423cadf8f1aae3b2f6c8d48bab220a0e041c58c20ac8f1c4c0e181d905ee017c35191ab25214bd68d28b512c6235446a5830915e227c497a964727b2447c02f86a32356070c9485647ac6217fc6a852f5a34a2d44b8d8d531a960c2457889f11932237c04f8f1b23e20c5241ac27d05fe20d24f8c9f123bf5c6c6a948098bca1734404916c9a8b1c048ef49f193e247c45cb49f18822354c2068c210c46335c4f7861b1a3a4f14202862119fa46945a88d4b0dc21dc4197827d266e27c445496470cb248446a249f18aaa13144f889ef0ba205dc97a571984da0e128d2cd3d234a0fd46a886e32e322f6c578971d1a3a179c8e588f711465c7c3108cfd2d025c863118cd6ae3f46941fa96eaae3b46941fa861b2dd55c6e3d28d4aa34b469499c96eaa34b0a248d28c212e363264b8c8bdb07420e2c57883e10c46335c2a38d4b0a5644d2b8dd2832e2d5c66b459717ac623542a28c08b0059230e0c48d1c83170fc40c547d38e0e10443c7455f8ef2157a1d8c3b10fa6101c61047d3885210245cb43a38e0211ec32c87d30746230c441945111e55c562148c20ae275b0455683e918ed5c4601e803b06bd5716037803d007601b4ae2418b86525a240c5570fa42235b2ad9c7012b654efe0ff93bf27115c36023922a8317062cafd570b89621232b81c6572e055c26afd81db25ed062e0c592f6ae0f1b5427e567181e60b94b38570588564842b81c6e7233d5c062928652adff445c7c082d321f15bf632185d88ce71c0423d87510ce5185e68e861719ad453614096468e53453486c47058ede1c1426088cf10b2241c39483b0912b04dc11788950b2158c63d88d4aa3d71a0c47950158f6235421e0d6311151062e1e0818b2bd608848f548d9a02a2362468c65711a1359634586831ac95bee2dc8766adf312bc24756f181fa0c72abdd35527a131b625d957a98d71794b7c4c6198d631843d28c6c98c35bc43088c60adf31bb404f887cadef179cb4056f5a7e65bce2ba8506ade31eec63540278046009c0c753fd81aa148a915c2532455209e3fe882727f95bbe04180beaddb011c8fc56ebada635443cd8d52add312d401f804b01e63ffaa8ac2bb00bd490e06e9515248654cab73c4c30dda027c272849f0e914bfe0ad810925fd5b9605b80b911be579c9ba802100e604d47e456e381f20c72b3cc28f2cf121fe04f86ed10fd5b863d696c6adbf0fcc3c456dd816e237c14a83c8ad9300840398134ad03155490a547980f607ea9b6c8a30b994d260bc85e128f11d262f2934886e30dc43d087b92d010dc63d087ad2d8e1edc1c784070f420c943a4925f239e551cb6696c90d7a1b1437883cd16c609fc93b809f10b2215c41888472cb658241b88ba305fa115411782f505e64db40eb81cb2db605e477656db8c0a34cab6cc3d307a22952b6bc5850ab611d2b6ac107154d5b4e3dc9674acbb1dd4a1e565b87ca596aafec1a52bf9294e1ea8a52a45b037c916532b8eea4caa9e2c6cf2cb9199e3738666840b08149e2542d808e50b2ae0c0512b815b460ab8aa6ad9f1a146b15593864a564c84056cd8f6e2c22b65c7b71a65152625c8548ad931edc658543b850250eab63c7b71af5152e03d854aad8b01cc2a4454b80e6152a9dac10727695b0e14083b0ad7f5afc5a356c187a60f5458756bfad162f42b5ec6c30f154c461e99310850f0a1c12356bb87a60f3c5424e09839e3822b5cc7052c0151f60aa947c8a6314c428756b18afa15fc23996b0ad6f15fc2c185b708e95ad6364850498ff14bc2998c7e977314cc5dc56a58eea5a92b59c4b50b0559feb3f968ead6304cc03f56af8e2a4cb235ad20d1216216c3e285550f1e1ad42e852ffa5fe04a2b56c68b11e54c460bc9310ad572d1c0bc8a50a5db05e42e7c5e50b9d0e96976885a857301d403983a485570aac15c86d6854b1f2415256a982c6052ab53c3eb04fa0c04b0455cb85020f6c04f830107621f24ae556a58e2a4caab51d18511c5482e1d8920b0ed95a8613a91b28df31be43828cd4a6d7013402581e491f74dac47d5593846a215c4238370819b01d406692c4912b564c44a569f85e209b4962569d8976152298cc7570f524c62b00c4c12c015a6e1f991b90d8a5152b4cc6e70fa95a5e9e4818eac170f6c13f86e12c1520be36d83010cce20bc9555695914e1722b49c6d505ed5a4605d82faad1f1c143c75647898a591ab46c6cb05912f0636d88ce97772f045dd5629866258a2b45c6f107ee1e1a5e0cbd90a562f02047c0b711be023c2ec531d84fa0bfc98e567d8f6e59f247fc8ff10595a2601e803b06c15a1e2129210906b1964381823510695a1658a8b4f05fe2e52b3bd67717660f8c633566f87d20f4c633539dacde) (q (ReplayFast.packedGroup 6 0xe0a405c1b9079f196c1a1c7670d4106e68b28d630cb635bc8fa81b9234a2fd20dcd1f5079e0bf41c491651ac60cec1a18b630ac64ecc6bd80f9161206e474a85ed0bce5b6c6a741b99612358c2b18d7b0dc60cec9d9809d29360c8c3a2838922ca1b3c35f85db0eda23ec47e81211016498c0bb95eb037217e40f78d4ea4c72c248b286cd0e6a53fc7028e2102f24fecb7e8d32a3eb0f3c17e838922ca0eac6b191e1072a2fd48fa834386461d1413f82172556210c1a152239c92198475652198e6a47fe25a857ea3f7001ca0951e1916e09d46b1865b1ade1a8440493970d0a376c8ef8d9f0ac60c7407e8e35034a2c221e7c3ab1ac6196c6b783cf23f61a84404868523c147ee1e783ab072a0fe41d591e2a3c3358c8f0949b17ea392c10b91f596c6478e2b183fca3c339cc36386cf072a0d4c72591df0ac62d8cae8829b2c46367a8efc8090f5a35ea1e7d1651ac6196c6b783cf234b0e5440486850d423a628b2c3d107aa45921e7cd630d9e1afca4d8bf5058a0f3c9318b62a2cb2d8c2b18d7aa1af1d9c867c4bd243d4056a5b88089fe30454a954d798cb61a841368d709aef12f43524d71a59a1a926b5d4b31cbd357e3d88b089aa712e42a74d519a5e2d3a6a5c7bb16a920be13e882e9a8b12ec1da4d1d9a3a18ec31c91648f571eac40487af1aca35c23d5c7ab0f6a57ca697c7b90f76202268ed0cf0c6a432a686c5570b564b1a67ecbf717ce1a145f74ce599ca5b1c6be4ce58f621eb43834c3398664c646729674986730cc1d74ce58f6a35ea656cc6f0c4e32b43d096e0995b32b43d88706995b35f43d2870698df5bac3d396d318671ecc6be4295852a0614ac54c0181fa57fa5cfc4b9243126c6256807e8f8f1f1c9e289b0936f358c3dd8d40936b35543dd8d7a8acf1eec5fa43c58ace0f124d9c7b1145126c62ab93368f8f10743e391f504d618844d8832f00da0ea4b4483f3136628cc3d68a3893671e843cd8a2e936300ec01f886a935b0c6c16349ab85fe0c244b948fb91f61db24d3c5ad0ec5268e1aa839e918f58a439d467d8cfa26ac3dd89b08cfb19f44d38603118d19f65cf89a30b5616e44d98051009e019c034859f134a15544db89b5239e26b435586bd2b6619f463049b78aaa1e544db8bf118c256cc4d64bf18e1659125cfc60d118f26dc2dc89b30f3a26c2460c70f048a118c99548978aaa230446391ed112e5a04315858c96bf00f4ab54b058e9e103c93849c98f4220224e3c9c9138e00b2578c7ad1011235e028922290971c2419284070eaa08d43a588c1119245d43e1884b2102478c8f048338c6a4562404c7071802108c30d8d2e8d630f6c97d44238e0e300458288330d622e7c2148c33084631bc0bc832526224c3c42d8d770f8a32b2211c6b1173e108c46b46b18e0e2fc43588c6f26862d7c4048b050e0e1784b2d882d11462bc2656c707160a178465646b18e0e2c142f0817907a658cc42d86b10f8a35dc656c5cd09862022419c405242235ac4198cad173d20ce4198c6f080a235e9088d6b0c42343414787130e0e2c142f0862319ca1c0423d88d7172e08bcb484cad960a1c1c2f087030c4633943108d0d08f6235c16c8b969933530c9fd48d7898a235c927874a97e31ecc6bb4af18c42188c686968119c920ce2048407173e10a4619478d8e060b6a383c3af160a1aee35d8c6f0c0a34bc0bc8af10f3635dc3c6885b0f8a185c3834809a4be32b23c6c40b26a64bf45f8968b16bd1aee35d841d0f1a35e44048b5f23f63262404c809173e1e346bc84110c0a34bc3078ce5098a1dc43058d0d26b6241cb818d5e90131aec9a6878d1af21e6c6bb860f19ca1aec0bb8b05083a1e346bc86051a5e20cc3e28909098a47ec5af860b1a1a4d6c220925f101232b2419c6051a5e13142e885550e0f182c68646bb95e21aec64c46e58d6e582235dc6bb08422c1461986051a5e5a6c5f883a1081e0e2c92f85fb195a179489f46bb95e21e6c6bb8b9f0e0e17ec5cf8d5f25c632b435d8cfd16bd1aee37286051a5e130c32b877104fa1aec419965b16090fbe37583ef0ed933f637883f50f1532663cd8d7698cb0dfc0e983828f1b1e345784c219fe211447f94bdb845e2f06462874a972f1314b4092870a252d460d28f2c95e318446bc49f18aaa57e21d7cd4b075e51d23eac4ad091d0ebe1d794768e971d446a2472b8176144a35ac7532b250ebe1d791de8d371d2c93a461788161d342aa83d302f2174435a9626877f195c5e043af875e1314b9043af875e188467e43af875e1f141df8c650aaa1a6c2e843b58cb61a9a1d8d21104910ebeb8b8d4b28ea216c1df8c65075e2f6caa08b972e2a216c1df8c65080e435c57843af875e216c1df8c652d162d4413f83d107610ebe1df8c65075e0f4c57843af877e31941da83af0c2e1cac6a587730faa354c3118cd70c361bec4f88d1c8fab0ed41df840b18c9185e1df8c6506462f6c6a586e10dba2d44b458d50876b0efc632832518425c6c6a98d4b10b610a45cb8281076a40546a583bf18ca0c946108429172e1bf4140832317b61cac3b9968b16a21b843ea861719324a742fb8af102f2347230bc4c30982185a86bd31128ed34f632b877304fe5a624f8c4c50fa9118e33f867b08c6551234dc17915e10b6e2099081046a49b416d433584e6089a149c3350526) (ReplayFast.packedGroup 6 0x4e469c884a9094e3ae29c8d3911d814e3e24e849b1d814dfe32e94b8a5f73af43368e58a59b386c3368e34a55b128c2548eaaa557390410e8e54934705b44d151e18cb6197ca344d4b8cb619742478613091926d675386611c85202e4cf8a21046a25f22e1d2970741033639a865f019a526c1ab8271044e158c61992552e35170613a818c819b08cc40580cd04ea26d46a585c11d324aac8f045c19ac628b4514865b1ade06e432f824b0d9a1cdc39886bf1c6e1a1433688090ec6170c2e085b1020203e4a2f92b72a9e32c26a5c9b51a9e358c06682331a5e1d8c0ba91bd293a26de0f792d4936b033413a82330d9a1afc32d92ad0f621eec4db89b51a92158c3c38683063a352c45b945f1b3e2bd404f8c9ca55b527c955c2332a55033611981b90e6a1afc0668763074230cc3c383550b0103369bf8233259a574422a81b9255628a46b192d5019a35ec3239326819b05d436786c7255a1cd439b87310d7e196c3c387850c9a4fec03a80f701e203340e081c713464ad2955c6bf0e421eec955830925f61e143258b54a59b1afc73995db1ac626dc96687b10e361d8c6b48e6d0c961e129bfc2330ac630cc3b1937f1ce6576ca968d62a6ff158c6198233255635ec2dc9326a5ab535471a52ab88aa1ec4390871d136a3af43288e34901708cc0dc86cf0e6e1afc1e6878710160d841d0929704ea0b1495583c307920704225844d1c3933960c08ce49017202c033803b0d7e0f343c386cf0e6e5c4c1e4810f19cb06148f34c3399ca189c61952ab879a4dfc955480b8d7e0f343c3880b079a1b3c39b97130792043c0c29646901706e41e686bf0f0e202ca0491b314760fa44a5480b846606e41e68737271e1d8c35f87870d9a1b3cb8983c90aee13f494595eb236625841f38a3a846706e432d82792dfa1d84119947328fe4b2c9ec91fd00e212ec96a839f101651541ab86bf0f0e0cec32d81b90cbe092c39a94a11ca23a34745857d273617e48f3808129b259d4a3a8cb0a9b338f436786bf017255bc14b82c51b624e2418d80e10a1a206416792410185528636787372736479cb89818507915156b7e827928fe51cc9ec91fd04664a2639a9254a4b31ec41f48b08901709e40dc947f073e51cc9ec91fd04665bf439a835524a91f0e96085f929b1198e6b1880b17e91956734858988aa389a119c65b259612ec24a970b13f24f6413c947f234627f48fe8d4f251206e46128d411a9227ec4fb87c32dfa1d843ab865f04961b1c36786550d7e0e7c92c833516aa0c7418482f51cd239ac7268e6d1c7239bc0e5866304661ec470e89b502be03aca2a95b118d216248c45259ae164962944c1b92e161f0c32d865f04f2092c36386cf05e60bec079831d24b3158c8e4d3271aa9246e07e93fa8f871f0ca5048c983721b3c39b865f0cba25ec5b9897d080e2de48e483ca8f87196c0dc865f04f2092c3408405085e5c2c0dc86bf0cb635245cd8c2512361c0c944823528aa23246aa8af50f860fa492c8e5107e22d52a50c65b0372197c13c824b2e1635245cd8c25081a5282b85d6fd0ec2196cb8e970b24f15c7632d92cb00ee4feab8dd32713695c5e32d92caae2b196cb85c4bb2595246e5ef8d491736246c61256fd8cb609e40dc86a700f60e9ab75c4bd2db5474e8e996e1834a064c6e056db84ee0ed2b69c65f24c552b69fd81fb02ca01e4a5656c79c8a362426e8e40ad33365426f8ea8acc7196c13c9662ad23515c23a56759b223a2426e8e8cacc712dc353564b9b0e387414d8e18ac8f197c32e806b2cc559161138353059158c67008e03089e37e2b13cdfd1c020a6c6c256239c32387c19e8e20abc31134af051d3a3a6370aaffc26911a54aae5b38bf918ee0f449558e3cabf339c4724829b1b3957ce7308e3b0536363aaf0c4531ce9576e71c86611cd156fe75a86311d61166632d865d0b32123a71bce370cc23952ac9c5f908e9551639b865b0cbe0e0417193aaa9ab535470c54a3abc235a2955cd69042e2d9a8b2c7510ce134b66a485df1a5906e60dc91652556196ca5186a128fe1d849ec8395259612ec25884b72a8955ae22a8e6caa8b1cd435f91cf0afa16042fc8bab026a167401080b50f6232dc68a95452a9e162c7558eb909ba366aaa7ceb11d4e13746cb55459b0637c426e8decaa5b1ec46b454a3a556528ca95c5b90ec552ce077807ea9474aaca4fc6270d7e473c67252fb9d7a39b418492faa8ef527c76152ab83721eec8b2865b25561a84a93839527b209e40dc8d4117be1ec44da85631a960c7418482171c714aae8b281b90cb64aac6a08d490d061ec43db89b5075e158c1ca95271a962f7c10b8e4aa5571eec0dc51658e6e196c95586a122ca1d9aa3ac7b1196d509e13688d2a7b3196c995c07700ea1a9298cc65b0cba5c2a955c1b925561d9497a8e8325fa0c5421d84271d494bd632d92f4a5fb3a0c2288e72a5f7196cb2552f5a59a1a443418d72a59b196c96652758eca49d2966d5db1acd4aae3b28563037249d63dd8ce4a4e354b47108e1f08863872936c65f056a498e1378226a3eb1b1c3678427295a071417b51dfa9463b0a405c21716c506e651481b9278a31ca0dcc1b9101646966b1865b1ade1afc3b288090d0a52dc74191df0f0a114c6978e350c9a353a405c1b90e6e202c8b2c4bd280235e41bfc37f038e))))) (q (q (q (ReplayFast.packedGroup 6 0x224a3246758eae19d4538c75b1d5d287e04480b2846715dc1194a0fa4da5b4c7448297035602824cfd2b71d4d267612b836d046d257e17d88fb05ed23262078b6c907b196c32f82cf05b2093c72a475381ba03a46d6466f8d0a1a0c40443678e3a2022186c6c70d9e06e6025804f05f50336337830d081a0334186840511910336066830d080a06e436386cf06ce1d4c179436794e20336337830d019a101c4ce40cd8ac60c3420280cd0e6e197cb4d822b06ce257c41e880a933b0c3421d866f061a101406681b90d8e1b3c2068441087e2de470f8e6111f60bec72781c512c30dbc6f343678cde0c34206836692bf1b3c39b830d080a0f2c33780cd133a52e44b0895f19c92676507880a8cdf2674538830d080a1b1c36781b9133a23ec3378b7305f630b406687370ac62c94b698a1f1c76085c2208baf1c3e0d7c54d92af02d6267c6c74a1f88760c324cfc09f237a4b8c604499d861a101406681b90d8e1b3c3378b7305e6287c3b2945525f919be0dc899d133e0c3420286cf0e6e301467283ca861b033435f8b19292619bc3c2940716060c343b393d9253d0c3633781b9061a501c61287b9187119be0dc830d0cde30ea58cc30d03721afc3378c3b0ac61e1467e8b0383720c3432d8c31185a03343b28c390d0a52dc74187b908a630943268e348cdf06e418680cd0f661eb461296fb18710c36186866f14e30334619898d8cb6435c3b248fb8cb6197c134824a9017202c02788fa8dff1bfc70f48fb8d8e1b3c210921d101520f6b88898c9017339439b91ee861b1b3c363830d0cde48f40dc8753943e03343b28c328dbb00ec32f865d0122043c01643b98dba1b8c6b1430d861a196c32f81b9049e0ee43a984511cce39340e3836d1bc91d4e066949287730334ae88e6086cf2c645ce80cd0cbe08aca5c8b6a861b1d4c1b3866f174e2e7437187410cb6197c0dc824f10160f34066829707e229c45b58321071639dc7308e4f0772095470188fb0f62387c0e58daf01be48b441e830c91f7065c0c888fa8ea706e4066842f1cee1144733466f901606e42b18b0307e619bc21795d1062a399a337c66f019a06e43a98b2f143e1d92597c0cd0d8e1b3c5ae47538ac6033467e87648cdf2cbc4058b0307e6158c1b386c70d9a196c3509455071e3a945d28d6718ea2d946b988090dce49dc3a986f70612216473988c511760b9c33787231b7a11dc28685250a4633b25aecbef05e52cbe4058b03019a39dc59783f3037210bc06681b917ce287c5ae4be7819a3a0c6ae91a496bb158c36386cf0cb6197c19a86a1259e487c7424b2f87e606e42178563019a1b1c367865b16ba2d64597837116ca2d8c3418e83143e2f9c90f8befa9420bd25f3c0cd259d2c0e2b180cd0cbe08ac5818e3b06ce2f9c5f78e771cea202a742d5f3255e0bd273ac56308420fe26aec76525e92fbe5ce821716312f9e5818563019a2f9c58f865b17de2fd434183091d06398467ed3d92bbd2c0e0668b0307160e3c5fb86bf0f0a1d9c22884531cce38940b9927a96070d9c67e838b160533f6405856307f132ae0d28d88943f196c32f826d0495202e4058a1f1d092c0e2108b6a943f287c6f480cd1cea071c2298e20943f287c0668e7503721cdc32d865f06da3944125919304da0d6c74c876519f9287e066838b1ce9202e4058a1f0ac6413c54383df14a9287e50f8bf907c22c3a50fc3e907c62a1a4becde31bee19b46f7480b8372196c066873706b6464c1b386c70d9e197c405806900ce012c4be822705ea158c90f92751459202e39b83670d9e202c1e48a1f07aa1ec46394a1f8e6e1b3c1b3880b079206e432d80cd06b6464c3638a1f16f231dc2b196d324e20bd4510c1cb05e5202e92c880b143f5b642b196c09017033439b9711101633945bc480b819a1cdcb88835d021e479c04881b90cb60d6c8c986c70d9e0bd417d96d30ac6108463b46ffa962386a1b3c1b90cb6197c167824f101610bc7298235293e0d9c74283d507a235d42b18b5c86cf196c32f81b9059e093c405842f1ca608d40668e77293e0d9c1e696c310b220c437f8d750ac62d74581965b24be32aa37fc65b0372197c167824f101610bc72980cd1cee0e3c37f82351442527a405c0cd0d9e1cdc32d920b10160f241e68a1f046a357458194d90ac60aecafd8d7517de1d0437183210716380c6c781a1033223eaa6cd20b059e0c52a5cc38b042e38ea50fc7370d9e202c16783cb0cb6197c0dc824f019a393c0e784531c35202e32d865f03720b3c12780cd1016393c72983b9038239442228e1a90170b3c0dc865b101608d450f8ce4a4170b3c0dc865b2416202c11a8a1f19ca03343678737079652e4730836d1bca071ca4954b98e6e1b3c1e5865b046a033416982ff16ba57ec5f7838b1b5e52860e59492a417196c32f81b9059e093c726865b0cbe06e4167824f019a11447274d2da906018cade4a218cb6287c6ae8a2105020c9432f865d0e821b8c90585db1a5a461c9024d2d819a196cb7d8d2ca93f318411a8b788dff35cc61c8235174908ce31c8eaa819b08cc37f80cd2a5630caa4ec07b00fa0e7aa03c6bf239d1bfeb8d80cd819a1bfc06681b9046601ec03e84b5280d51d697d8eb0a59b4b3471454738a12470aa2ad2f50cb62024b678d6ea73709d436687350d7e140c2bf80f92365) (ReplayFast.packedGroup 6 0xa5c10c833b17ca0e7a1bdcea90cbe03b407080e71cd236cc6ca8a1f270e2c0c7448e41052e51c20e9c3071d5209ac46981d301da038473482e51b650c1e24a868683a7074c8f0837d1bda053c1bc8e9b067a00cc8fc87ff0b4e19d20e9c26b11a60b3c32f81d30ffe1fa41838e6905ca36ccb7780c51b2a142428693871d4e390498c825f1d5d0c1e8f083791d36096c72091c106a610cc744400f8ff6003c0e9c39323c1003e09080331caa011c1bd83071bda053c0e986990f96003c75480e7109a3652007c00f059e39541838ded029e074c01980470d321f2c06c810706fe20a46ca80e527ee39a21bfc7fb097212b441e8eaa801f39541838ded029e074c01980470d321f2c1bd812106fe3654426800f1d51213639b865f01da03840758e691b66389c13a9387143e05c48cc400f86fe365418386991bda39544128875105212e425684bb1d563a9c757858b284619b4007848090530c1c6f687fb020e1cdc398865b10523aaca6392b7107b5204753482982421cd432294af0b051a6632d865d092a1a1c34c87e51d5e1274a628ea68fcb09e43b08d448d33125439b87310cb63aac24d94c7133d1a1e32d86991d510dfe3f2837f0d5236ca1bfc37f03c63a6a1bfce55060e37b43fd836f2a390c1e3438e9b060e36541bf8b18860f0c1c734827502ce0dec09087370cbe4e1c45b919886ff1f941bf86a981b65bba183c6871d360c1c07486a8860f395412a86871d36011c019830710521f2a183c65b092a2674183482982ae1aa60e38e2686ff1a1c74d8e5506fe39a41698b188d331294a8286a91d551a1e1bf8675887e39a21bfc27502ce0dec72a8047119600cc1d386751d520dfc3438eab02b612940e987ca8d0f3aa43ab94bd0ec23a9c75795050cda096438d86988ceb059c13a83a72e2a502408087632ac6165c0a5437f81d6038471381c51b650dee72a837f06f6055c0e48e2686f70dec74d8365104a00cc32f81d30cea3abc4ce8343107a07fc720803d293609c4113835325ee3a244148db301be036c3434829809a196c32e8ff11c160eb4630866d1d4e14842cd84928ceb19d41bd8e9b02ce01341b28047104a20a472081ff107b50c40ef8db2905309e432f803d2a4e01fc6a284951d521f2c07380ed0d0f36549c38e6883a7197c129825504b239047348eaf24da4e1cb8a81d31b2919d632d80770cea0964183467581b201dc1bd8e9b06ca011c412865b0f96267475794152a4e1d847208eab03fe1294a188ea901ea36ca1bfc3650ff60dfa2d3c2750cb6197c125839386fa0d941bfd51d1bd90d0e02382590f950cf602380451caa0df46f641d382423a240e98275013a113471380fd067a4ecc18e433d8cb60e5435041d39d5209d444d8e890e6e1134713817101fa0e7c8cc955b257e2d7c0e987570ec23a9c75586350b4e162c0e48dec83a709c432d849503a60c1e9658eae83a74ab4a80849d0202235c75340038006074c1b2836d060e37b20e9ca7103a50c1e0e381c51d3620f46d941d3871208bc39b81d30eca0dfc757865b185e19bc615423d8f4e03320e9c65b243e0e2432d84bd0685000e12b80470cbe0c1c01d868703a629c433a84531c4e03f40b58829047a0cf41c98ded109a213c3fc8823046e000c0ff91f91c8209bc9c38d9501b636cc02586dd173e01fc7058eab095a04fc753423d860e058c02681d30cea29c401d825701fa20a419e83930a2a21347578823046e08f40ff866d1c823a9c13789b08ceb05340ae81611c4e3aac32391bc83a71a1c183803b04ae011c36686cf0cbe0db41b48ded1d36013408691e716ba07740e9809b1c4e36cc705938702ba2cbca999503262d0cf675483890e6e197c33a833b067a039c0708d951b664e1c50f835a8d0f0c1c1c4822f0cb629c45b58ded27560db45ce8eaf0eca30ac3438c2e973b12545b6c65b243d2dae24a803b009a058c4ce8eaf2db614543b385991d5212647534b2f81ba2c660ee8db2860f0c1c2298e26933b1254956849d0b323a9a183c3890d262d7418346938e6e49b41ae93a8860f37440ac94f904ae08bc0238e4103fe0cfc11b88251046206c42692ab07260c1c58c87bf0d263aba33ac257275239040ff823710462134a81804708a6389c4ce8b2f1ba205641c983070eae19d43df4b2fa75239042298e27133a095c0ff8237104621345d58ded02a629c41c9499d867e20a40b58dd090530cec9d48e41067e37440ff8bab026a37b4082836d02a62674414813a94e329c458cc7572db612f43ae8eaa8ceb1254b6d9504867b3aa412b8047072621344278823046e000c0ff91f91c82541424c803d04de468c753430784ae19d472081ff08a239a422983071c4e208c4ce8b2f046d0c1e40c8307109a19d4720805504ae114c7138b191b66036c6ca833d28ca00845ae839306760cfca318dd096bb0db4597c3691bda071c74d433d852e0aec9c4833d1d112c662298e27103219d472081ff0d9e1cdc0258b19052e158c9c4942506760cf46e88e890dba0ff40e583ca9633012c2298e2710320c1c42686751c82015412b86cf0e6e072c74d836908620e4c744833b067e374436e83cb07f10c1e18386758cea39a406f80e5088636cc6ca8e89057e4aba33ad26d088e3a22183c3911c824e2414b83071cd219d475480e71b2a2c0c0708db29607)) (q (ReplayFast.packedGroup 6 0x29c6211865b15da2b5423d86231589292e31981af0efe2bca2d3c2331496000c6e884230d8e1e4c0e78e27109e1afc2b187870f0a15dc7558a710c72169a538c4230d8e1e4c0018dd106aa10941fc464f909e108c0018dd10d8e1afc754864f1d5618d41d787630ece09e453889dd0c02158c3c3835513464cf41fc4a7188461b1c3c9864f109e3aa47558635075e1d9c3b193d928fe07ec71380031ba253cca818e41067a135c075815f0c6a129432d865f11ea16a4390889f1cd247e417182531ca9277639a857c8c9f2774001864f1ba1292e30086991d59277611980031ba21b3435f85771d5a13f434c484f88461ee442794e11d5d213e36387930eae000c6e889dd1d561d7473c8279039e4e5c4274a0f889a3a224eec0031ba205bc25e89b18c421712211c423133f1e84066483d821a479a34cd3a1107a1a624cec65b29f523360b5822c919718c40d68ab2909f3a242268e26907b17842f28c9a8ff70ebc2ef85e116151a669d08af30bba2af2343c04d021a19560ea92b2884703341198655075e1e8c2114655819a000c6e8879b0f4a1e9c6a685630d0e4f64a3f8cfd03f61952343c7630c9f1afc2bb87848467000c6e8864f1d5a15dc75586871c4e18e41198d1f0ff61a6406647fb8d0e389c11980031ba21b1c3c9844d08a63a2473c8425244d1a663cb8d1a8d0f000c6e8864f1d5a08cc41e860084671afc11986871c4e1e1c2b18699000637441aa81d28d0f158c1198a4b0c9e3ab40018dd102d61fec6ca81fb0cbe01d407e82271cd20a6c72042338c9e3ab40018dd10d0e08cc71385771d56213c07f86351d51213e00195091ba1213627a85268467000c1198dd08d0f158c3278ead168a1a1c6ca809f0bfe322a41ec6cd0d7e05ac98681fa8ff717fc9ba46878ac6193c75685ff0a4e579c7548e690e42346a327c6870ff6275456f85db0006374436687350d7e347c2f7857d191605bc27e850501f6520c3278e0a8ff7176c36686bf0d0e1fec04e8505105217a657385e9156120a62f585ed191d1fee0018dd10bb61cd4343857d02de1b3435f8d950ff617ac2f689dd191e520c27e8e0b01f6193e0cb864e8ff736542ed87350d0e15f40018dd102de1b3435f8ae70bd22ac427e80fb0c66193a3eac6bf0f091a665258ae10cbe29e411582171c811a1e35f85db0f0919d66788ad30bda33d2327c1fb1c4d170e02586dc8b4f1d9c1d745898cb619743ea448981ee07ea1c9c15f06ff15dc755437b8cb6197c12591f511a5086632f865d00725142007c26905ca234a001c0030432389a001c00f1cf20dec0018e5511f60724aa2437b9cd2003c2288e788433003c0e9c4531cf104ae16383f8801f003c734812b0b11070613195648257070c095400f8256003c0e9812b038206940d48d9501263ab2007c1c12e2a3abc09581210e6e197c0078d95270e54547208e8906c20d0453f41d38386389a007c12b001e038c06d8e27037e36ca007c12b001e48e40e980a1010607646d941d386fe0702095c1d3001e382c1bd8d95033204243f8812a83a7003c91c8e0b06f636540cc821903a639a210cc0e50432543a0e9c1d31c4e0ceca4d81c101fe05c4705837b1b2a066400792390d9e1afc13a839f0726036c6d984890ac60c6c9a6926a891359c45f24393aa1e0dfe14b85c083a7382c1bd8d95033204240e0800f0fe248e40ab93ad06fe049414b82191d120cec734827502025c540e9437b9c160e4c1bd433d808e0cf48f08e548727070407d800f0fe24fec328864f1d561224756437f8212003c3f8819b024a0cec1a0949b1c810dee0e080fb1c16042400787f11c4e53940ab81250676526c72083411d12162473482752e2a0aec0e9c3130b864d341fc41c1838239a40e98588860f54cc6d941d383a605c4090873503f6190c2c141d3838239a40e98e55001e206c1bd923901ee03c46ca8db30432020c05081990386382a10cc65f052e0a6c9d28e408383003c40d81d31caa0dec1839239006608646d9837f1b2a020c1c98e2702e2169c0e095a701425a6414b8ead2da6300472082cf04a646f40e3864d2dde37b475584f10fcd07060cc81c11c15169e1c98e2701fa05c410c8db306fe3654041800f1036074c72a837b24721b1c36782fb18020a5c05081b303f6190c7564393843236cc1bf8d950106003c40d81d31caa0dec02383071d5248e40198157141e069472095a704a61f3c40987e7018214a40fa437f843236cc13a800f1036074c72a837b008e0c1c01986c70d9e197c9c380f91c82094c1bf82bb2a2a0c4c70582cf05f6021c1c98e2702ae1f3c3f380be872705c40fd937508424b8c1ff437f8cbe4e1c720821904ea074c72a800f10361fc409086c70d9e1cdc7448361068251c414b94650116382c084819b024a055c0a78e271bda300446682fa8433003c40d81d31caa0dec3f8804b06fe390410c8e2702ae0e4c01c808923ce041450f8e890682069c092439383a63954007881b06f60dfc10c8e2702ae1fc491c8d95034a0e4c14b80a1000e049a1c9c0f304ea0c721bfc04b04ea003c91c865f007a526c113938706a60cec14b8d951d1206c49e6950f029e382c7f88dec843309d4007881b03a639541bd83071c82094c10c93811d3600cc0df81c51c1637b4084814f06de50b210cce551c82094c0ff817104ea) (q (ReplayFast.packedGroup 6 0x9cc8fc80351c851b7613c95632aa10c1e3408763060d1aee07b865d08ea02e405a807b096e12d40108eb71d661b742bd8eb503463a2c15d95511cd61da473d81fb0e3e1d7c35d46dd81ee1cd42bf86b38c8607ea2d7c65d09665632279c65d011613dc98295828847013408a821882671974259937f08ea38c42798422801b04cc000865d001a12cc9bf847509e6070c25fcdc31c62108e0d98d86801b070c099804300021b3435f865d1b8638b4070800d096a15d4a5e81d508ea38c485e8e291bbe135c28195d9036a14340a781071c4202cc70e8129111a18bc29b41298066197c3f987cf0252094412d833b04523862006c0bb00021b1c366865b001a148c0adc61f232d00367168e2f094a04cc6e1815b0846038400087350cb6470c714850d097e086408a859d1bbe162c65d8cbd0a7638d496686850d123304006876906ca478229dc7350cba12dcb4844bf9c5a196c00091c31c5214340998dc30cba361c0d881b31c6212fca8584750bf249e41188cd119b21a04371874124a61db225fc4b7046338d47178e2d24f208c2099c0bb000200fc36386cd0d7e19742bc810f0af604cc0e18e2f1c6238b421191e7290657646c38475036e137c25b84ab1c4238d42918e292a9a143470f87690ebe320a211ce2d1c5e02ec36386cd009a01441bf8ddf0a464934714433d9d8637d43ac858b1a1504ce2bd85790cb61974259847509e60cf48e184d70086197c0e18e2f1b0e38c4714808301b606dc24d8e212a9a387c0b0842300f2058c09982291bbe38643b3858b27b60ed444f95971c69108e0e1954d1c3e058424d8031235607541ac8ddf1c32162c12e93db0f9e227c3ed85a50d661d5c3af8e1d0b5e38d219ec65d096611d4279857b0af2142428b861f038638bc6c38e311c5200c404180db036e3884aa68e1f067a058ca3f8ddf1c6a1da42c5875f1a150cf6aa68e1f02c2126c021865b0cbe46ac0ea83591bbe38642c5825d0f9e00343f3836506da030c70d82cf049d05fe63e85e51989000e9db80a08003000c6e884231c16043c19e80011d5a05fc36686bf0c8e191471384fd157a50bc25f4423884636cc19e80011d5a05fc31386c70d9a1afc3238645297a389c75487851d4e148c0cb80dd0932201428687ed24822244407853b03ea1c6c0ae87b10f6e3abc73c876119d512fe6ca84231b660cf40008ead02fe1914a5e8ea92d323a9c28693b888470cf40008ead02fe189c0018dd100961b74705842303be37b43238e2702a212fc6ca96992b3d12fe21186bf00021b3427e956e88470cf4322817e8727162c91f433d93ba00060bf80010c86389a000c17f0006374432d85771d56000424a84a91d5e1a840e9d2cb2df500060bf80010c823aa2000c0031ba2074c70585770726000c6e885c31b660374755817f0c4e07546f68001109e3abc118c7630eb20c1a000c0031ba2170c6d9833d113208c43fc800102790cf6755817f0c4e168a118c0430cb6197c44c889f24821fe48fc8141027a09441b28007049602fc1188e5483a70e4c0bf80031ba2190431f8ea91d56129407581d3067a39e42118ded17560d54507442383a605fc31385a90b461d644278eae867b3aac75484a502fe189c3ae85a8860f1c6c38341d383a6226492088a10006374419e94f31c82540c030825104a6096c72a8e6911a60b9416783068727000c1c98dd086ff1cd402680510b3908ce025931e82ff000c6e8865b0cba08cc2e38a791562174c70584231c4e12fc30c81cd0392124c6d98ded1d4e021c085817f100e1ff4a40837e897f18541194423846618540018dd1097e37b45d58b03084604340b1932f029512fe5818eab02be08cc55885d31c1629e42e38615097e352c753858b15aa4ebc31b8081010a3aa4a838d94897f108c918849516063aac1198ab10ba6382c32d865d1d5218dc4cf8619092612fa581cab1000615dc6e84ab19d5a2ac471386330006374411987350d9a176453c803b0cbe1974498918694f308cc366873514f23ab42ec8abd2b6a389a55ec0031ba206bc0d68e891b2a5454aa68e69089e39e253cca79084608cc0018dd10ba6382c55e8577119a389c0ca8e892aa21d9a55ec2330ba6382c53c80031ba20084a838d95032623347134a798006374453c8e2702d612241198abd0ba6382c0018dd114f2389c2118d95033e3a242bb816b237a1b3c35f94450bea1d9ca798ae7858e100a55eca791c4e2ac611986cd0e6a56d253cc2330006374436687350d7e29e475685d909fa06b4087942f1b2929e67548233000637442e98e0b032a3a24a60837f0846000c6e8859f094a1d9c3b18355133e2eac6f6499f82be042c42785a324a2534a427c65b0cba161c2c595891d4d169e9b08d388847169c7138423075e000c6e886330c720dfc756464f82de12e42e244238846267a2d3c4230b4e073c74d81cd1b66000c6e8816b019a1b1c36791bd1cd20bdc3cf879d05aa2e522d3c423019a08cc36787370cb6197430c81c3039e185424983cb1d363a9c2058c6118aa11ec62544238c3608ce35f85a724ba000c6e8864f08461b1c3c981cf1c4e213c32d82330aee3aac31c83af0ec629c63b387fba4624b2a119c5a70006374421186c70f26073c713884f04661b3435f8ead13ba14143fd8633297a16b47538a710bce065c4fa94831c15) (ReplayFast.packedGroup 6 0x213c36ec5231b3213dc3ca89292a8609dc13686dd1cda0b4c72c484f8ffa1fcc2d781c31b0a20740e48d82903b4f440858d81290215e46cd48078cb6194435092cb0ecd1b7632e84b708ea1b1c36686cf0a46366427b89290f2a297c36e9542859b126c16646298cba38b425985af08ea361c26b93b8867b0df48f04307801a149436684770d8e02ec2918307067a000471885750cba18a425b84750bf249e456246298cb62b2456385e31c690cf636684770d8e02ec2928523001a000419e8629103a201c36687352b6a073c3088abc903b1b3436380bb0a461884403c0cd0d7e1e143cd8ace8c5313dc5578643158a14cc565433d801a0c1c0e1800108ee1b3436380bb0a4a148c494803f25660cf423b87350af204342ce8ac10af63afc2c58df4867b1cd439b873103924ad2183c47709320034000833d060e18a23cfc7350cba47fc23a43078bb61b3423b86c70176149429180010d7e196c32e8ac715920c1c2818475155e12dc26f8d9f0bc71a0c56543078002176c36684770d8e02ec292852309320384021873501ee070c2ec8ac30bc61e7c2ed85df060d1e7e3ca892908e6550c12884d7124e196c5648ac70e6a2b1429b888d0f9e1e7c6e0857f02b216e47018acd2cc61a1470b479f8af21e7c70845e3955e02e42f18563159d1e7e07b803f09ae11cc29b9543111a094440e87cf09e205846ee8e03175653cc46d91ad06760d546fe8e011bfe381414c93888c531b3436380bb0a4a148c07080430cb637e431484231bbe2b1c5648929290608646e18105029e1e7c25a8aa704a21a243528e348f3f176c39a857e8c53176c07085250d9a1afc32e85031b0e11d404184df014612d43f08e2f112218a429b46e38efe388219ec62f06791b7613682f4867b1b3423b86c701761494291833d0bb61cd436681770bb21b74567940715891b762f18ac2867b1264070879e860f1afc3c28ace801b00043668735001a0c1c6fc833d0b5e38b407086dd1c6217640ce8dc30af238bc31484a50dc6135c3b68e290a1a1e7e29b88890f334904402476d81c2196c8e185090ed91b8e2d78e2d01761b1c366865d08ea01dc25580b90a4638a42b187988dbb16bc2ba857b0a7608c219ecdf91b0e474c0d0857b1c610c1e0068001060e0cf42bd800101760cf433a86dd0d9a4dfc3638523007e1cd439b87310cba190c0e492b500d211d40e785f315611b7633a85750e6a201a33ac03f0e6a1cdc32d8051232e4acc2bd859b023d0cf605d803f0cb61b748e186e300d2125425b84b3096a48649598105021a19d431386bf0d9a140c3c2952b0f3e0cf40d08d831b2e366c3f1c58b28f919d639a859d0d7e1b3428185d90f0a4a2c3cf833d03421a646c18d971b36162c33a433d8e6a167475a833d1d7d1e7e39a86cd0bb238347078e130f33143424446e38d9a1afc32e84750a0603fc3718651253d1b8e32d86dd23861cd402180bb007e15fc371806704a24acc082810d0f3e38446c28e0d0f3237723cfc79f0342360c6cb8d9b0b16126c315947c8f3f010c75a8d9d1d7e37d43ccc03101b6126c0aa92bb29011b8e39a857f0d7e1b3432e84750a0603fc3ca865b0dba470c2ec803f245e213c03f94c70f321e7c75a8ebf1bea162c37189cb02f226923cfc04f034606846c88d831b2e366c6c583550b16363ca92836d131d1e6639a86cd0bb2010c7088d851c1a384c6ee849b0062036c0db81550b1638144e5835506b217847018dfd04ba51b23cac03f0e6a197403d807900ca01cc0b98a0f08e91b7605d86c70d9a197435d8523096603fc23a86dd02e629e236ec6cd0d8e02ec35d85230c9208b235dc6cd0d7e197425584750a2e140a183c0010cb60c1c0adc15b23850c1e000800d060e16bc36e8eb11c1a1aec07084d709ee3ad40ce8dd30af23acc25286290edb14dc3f188888dbb003436680010b5e1b1c05d8523060e03dc32e86dd0aea15ec32184f70a7611d405c85630c02186c066876d19b21e549458cd68edb1e643cf876319d51b7636685af0d8e02ec29183070e6a1afc32e85d90eda15e425a864708ea072436e81cf01c22af42c388dd0f0a267c66285e719b123767098dd91bea4e548bd88dc8edb1cd436685d90b5e1b1c05d8523060e1db426b86dd01c212640e4859d1606189c29b888d11121ff49208805292238446ee800729012c0e0e78abd8d8e2ac63c9862494f300fc39a807900ca283eb58884e933f17b42f08cce909f1cd4239857f02d6558c09a46e38d9e1cdc371476d8e6a1b342ec80f70cba11d405c80b50afe01ec03e84b70ac6008409a95fb0912384c39a876d100f07242ce4489891232142f38c7a8edb3afc3b68179188a162c0e48df48edb3b0c32d865f198e3324342866d199a3974b2b824a891317942f78cce860f16bc07b865d060e383c36e8475017212dc25a84891d1a066c0d18dd50af63aea244ceb91d7a01ec15d8759091239b4313928b0e3a1c1a36ec5af1c1e03dc27b8ebb034606747468dd50af205ac3b68ebd096e1b741e7476d9d721b3c39b86bf0d021d6424486270f0a1d8c383871d1cda0aec1ff86e3839e0f2a183c65b0a12470c02180e10a1a383435d84f71d6a068c0ce8e8b1ba615e4759862908e60c1c3ab94db0eb23ada183ceb3094a05ac07b865b060e3adc36e8e7b02c216a444f86a504a2)))) (q (q (ReplayFast.packedGroup 6 0x1afc32e84b50aea05d423a94b30a05003600680010e6a19740628da70096049c259937f0b5e03d423a8e311b0e135c0948e35014e02a414b81331c5e15fc31585c329e637e470f81a1010a08c40fe4133815238d401f86cf0d7e15e4a538e1f0eca1a4c3ad83671c3902a671a865f044e5b4c1388e1d1c3e1d9438e81d2814f049c0948e35096603d42d787371c320b342bc8dc30266029cb2596e91c3e1d94a4a835f0eb62a0a053c5791b86197423a84d71b0e00fc34387f50fba207c05480a701ca002470e94252dd2387a343cdc300961b3c35f865b27a2117c6ef8e1f0b3205a4a5391ad259a293a166c127025238d42d78d8726fe38c439a857f0ec6170c6fc81a1160108c69f7889a825316bc6c380310cba12cc23a84d726fe38c407a804b0e6a196c5b68e1d01ca04a41188e2f0afe18ac2e18df90342543c3ed87e110be5524710851f238638a402486871c32096c1668e1f0d7709e48d9468786b2431a118c5af09662db40948d871c3a039432e847509ae15e43f28dc31c3e04cc0ac80a90fb61fcc096833b218e5252094c65f052e0cd4b254127809600fc36686bf0cb6197c32e8e2d0252049c25b94db103a11d42d685bf0ec215e42ba91971c3e370c2818e29217a05640778089009201fc016921f04a2041470e80ed154d049e0948e2d009600fc36686bf0cbe197471a82310e3615e425a85751b861e7c71885030c5e03bc044802d020a049c70e96e91c3e1d940e9c75b1011049e26b8e2d1c6a129c32d80ed0a7a22343f9812727a205340ac8ddf00fe387c2cc826b259a2bfa094ce2d009600fc36686bf0cbe19740e98e350462129c38d85790aea370c3cf8e310a0606740da84d70c5e02246fc8e21005a3fc4a8a81051bbe38740a780ed008a04a495c41d39c5a1b3435f865b0cba12dca6d8475103a15e42ba85ad0ec2370c7188503232e387c019819d036a03bc9578e29217a05646fc8e21052e01248cd95151af23864a4a8e1d1c3603b491540c58002074c34386bb103a1a1c06248078e361f02060c7631d763b0c0608ebe8d7700040e9937f0b5e07346dd8d7f0342201a343c5790aea1aec2d781cd0d0d1aee2ba85790f3e00fc36686bf0a061aec6d08dbb033a201e0e18da48d77197c32e88068d0f36846dd81b31afd074e00086bb02e6074c07f92648c53146c8e141d38c5215d42bc879f007e1b3435f850303a6197c32e8687100f012c044802d0e6a1cdc0e281bf023d074e36686c70cb616b40e99197039a148a314c629096a03fc403929e8d77000435d881d896e06f235dc6bb01891ff632d8beb17c11faea7083ae8f2b12acac946bb8c92000439a937f119a15fa343cb011b79074e35f85750af21e7c366850301ee05cc25a865b238600fc2dc8765235a074c6db8db51b7a36ec6d5871b0c5e19b46a141d382e603dc25a803f235a1b1c36796e9144249120ded4db2e2e1d9a062c1cd1b7a1d8c6dc8db701831c6c3ac8808801b000400680c1018a196c000850923861b1c3668735037a1e542bc857b03a60724ada81cf0b3a2ac20e9c6bb0cb614248e186870cb6074ca9546bb8cb614248e184b70d751e5605d803f0e6a1cdc39881c903861ff43ca87eb00ca4ad23fec7350e6e1cc403180f725691fae36787370cb614248e181c3039e0f2c31487350392167405d803f0e621e5495a806900ce24ec491830d251a24ac48b891f08f6104c74e47958cb614248e187350c5215fc32e84f70a7611d435dc65125162c02343c6a11602194675e850d1d6d18a632385750d9a1afc32e84b508ea4f9c28145e38f42251a0dec001037a1cd49bf857f01fe194439a929f0afd06f600085af017600fc2f1804d021a06f495945e3800214242bc865b23861cd42ce937f0d8e1b3432481c30bb218942d2c1cf0f25031632d8509238600fc39a865d1c52143471684b326fe16bc23a8d8709ae00c406d95a70fb61fcc44e80c50af238bc24d85e31bbe16742c584f102aa2b6412885a50d1e1d5c1da8e348bc702ec34340c58d8e1b3439a8dc30afe4f443228ddf0b2e07542ec862503c21e4a060c00d018203120b2c51723850316000865d018a12cc2d7847509ae056c9dc8d9682b7196c8e185af26fe1aea062c0010cb6056c36686c70176148c00080c502ca000425b83078cb61a920b2c0bb0d8e1b3c13b826d1cd6395c17a82d314bd031605d86c70d9a03142918eb70cb60592062c65b02b5030600680bb00021b1c366865b08ee0c1c31480c50182148c75e81659592178c56340c18cba12cc23a84d7277216bc6cf80c11b1a070c0b246dd829e5b520b2c0df096616bc01f8d8502ca360c9ca87e70fe61ff440e41659b0a021c13180df093a03fc02180bb009a48bc0b292b3020a04346c08aa702b2363c8d682711b16362416981ff0186508c41587ea818316bc25980bb007e070c6c280870dba015406087e70fe61ff440e8d83009a4acc46d810d1b1e05646c046dd8b5e1b7416795ff1b160b640e78d928dbb16bc05d803f1b0a021c06387e70fe61ff440e8d83009a4acc082810d024e3602062c477096e031406d80df0dba16bc5b68d8c818b197425b847509ae11dc3ca87db0fce569c36e85af16da363406282cf05a6509c6c546dd8cba12dc23a80bb0d8e1b3436e47958cba12dc23a84d708ee02ec36386cd2772) (q (ReplayFast.packedGroup 6 0x1f403d80690f3e4fe401f865b06ce22947618eb712c22adc23d881686cf1afc366850306ce099412f84730b521da474081ad09be267455d45a98cb6197ca7992611c86092c2c5837d1bc111ce6c494f31b1d0d9e35f86cd0a06161c1b3865f08e600c446d853ba9e608a41ac8d8f088a36421b3c049299e3ad46cb8367175604340a581ad2cae2512239c15f01d64fe41c9d1f9113e566a1b3ceb51b2e06b426f899c860f000432e86bf01821b342818475095612dc24a80690f3e00349fc803f1d763ae46cc8ebd1d62057c01881ad01c60124183839328da162c1b386551be10e4e132825f1cfa53cc72243678b16077c6f84307821e04341c98e0e81830034000803f0b5e030406c80eb01d2213c75d8e6d009602248f380b31d1a06bc18385af1d7a012cab785af08e64e6c5b543078a7609dc09791fc81831cd4060857e829b053470981911bb105360cb81a91b8104ce75d81a91ba9030618380010b5e003436386cd0182170c211948300a20dfca7b852309ae04cc0a68dbd059a19444e2414d80a2108c4e5939127f205341b385a91122228429e8eb91d6237c42c585a28b5301042d486850d1e243c03045a98082196c50089110d2a01821b3c65b0d221a2c500414d80a2108c4e5939127f2053444888a10b523ae46dc8eb30a1a14da0a6c6cd0d8e0144291804f0082108c4e5939127f2196c0a694e900c224344898911133e51d20a6c4231396197c9c3951524c22ebc03081af006a38f2099c37f00a2013c32d893b126e24ac9c69475059a1a1434188f4818300042d78307272200349fc813329e60534a1c8bab01822f843ab83670fa2385a1b3c0010b5e4e440068367283e22742d48df31c8e011401a825f0f9d0306006943927224fe40f38001007e1f6406087d18cb638446fe8ddd006a097c022946d0b0e162c8cb8e0c829b04cc0068355029a169e5f38197032a3a520a6c7370d9e04cc1aa83c90d7e1e2c19d94f3000216bc1839391001a196c32f814d1c2e38446fe8e051602057c01a96570736092c6ff804724560f9c1e88aaa829b04cca79814d000216bc183800d27f200fc32d865f06ce2c044ca96570736092c93087d1102a272c2d3813123cd169e02580410b4d2056026883c8fa3498400085af001a008404494ef0b4e272c305814a8b4f4e4400688151b5200d4aca4367800216bc9c8800d007e197c32e8ec106ce057c026810d102a00b40448dbc826700042d78307272200349fc803f0cb6197c32e8769124e04cc5f08b01009a043470b802d011236f442f8815059e4e1c73996831ad504ce00680010b5e0c1c09980c1832e0302099c5a7001a249c1838769000216bc9c893f91c2e38447078e131c0604cc0d782651012381438f83591c0237f405980350112369402187d103f9169e0068927060e1da400085af27224fe432f8bab17c2169c5f2822b057e2f9e70981af1c092f865f094f497cb003449380010b5e0c1c9c893f90cbe169c0cb819504560afc74a4be196020d9e00680010cb637dc1b3923f0b0e465a0a6c0010b5e0c1c9c8800d27f200fc39a865f0cba01ec03c806500e6053423a96b10afe04bc5d592c117aa08a401680890b4e2dac70b88151b792dae3b48b008b4f00340f38001007e1f645b58baf032e38446fe85a71bb92ebe75f8e490b4e37d25b5c133032e5372183c65d000212dc23a84d70a7600342d793f90cb62dac0af830700a2470c8cb94830a12161c5ce8ebb1c1e065c91f859b1be12e7625285372442168a183c00d000212dc5ce830704f209dc73d844f1cd52e7600084b70a7600345ce830703ce019c13c8277290658c25cecb6b001a000425b85af27f2079c5ce8197060e09e413b9460973b003400084b70b5e196c5ce86a504f209dc73e844f1cd92e76006849b02be196c35087570b522274a104b6b800212dc5aec00d0cb64b2c90f8b5d1cdd0e4e1c98df096bb113c73f4b2f91b6367c6cd8d9d1b12057c3168b2e9633003406e865b000212cca639197141e272ca6785af11b62c646cf8d9b1b3a360c6cb8d890c5a162c597c25f28d92c6600085af11b6003406e865d096611d426b80832b4e1f6c3eb87cf2482222416780be960735fc6cd8d9d1b06365c2e1862d0b16049c6c24ac18cb6000425994c7232e283ca67865d08ea135c39a857f0b5e003401f865f29e6236c4d2804b01ea00b48d9808104a209d45108a7981d2038c6c64a21939656543e592390146366c3168d9c941f4e3c75984a91d6d272e0af81511be5269646d94cf1b7a36e46dd8da91afe368c6da84a902be18b412f80e30b1651b24cfc71f1b5a1434735498f8092011c72b49619d7a137c6cf492782be23760ae8e7e91b700d40188d88902b010c00680010cb6217c0fa82cf101e205492093950a12470c44491f9006a39144028e4291130944469926090bf58f4a99484f81d6548a3fecda11ba637543f0c50d102d1a1e01980351b890d9e70b8ebd1bee0b34b0f42ed8e6e196c32f824904960bb41c042cd9d8254bc75b42319c9e258473b41d38cb6329c6548691193d04ce7088e170ebe380a094c65b17c21ff4337869117d1049e085947c818b01940fd40a99c4a38640078e1b020a370c39a86cf0e6e377c08f838706de5454a0e8e2106c20f0c3f78819068251c409283db1751029e025803f0d9a) (ReplayFast.packedGroup 6 0x432d91970b36506c6f840c1801a0694000807d26fe038c04e865b2a52030475891c30a4219d2060c10900922a9a042c0010af601f6042800d03de021439a857f001a030401880e3035a064c0d58ebf1c263a540af85c32a9a36ec740804300fa3b0c254875f04ca48a203ec00d010a06b439a800100fa12cc2bf81931c2606ac74a954d03ce2db4a3040c1810a1cd4000807d096615fc060800d1b3636740af8197035e36146c885c32a9a35fc6c7804301ba056c5b6844f1b19056e6c78d9b0cb6367c3b484a90ebe09949148147942a19bc503408580fa000425981bd028e056c32e800100fa12cc23a80c1001a196c32f816500ea040407a85450496021429d4165828e00340ad815f0cba000403e84b308ea135c39a857f0182196c32f82fd14f208ac12591e104a21da434a868f02ca531c8cb8a0f299e1f5c2e185a882cb0034060807d0cba0004259847502b6051c11591e10ed21a5432d919311b6197c1258251049e0bf453c815f09ae1cd42bf803f102a020406780a30be20592115c2fd02b61cd4000807d096615fc060800d0cb602146cf8d8d0a761a54254804b017618a43b48b0323660e6c5d54085a9d200340608a7902b6057c32e800100fa12cc23a84d70e6a15fc01f865b0cbe00c411b94c7232e283c4c787cb22ee48e414b80a32b4e0204042836723ce04c4087822b2c4d0d9e32f80670096089c4d242fd828e056c060865b11f60bf4026805106fe24ec49b892b12fa0b342c5868906ce365a17ec14711f61cd4000807d096615fc32e8475018200fc17e83670d2a5a843b44367828e23ec006815b02be1974000807d096611d426b87350afe030432d803101c608dca639197141e263c3e5917724720a5c05195a72da602144d285c31c26385c31687d0846f0034071803102be000401f88150102028c91c881103ea18b47618e5d09520d0a0a3c15b0e6a000403e84b30afe197423a80c1001a00fc39b865b0cbe0d9c11b87cd0a8a205c34a80e3028e1a3c1718269236601fc0b183808d1f2c0473945458cb604042a28e731ce218b44ca4147800200fc03e84b30cba11d41b387d90f9a00340ad815f0182196c40b869500621a3c31485f1028e05960b292468d1f0034060807d0cba0004259847502b60d9c01f87cd102e1a5401887d902be283c4c7868f0f9e1f6c0a347cd86ce1cd403e857f009a0074a928ac129e62c620a3c36706ca00340ad815f0cba000403e84b308ea135c060803f0cb6205c34a87cd0146465c04094c7028e479a3ecc7350afe197c128926129d253cc1149545009a0404b5847cd8062028cad380091b7a36ac3e68db485fb1cd432f82fc8d1f0d9c1b2800d02b6057c32e800100fa12cc23a84d70e6a15fc060803f0cbe012c07a88170d2a038c3ec82fd84a24984b588228846f0d9c1b2800d02b6057c32e800100fa12cc23a84d70e6a15fc060803f0cb603a417e8237009603d43148a0f0d1e263c3ec8695102f4a4c3b447d98b8600c43e787bf0fb6028c0408007010a2054a0e8ddc8d1f0d9c32d800100fa08dc3148a0f0e6a12cc2bf85c305fa0034074815b02be197423a84d7018200fc34786950fae012449a8939128a1a1475b47d7806245dc3e7829705361f6c8d8957d1bf908de39a800100fa12cc2bf836705fa0034074815b02be197423a84d7018200fc11b85f10d1e1a540b285a88d2b2c046cf468f8ed20e6418346558d7e196cb0789948be3196c0218935127236f4341893e8b5300c43e791770fb60a5c14d95a7236236a217ec26304b6098472594f31d050596000865b02ca283a11bc00d01d20bf41b3815b02be1974000807d096611d426b80c129d253bc29d8031046e397c6d584a92ca108de00680c100fa197400084b308ea056c1b3853b006253bc17e94e901d20d940af84d70b5236f4254834322ee1efc91c82ff1046028c00482368b5300c432d95a705a61f6c3eb87cf2482283ca3993928a771b3c36382fd05ea196c6cf8d7f1b160b4c5338a690d0629aa1b3c81d0001056e1b3815a892b09e48fe436780fa00042598b5c82b71cd4000807d096615fc32e847509ae03046cd800d01c614ec91c815b00623b041b38a0f271a396c24a83428a77028cad380851b72170c70844959b361b3c35f865b2872249c1aa94f305963a44723829f149d0d9e03e80c11b36056c5078ec11d66012400680e30062197400084b308ea135c39a857f007e013c24a8db901ea170c0078e111cde021413180a314421f6c5d583672d61125607180310cb6197cad387db0fae49041b38249059e5bba1b3c25104d6249cab2415b82b60002183c6c70d9e196c32f826b0492092c8d6837902024b9a03ec0c1001a079c36686bf0a060c1c03e8ebf1b36137c32988ca80fb003418380eb0002197435f80c10d9a140c23a84ab096e125403e807b0f3e4fe40af83670b46226c44f88af10ee16a429d85f1035a065c0d78d971b0a364402491ab06b22cba2f8cd9d1d6a00c40c981ab0092384c74a91f92a9a0994740453b90ee03ac2f8853b0062137c75a804923f2099412f8e8129e6392229dc65f1b2e012429d8b2e8be3196c55b8ab50d0614f22d4c00d01d6000432e86bf0d9a140c23a84b7092a01a401f88a51d8625842f84367801a057c18380010cba1afc06086cd0a0611d425584b7092a))) (q (ReplayFast.packedGroup 6 0x18c407c805b0f3e135c25a803f2dd23ffc0288dd309321ff202dc001000a15d42bc800d291a016ca8a80611bb206bc6e64061800200142ba800d0352069c74a405b800200142ba8579029a0032002c001000a12dc32d92cb079e0016006865f01820014042805b1d820184131825f04b239bc72d93870456056c8f0405b810a001412880c1000201f49bf9391001a1b1c36786bf0cb6197c32e814704be016c27b8475095605948f0837904920cf40e9949b044e4e1c1a995d483a737147228de11c8618dc08387e282cb197ca74938724c1016e002814704b20214060800100fa4dfc00681651cb218dc02d4165801a0214002814704be0304128826303a608ac02b833d02c908aea75926d195637120e9c6cf0d7e197c71c96452935059632d865f04920b3c8f08365001e056c6e28d891bc236a4b77917b2a39056ea938b0080b7016c02b82510cbe371c6c592612936089c19d8297034a05920a3c085000a016c02b82510182000403e937f001a197ca788ddb028e526c113833b06a60a5c74c81a702b6367c0b2d3cd102207d20adc0851bb6003403e80c1000a00049bf94f1028e526c1a98e990cbe4e1c2248e72828f015c006800124c2222472591e1059e096c1b2837d1ce637dc007951d1b7a1ffc92187e91c2e5bbc2798d9e80c33b0412f8e46800b000403e857b000a375c00695170182051c0de800100fa4dfc75c80eb272207f4708806109e6366a030c005001a000403e937f2a2e375c75c80eb028e00cc7608eb32aca204c03081a503e9051e030800d000201f49bf80051d7203ac06083892722196c32e91c30956142423a857b0bf2135c27b95171bae14dc6cd824f034a223449787ce80c3000403e937f123a0032002c00100fa4dfc00681e724f20304000807d26fe4e440ad8147001a001426b806102ca06f40af8389049e0e4a0b2c07d00024dfc9c880c102b6197400284d70af601840b2847500ee06f40a3800d02be13ccab780b50102074c01981fd0f9e38346d287e72921074e0af8dd31b82368440282370fcd05960de800d02be00049bf822b1baa00cca36406180024dfc006884f2ade53f2002c00100fa4dfc006816500fa00049bf93910182051c0ad8005037a00340af838903a611cc12780610f9648e417e84830af6374a241d37f0af637546e0850d03b23682030c1bd001a057c1c4824f00c22244241447380024dfc2bd84f71baa374c286956f1b41074e03e800126fe4e44060814702b606f4006815f00661f2c03092390fe22244239848309ee51b4914822b0eae14f434581d2890700049bf95851b3111ce00681a506cf47ec05142fd832655f2127c033006a00c42398d80837b263c19e94ce800b00340af800126fe00140de822b0a6e223411bc89d2b3508ae006815f00024dfc75880490b1637c40ea8e0f03fa15ec6ea41fd8322093a0dec00126fe00340b2c0d9109e53f40449582800b057c2d1889910e6001407580e9109e3ac47368483001e4bea002c5a3113e2e740028eb082b7000403e937f001a196c32e91c30956465c28484750b0e15ec26b84f70bf2056ca7e816482b701f4000865d095611d427b857b26fe003431b94e702b636620b2c15f0b462e744508d991baa00c40d2892f00c1051e006815f000201f49bf865b0cba3af4a7880eb028e470c25591970a1211d42c384d71739051e006800100fa4dfc75e80eb29e2057c9c88eb70092051c6cf8031045656520a3ceb700920034000807d26fe3af407594f102be4e442bd8ddb006606f2060c00100fa4dfc9c8800d0cba249c0b280c1028e3b0475e8d9f29e203ac2bd84f71bb611d401984ab1d6e01240ded46d0f960b343f884232822385a0a3c00100fa0594060800d124e4dfc9c8865d0af6051c73f8e7d1b1e372c31b80eb09ee00cc23a84ab1cf60124a3687cb0b161fc46f394110846380a0a3c00100fa4dfc2bd814702ca03043b4800d124e4e440fe807d000215ec9bf800d046e3ae46eb8d9b01d613cc0de87cb2a521fc4a08423780fa00042bd937f001a079c3af82370c6e539c6cc84f709e655bca6f9529109e093e0848aa6846f01f4000857b26fe00340de83af01d6213c2fc956f1b31051e3b4865b0066375c3af814683fb000403e816501821da432d804303fa1d7c505866f143107f66cd8db909ee55ba0dec07d001a00043e580610fe222840fe8dd71b3650442798e1082cb06f4131826504be39840b28e3a837b3a0c130825d1ce6392c0b2c57b0d250306060800d01c600c43b48927000201f49bf93910cb6197c0de8ec11d0608ac2bd81651bb610e4a4483911d4a04b417187f52dda397a115c00d000206942bd8dda837b01f40068001037a08ac0d2857b1b9508ae000807d26fe06f473f80c1001a038c0188769124e4e44a5b8164837b03040068769124e000403e937f272206f4115857b1bad08ae00680e30062000432e875f075e1e542bd92290092374a0dec00d0ed206945804165928a48a2060c00d124e000403e937f2722196ca78808529ce030473f826502ca3acc8cb859b283637ca0b2c265001a069407180310cbe0124ab287cb0fb61fc4a09812d08be001c19d8e472b5e0282060c00d000201f49bf94f1010a539c0d280e30062249c9c886371cfa0994060815b1d6201243e587f127a207546f8415b801a) (q (ReplayFast.packedGroup 6 0x4bc2ec956f09ae12e401c808900aa016406c80010d8e1b3c28f8645297a035c73581e305e6116c733830708d6398455e886706d6161c3fc8140800b077c6f24001801a016c00080050aea0174030c4551ce10176060800d00ba055c019805b000200142ba85790f3e135c03085af14f2523405180a702122044409807d1b1a07046cb4109801a000400285790aea01842d7948d00b629e402e815703e9029e0518061000200142ba85790f3e196c8e191970a7e16b43f540a3801a016c0f39493001a0014030805b0fca538a03ed2390fe20d9a030c06100b6523c00640618d7e016c03e8061000200142ba85790f3e1b34281800d00ba055c01984d70cb6028c08480a70226129c3f581290b5606a48cb9477037a4892089c05d000200142ba800d1d86044c0d48049093204b2053c05b000a000436386cf0cb6197c12894e9014e092cb108248825b003402e815703fa1b7470b84231bed04a60518b0082270014a5e8eb68213028c002807d000215d42bc800d02662c0475e40a380b60034ab5865b000200142d691970b72016c03e880719f6350c4f68aef001a01740ab803300b600040028575007e06a44528e711d6a098c23d918c80fb0004002800d096a079ca00406180b6003407580e91cd90176006805b000200142bc8dc880b7000400285750af21e7c25a803f0d9a1afc02e850302022db40308ddb00b6374c03e826504b2372caba8dc680b7017400080050af201846c086bf0aea1e7c366850300b6135c32d91c30c5214249dc8da080fb00340308001000a15e403e8dcb02ba01746c080e3006212d42ba879f16da376c02d84d72aca1f6c21c95a705fa373c6d081d71b8101f6006805d000200142bc80611b02038c01884b50d7e15d43cf86cd0a062db46ed810100b6135c01f96e91ffe3684026804100a2569c6df8dd30fb605449f2406180c2000400284b50d7e15d42bc879f0d9a01742818b6d001a1cdc32d807d01c603746cf8d7f0c52003cb748d971b161a4c1af8d8f0cda362419f8bd70b7204a203ec05b00fa00340ab8061022501f60308001000a15d42bc879f00ba016c32d80a300fa04246cb865523850426051807d001a000400286bf0aea15e43cf86cd00ba140c02d84d7010a569c00280010cb6042431481d91c190426a5e8db48147000400284b50aea15e43cf805d16da016c26b800d1b3e0214ad38e1703b236f203ec049001a055c01986bf000200142ba85790f3e1b3402e85030202016c26b84b5007e127403e86dd0f962a9c3f88007025a028c19d8d83275201346c48fff08be363a03ec6bf000200142ba85790f3e1b3402e8503020212d401f826504be096403e8d8f2aea362a03ec001000a12d42ba85790f3e2db402d84d7001a569ca0b82972da649840078da880c3017400080050aea15e43cf84d7001a01840608d9d01c6051c75a810900fa384a0a3d4bd000904260068001000a15d402e80c11b3a038c25a85790f3e2db4761806102ae00cc02d84d7093a04246dd95a70fb648e43f9956506864f441328e5d1bea0cf47404109800200142ba84b500ba2db40608ec31b3a0184006803f0096003c7f88e5d293237d2060c63300190216071807da8224d5417e4061800200142ba8579001a18cc6ec405d800200142ba8579001a16bc02e80611bb218c46ea406180ba0184a8a80010b5e00142ba800d00fa02143188dbb1c265044a5e87ef0f3256fa042c00d000216bc02e80c1000901f6006815700ba0184a8a80f9000216bc02d80050aea12d42bc803f0e6a1cdc0258089001e479c082811f02d2166403f898f2b7e094413b807d154e126424e8ebc80fb021402ec0612a2a00042d780050af2003401f87350e6e0174427804b0112479c0ef811e80bb0184a8a80010b5e016c00285750af21e7c26b800d00fa37546e081091b42051c3f692411122203c0fa805d0a6e1db42868dd2828f000400285790cb620149ca94731ba5042632f9387000200142bc807d1b8a16bc6ea80612a2a1a1c02d84b5001a00fc39a87370096022400796e923ce371c6e5811f008e094c0ae85991ba61264b0a407d8002016c006803f00fa012c04491e7020a46ea03ec0612a2a03e432f9387000216bc02d8005096a003401f807d1ffe074c0a381091bba197c9c38001000a15e407c803f096a3ffc030951529ae16bc707873706be1b1c366865b02d2166403f852304ee09a46ff8e0d1c2e14345e14109821246ea0a3c00d02ae000400284b51b5e36946db8da91b4609742cc8db5009212640fe407d801a055c0268051029a056c00080050aea15e43cf84d7001a37bc6d184990fc1018607c865f270e00042d7805b000a12d42bc800d007e1b1c366873706c2018403e96e91ffe213c02680510a46051c0a681d31bde368c6f08de90a1a0d044c041d3801a056e08391ba829b00344278001000a15d475d95211be1051e36686c700a2148c0278041009a00344278157000200142bc873706c215d432d95bf028e39147468df106824ed44c2847b1301051e00080050aea003431884991c9237d472e82530db903062ba86331d7502160f9800c80fb57840064061800200142bc80f9096a003401f8dcd00c201347ff807c80c3003400080050af237346df806100fb11146e54061801a054400080050af216bc6ea85751bb2) (ReplayFast.packedGroup 6 0x4a4053805b01b6001406c800b001e4fec6d3400b825204b402e8113024a1624053800500aa016402b80d9000205049fd8e2f1c364b34714845b0b161204ac7887900164dc20a0c05b01b600146ef81cd1b4504a6096805d022604942c4805b01b6001432d95450ed223ec094814d028237cc6fb8de712fa051a0a6c7691c3e196c7178e35259a051e3af8c2e8283551447d805d0ed204942c4865b296e30bc609938d0b1607346da4129aa8a23ec02e81250b121bfc0ad812924da05041b684471ca105062238de882531da432d81471be637dc4be81410251051e3b4814d028d056eaa288fb1b5e072c118414d800211a41b68e571cbe38dc2c5875f1a0d049639a81250b39051e73f836d1cb504b602d80db01ce001471681cd1b6d044e096805b01ce001471680a7022504b606c80a7253e04b2089c1730225050600084690cc238dca42836d1bc104b625c805b01ca036c00280d9000211a432d8da71c3a012c051805d001e386c966812d1ffe00f496a89fe825b38d46ef865b1c3e55143b2836d0eb630ba053c05b014e191407380050c8e38b2053c05b01ce001400084690e6a04b42ce8607014e38b4099c6430af904b602d8005025a04cc0a381410c92377a0a3c6491c5d050631380e501b6001402a8059000219246d38e1d1c520174007845b0b164b3424088731132168a099c05b01ce00147168643025f000423489dc825b016c06d80e70cb619742c484930a4236da02dc05b1b2e00146c394bd039a35fc0708d990b12049625694c6822703640fd405b800a361c02d81cd1afd016e02d8d83000a361c06c80e101be36646c68649022607ec02e8d9f1b021cdc03d817102e6531c3498d8f06be1da46cd8bcb1b11044e0708d9901be36340028d870c92162ca2e8d9a80b7016c6cc80e11afe00140e68d8680b700146c3816b01b256aa002c05901b2000407180dd000a016ca7e8d7f00ba003c6cf8d8b0146365c22d866d0226360c0ec8d8502160494240880329a504960518d970b16366c28f86451aa5044e02d80e301ba077c6bf405b800a03ac02d884f143e012c0078e8d1cb2044c096812503ba10d474f412d8cbe4e1c72294831baa51c414b805e824b03ac02d8df1000a213c0078e59143e3a3436787371c1e0f240ca81e31d3e0e1c1b783ad1511044e075805b0cbe00149c38e45109e003c72c804b007202248f38105143e015406c86cf0e6e206440f87f5022637c4a0e810906ca3a7c17381d701ae188c1e4939e82273a3401c8423102a53fc6ea83410249042602a836f2839016e32f8005270e0374000865b00ba016c6de8da90cc203046da8113021236e4097804f11f60b8c1b28133067a1da46d7812d0ebe337c23d81491a0d04ce6dc8db503ce00046d1886d1b42520c0f2412f81ba016c0848db9018236d4000800500ba36f432f93871b52198432d8dab0cda04bc3b18d58825f01743ac8dbc825b36e46de865b0ed236bc094c75f1ab1042606e805b018236d4000800500ba36f432f93871b52198401c80d90cb612e40948da3021236ac3368a011ffe55146d7836d184d04a625c800101ba016c0608db508b6001402e8dbd0cbe4e1c6d486610072016406c804d02d23ffc03f8daf04d236ac336812910de11b2094c1ff00b2015c4158821116608ec10e838d0d2d044e00080dd00b603046da845b000a01746de865f270e36a4330803900b203642848113009a04a425c816900fe11b413488671b5621cc23f41298072016c32f8005270e03746d480c1022601342848db5000201746de805901b211a439a812d025236ac134807f02c650346d041298002116c330812908fd04b601c805b0cbe00149c380dd1b52030408984230a1236d4000805d1b7a198436787370cb61504096833d116e36ac6d883c908fe19b443a8c61103608741eb821a825b037402d8db90002001402e8dbd0cbe4e1c6d486610ed236bc3f5875f03da2be2089c50901ba36d4000800500ba36f433087351b46044c25c85411b7216742c58cf703da2b5a089c0dd1b46000422d800500ba36f43308059022636e42c5847d025321d4434846c822703746d180010cc2001402b80d90cb604246d5847f0cda21e4500882b1ffe4eec6d74109809e23ec7ff95448183145c05340a38a36029a02dc1d900b501f60008469136a19b471b405b809600e404491e7000a003c02e865f270e014c06c873700b6147c06b82cf11d6028c05381df020a000436687350cb637746f08de31bde25f4a8381ff08b6508c63085d900fa2092053c65b0cba500a051c00500b601740ef8df680fb000401b865b03fe19843de817b1a45017625d8b6c80b7022406c805b0a3e035a02dc0050112012c01c91e70e6a1cdc09b811f05ce016c0828005001e012c02a80d929a604ec2c3858900ba0dbc1b68e9d1cee520413a816d173e3a8202ec1051ca6395c1b594811c9e396c13a95a080b7001417382cf011202cc025800f0cbe4e1c02b88011056016c02e8e53086a394202ec65f270e00e402b80d906de0db471f8e7703fe09d4b8a816d047201fc75284ad0cda3a7202dc82b00b610d471f95a31ca5016e72895a31c790036b20813a800b03a4075875314f239b404480052a0e39c2002c0e914f21d4c02585db01d639b400280390112479c00084690d9a1cd42c1857d2906)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ec4bd860312ce00e42f291cf0bf61bc47a2809f12990d061a086570c4e1c1c36d86fd047628cc30189db0ee2250c92f91cf2a8e26fc37883cd098657344ad43438d221a145084341821201ac037831b06820c0c17f834286cf1dc4abb434392da255a1a0c5fb0476006403780710d561edc514893d06821a1450886790c1a18242454341807600e47918fcb036644ba176c7a1043908ee3d087a510120bb43d2823304750bb63d2879b14450b9e140963885c73f1478d81a5211d0abe26f912084c717540c7425b821201ac01c803d00de1bcc14489ac849f0c840f942378c8a13ea10dc7410dd10426084821b0f3608da10dc1090f4a086c119810904771e9c4f4423794461e9408442338bf6214a118c0450db908ae3778039007e132c2fb85048437086c084821d8f4a202210dc7a10211086634589fe825f01b401d803f00e20862084d5c9021204ba10cc585286e160a084d5c9021207d64fc87bb145107ce32b88e88213572442985fb021107b64d8858083bb00540098017003227a440489c7139e280c50885a12b65075e7d881d39e12066481b41cb839626241c5899883970e3c1c8897e83831ce42c1417b87aa5aea0b1c7390b01056e83c90cd0cc242fa0a6d47b0b95051e7d9964f2071050686090d082670fcc8be412f94661edc514412d9db23ea40c98f98825318441d74125864e5c42001c08301b6000cb7741138f6228e2084c9b31471030613684b10cee1a9205ec4ab2b9d02ce0c0833723dd02a6a1293bd29d9029e03a807929924652051d1c7265a091a02bc56d0e750156199811e80230abc978400b8016015400280111bbe03649fd81fb253e01ec03c87670769002e008800b01b2000432f8df700ae37c407080ed1b463794044800f270e378c2378de080b71eac3f5405780aa00140088ddf00160004234873500b613d49ba85630c02028c02b405b802201540028ddf01b2029a02ac0050022377c005800108d21b3435f86491be203846d1956f0c8613f2008c01100aa1924005805500b6149c27a80d90022029e00084690e6a4a7c2be405b8022036494f812f0ac60154008800b09ea180402d80a38c324f0a02dc0550e6a0044000846900af23342c0405580aa015c02cc1130001015e02a801101b2000423487350b0205cc32681fa80ab004400580550d7e1b34000846901b2015c01080b509fa05ac2fc81fa80af05ac06c800108d21b3439b86bf0cbe016c09a8057270e0d6c15d95e725a607ea02ac01102d6002c06c800108d21cd402a805b00ae09d49fd8133000211a436686bf0aee16dc27e95610169015ea868dad01c239b202ac0110016036400084690d9a1afc01080b509fa014e32193fa8023002c00280d9000211a436687350d9e1cdc35f865f014e02a46fc810b002238b407080ed1b4e38740258089001e016cab792af270e287c70d811f09fa0a5c70c8e21079204242bb8e2f00a609d48d9846f1c6a078c2588e25070e38a42ce83ad06de162c5fd40539c425514b1186ff17520f745394011800a02a46fc810b014e002c06c87350e6e004400e8021023e4654059805709761aec002800b014e02a46fc810b00221cd439b811f01b200848ca877d00a6387406f8da70166007402b80bd0002028c714845b016a135c02a80590dfe5074433846a80af0014000846925aa015a05ec4bb04da46cc17640b38042541c71882bf0dc5015e000800500161cd436680212a0e1764718846900ae17b42f38d170c8a15f202bce31000211a439a8ae10afa177c3228aea80a70084a838e311bf2000423486cf0e6e197c9c3805d01664b5471083c9034604c453e4011800a37e4005865f00b6369c06f80871c3a4e1c02e8e1900a6030400840538cbe016c32d82e303c9004600080051c52116c71a805300ae00dc70d92cd03fe00443de887b104a11fc05e82388153002c002800108d2196c32f80a91c5a049410c805b009e01446d380df1c3a4e1c02e92d5259a2802092c005015238b4005810f01270004049811388d21cd42c140a98016001402a865f0151029e005800500aa197c05381131c5a02a607080ed1b4e387402d85c3270e075c05441138016036405395bd0ac6000423487350126044c08785828227001432d821900b601a40278051143a369c96680df16da3872053c00b000a000423486bf0cbe044c092805b1b4e037c70e938700ba4b5405385630a4e13d43c240a780ba030405341258e6a1b34005811300421cdc08f95070bb2001471880d9232a158c00e8df9000211a42be81312b4204a409282bf29e6470471083830dfe068c54c412581b2002c05a84d7232a042c002805500b2000423481250576387406f8da7014638a422d846b10ce4b543f2826d0dfe5072094cafb1a4e17843228d3e824b12e406c8039000a1b3c3578e2100ba3ffc0d18e352c4629fa089c0051bf2002c36787371c5a03840768da71c3a003c9578a1f1c36158c71083c903c638941c3836f075a300a084c0051c32003c70d833b2712206408481e31c49029e32d865f1ab6079417192cc80b700e432f865d0465002e02d800b01ca036c6d680052915002e0968113024a1624053805b01b6001406c800108d2196c02e812900160d9447d93fb1bbe369c7178e351c364b34714836f0b16389468194d503ae53cc8e98ad88017) (ReplayFast.packedGroup 6 0x14662f296e6893b1c4c24e412586520492036c4d100d9145e07b93fa88bf155c22f451587ca55c227bc7732c1513ce14295d689c71b84a9d44df8df614c2265c76f2d710a8e37082a2896f58ecb1a44b3881a20da258c0372a3112b6203931089571b7c27142b7802612f413b923680bf0adc02f423b89ba08ea1c9c3e907251276198842b051a08fc93782fa89271b3c1e54483845e096a23fc7a713d911f68da805688e7155c2d6857e88df1af4361852288bf014402694a8883f1b9c8eb43f1a52a4a1c47840a983fe02a21f6c19129d90f5e193923487ab004c63643ad8d32546c56f439387c60f9c51f4343893e00dc075815d0f950d0601880db0f7d0bf63c1915085b705242ce42a5870a4cc41c0425b81aa1c5421092d08477038c17e4233893e129c8af422b89821bec287421985aa0b4c87f41f59eea3db41688f8483db0c7c477413d80261ccc9098900826709148df88c082570094014818e824b0fc41ad4109a712486c91640d38de60a2c05782c680e30cb41b0406f82aa04f2036c29101a6026a035c5330a56311a01fc01300fe3ffc13b8764807b004c08085151ffe1d9201dd31110ba173a017d1591e7613748aa401984fe0a9484040178d7a1b2c165401380da004c3d887b30c2227a2009c0131446004c08489790606004c092810900d601bc18d8013005e49a411d8a39141a042400b806f00e200ec352870b25be004c11d8a390032183401f4019802608ec51c801900e2122c304803e8077004c4cd806f0212005c1238979047628e4b0b8a1b0d0608d4876402f80260064038803b00da04cc340802f144628343418a1b043219e2017c12b005e1ec44de402f83da00bc3d88956805f1ec40f6810900d601bc18d802f002600f450189ab08064352099c12b005e04cc0fa89bd03da255c9398a0283eb04cc095802f00261ec44e081ed12ba49cc50641ed821201ac037831b0026096c1fe9610826704244b9801302121ec44bc412b825601b400986110f6200fa095c06d005e004c51187430c42186c4e789d90dd20fb449e41138daa1402036c23b00d900ee11d803b00db28a40098112807700ec306806c824b1edc517406d8026288c01fc7bb13e500ee3d8860d0f6627a201cc33f20e500be4c380130f62262a00ac0150c6a18e47d740159fc218ec7d84013821201ac037831b002608cc084806b007200f401f8071002a26ac01d90d500da00bc0998787135e1bbc1e88551137a3c64ac8911080db00f40098015021226ac01d90d503ea08cc3dd896b0f0e1af43778793137210144c1968902660c7c4d495cb125900ee119806d00d601bc03889df0f76280a017c9830f76261a00ac013007200f416189570466004c01c803d05861eec4a94013805e08cc036806b025607ec08483f724b60fcc01c80150026258c4d48951124207bc17f83931dfe063c04f822b134100be017803b025601bc03892690d5500ee0fa8109002e00640388343005e01bc03886a4805f04ac08483cd03ea049401792690eca0e2401d899712e628440eec4070d6900ee09581f502120fdc92d8125046601b403581fb00de01c401d81dd12de25ac4b889170d0607bc84c41dd825607d4092823303ba1eec4f141dd82560fdc1a083cd005e49a437e803b04660b6c3dd8992807704241eb402f83ea04ac08483f724b6005c0378125049208cc036806b03f60fcc19d80150026006403883ad031e0f54363871101ae12342a781ed0c4250fc2e2855303ba00ec01743d793560c0c4a6403b846600ec0f787b713dd0e360d281911ddd00ee3db8942805f00ec017803d007e41c41c690892342425483f8f5f1f4a011c97292fe83db07d4095823300da00ec01f807103d90f56119812b03ea01b401d803f00e2407c0f6d5c50e7207b21c6c10920563d5c8168d2f05a625aa092c109002e01bc9089617048e0de4092412f8cc21462095c12f0f0607d4095838d07f2407c084806b007200f403786cb13590f3e3c286f107f10eb630d81f4825707d40848017003201c409583438e164b7c31182198c42122a0e5c7b71a5e0eba095c12f0f060424035806f063601c409586a7002e0e3400a8339048e01b41d481f504661dd401c8019007a497c2a881fb07f2158c163873b0d961b542a985570f2656b40f1852303ba072c1d68219141219bc50b421986860862097c12b046604ba1c6c06f00da04ac1d481f50212005c1c6933d065e107c3858a6e871b08cc036806b03f604241fa925b00de04ac1d48039007a00fc038838d0d4e072c1d683cf211641d4780909f053619844aa43cf80de01b409583a902120fd492d823300d607ec038838d0d4e072c1d68455007600e401e803f1f823c5c88390d3034a198449943ada14a1154886438d80de042400b8247025607d4038870b0d5619ea095c12b03ea01bc038842524221e4c35286bd0d8e1d8c94b87850ad24cda095c1f5021201ac01c803d00de0e34215812a872700ec01c917282571e4c18d86bd0d9604aa1c8c74526510e360fa806f00da0e7c3b39297002e005419c80710c461a940fa87750212005c00c80710cb61c2c96f859309150d06084828104fe25320fac23b03ea08ce119834086fb0d2494b4341868228243db8a0286830424036806b00de01c41a08977122e1aac1be92e312c90df608489730d22)) (q (ReplayFast.packedGroup 6 0x25417a496192c23f3a42fcb7b10be2dfa4b4c29b0fc1259e0218f54904f0a6c4134965a42e122c232858292c7020c050494f86120c0c4a74115822a052a4b0c4371fb5257616882d51e911fc607d855086871fc41a1495ba95e525c25c858092af1c847a149558e423f924a9c03725ad25463bc86d10d821dd430085752619253662e84071839251635f86cd0a01250e1a78056927f3c240cf9036927b0d4439d48e5825a06ac4724939901214cc2978c82926b4e0c53a83d1147d24ce0cd819f1da504b6942812c800f0b4c003492f88a611547e0492d94ca212c54849279d923d2c0cc8f5a924300cc0708199209240f482584dd04ae546248ecf171f82066482140a1aaf6028248bc3492815244e48b8921038615d44938775123a19340b981fb0b4a07340e7807500c603dc36586c90d8e1c2c3e8809b265615a44894927895e188c2d286210e16124248ec91d0f0d24863c2891d8d7a169248bc6110ece05c43b185a50e164cac0fd41099f7e3f1c7dc8edf1e9e3e7414d810892271cec23383490cea4a5a3e4d5c914921f245278a411486212c51e478d91ea240441e8825109e0a0455c8ab706061e32397d68b0e5d23ae3d08b088e5f23ac4878327152a294493b920d064e2a544878773063e551c1a7834915ee3434b7d86050cae2b6c4048ae50eaa155439e872e91d72bbc48788eb064e244c54a8a5124ee483448586190c2a186c5658adb26b62c22489c90f064e1dcc54a8a5115ca49dc42c87a71612188cae48acb14d61314b818af68f93188c52343358e661cdc39c955f06690a8e13f83d124ee1f24151490f8652243c55287bb1551243e194890f0c222ab2488cc610d4e2a82487c3290f4a2aa2486c471005923ae4758329064e2a24206840f068e572455648eb864e23ac20384092b922962480ca8b15222a545468a8f152614bc35348f594c6299452e8a5f14c20fc453448eb880e23aa478c14b03c923ae193840b153523a6389879291b71554961968091b3196ca1e48d78b3241f209ec73702791a560258694824f129409348cd8d9a1b1c29148cb8122025c17b48c7a49209b400648bd8a5631aa459c71527f921d638a8874915f3e6c81981a51de9229685c8fdf0322419a19cc02306712286104824a913f42e431c915a8f3f01ec09a879e913b17d48e886c32a35226e0f280d50c492266830906309ba3bd2334c5fb0b7219a241bc533106d225e0cc81931f552226079807e90db047443648858b5a155c5d592bd0b3a187c98c487b88d25124000927c90f3013402783848673008419c4877809e09b403f487581aa4b12437c11d0e7621b6975818e90cf0c940a6441985321062402c6fd0df61bdc5c2454d8a9a5a3a3ebc7d71e0a429c0d88faa8faf20140d387d690bf2e542958b8290a718940e6846e909f14cc2948aca907b2bbc559852b15890cd619583350ec920de2958b3890570e4445e917090530a7c413c6610fc120960358c4118c501ae0358c3f0a5e30f2410c8210e421c748364821a09a1c6c8284419a1b60a6c797441781aa51aa0dcc6c50d7a06e2209c41718d230942098b9a882f105c5ba841917fd105e20b841516dd20760bc85550299206e85d86612161206684e9077067e3eaa40bc8150c7218ec8ab4815a16e18d485a4813aac2558c0c7481192d226440ee89d6901f1b141e3480b866a0d6a403c32907e64a82402cb511fa1200e9cc91b124cd200619582268fc31f845ac87a516ad1ff63aa823508f6225c3a547e18fc22d5a3f1c3950ec91f863dd8611169515f639d857d08d200023ecc073073d1f5e7d581ab1db51f469088d710ec91f3603d93008f7b09cc13c835e8f57166c11f91be8f3f5acc2bf47998b5a16ac1d7422586a60892143c285050d126e13a827105850036006835b0656091a09fc045027e126c95d43ad8bb61a6464584d7075a17bc183479586120bfc5c042558d7a09545f4476d915222b490684f684ab1ec43dd8bed239e2f5a006c32706b5001e12a88270fce02fc0038009001918b6316961a8ebf0f4c8404753898617942e4474183e63582383c1790d611a7634e928a8dff1eec68846e98f623442373d29502f2405a153c6ed1062220404f82a68dc7103cb3f41f9881e4d6a0fbc1f703f201fa36ec5430ca51aee41882a08d6b0db49b946a78ea211ec38084c50aaa221428743078d32147c68f401380260c1a34bc01310291a560098b9e8d27004c405468f80263392344c01311ad1a1e00988c68ceb004cb1445658026159232ac0132789150e00985428c93004cae346378026462a316c0131ffd18a600995c08c13004c45241878026061a303c013294d17de00994348be3004c97945d980264e9a2b0c0130ac1175600992a88b6f004c95a45af80264aca2d4c013246d168e00992128b37004c8f94599802647a218cc0130631162600991e6855f004c8d6402d802600b203fc01300fd0a7614e82af2256137489142af89c20aba14ecf211e3e136c78e4299853a0a6478845458e8247722a0c6570e8a0c8447342498e261c2c12443b188520ec229fc0130972483a09dc1530275030e04180db0fb61f9c44680a501860c0429c44e38dfa138a29dc0352e1914de3a688d88a631dc48a6422b8a5608aa290c525100d147e2f0882888c71b24231425384a64efa28dc1852cf1) (q (ReplayFast.packedGroup 6 0xac984968b2a72201430080590e76154c18c80ab095e213c050869915a62b0c571903f15c112be18384af11ca1c6c4cb41678eca1ddc3c981e50d7a1b1c08b816726761f8c1bb83fd0ad21e121e2c06300ea16fc2de95430b4a16a448981cf0d7a1b2c38582c70d4a1d941a9820507890eb618383ac93d327a42b48575128a1cea4f4c05913d117a60d481af032e3e621d6c6990bd20eb2547c135257a00848ca8a60951b3cdc0d28fda949f2a3454781af149d2a3e77f81b7212d2a3688b908d035a3c6253eca8d14fa3b540d58fc2951b423477f81b11f49140e26386ef0a052a2e924835e9513409c8a091011f0e001e0a9800694fb06940d38f1882271b14089444f909e112221cd441089e10e250dc12d0b6e594c1ff4a15942a286c799819320bd29e60d181b71dd928560ca81af142929d68c988a106bd288e1c68a690e3e288a539cfe7034a3d12518c3e907ca2cb2517c1af035a3cba348ca2f0d21288e5118a731f450e36518838d03263b52539c1a51df929be180912c94d3265c5338edf03263e72533c191034a3bda4cbd0351e0e06644cb4a638d7e1b3427e4a618d7e1b342824a5f90020d7252ec57527e524362cc890d13112006400836294b3432c8a981ab1e81293e0d58f2094931a642f48ade92bf1b3c4af4a4785b243aa2f7c5d30c010c1e28f83070bde179c64545898e6e1cd42c44a3d833640e251cc19d206928d608696a89467217c41282190812447a003c36d000d259e022896692670cac1af41699e3e06947e3411582d20452015d2e10cf2585c245802b048d10f621e913e8493080412448e591da3e840c98ee281533ecc83d8f0b214640e48438199015119463288dbc825b239409689332cda3e42518c38d1f2928beaf78f35034a3f62514c1a703563b7a1f1c3e31555288e0c881931dc928868e98d872dc236040c88d84943706b40cb8ef29433015c1a789de84ef09dc4444a178f622bca50ac1ab1df52846785819f2071283e78381b3219528367188e21034637e210cc21903e9282ea5e88cc94133b7c0d68fe2933f3f1c0cd904c889311244cf49d9860610241e9910e937b0d7c1e245f78586280c3fb4471a7d6153c2a393ff00c61bcc16189ef0592141410193d508e208a419685f6899b1ddc2158425137911869ea955908c2168c26689d8878b0f141fe42cb8d7e1b3c165494392864af24d6c84f135a2402503cc7f19a231fc2958c9294071afc36782c88fef05bc08887f700ad27feadb80b493f33f4c0c8905a93e7530ca1f95f693df1b0c98949db8d7a5a324c9c9ef1326276c76981b71f65122624489ef93de06ac0d381af1dc527beb0181a9035a3b62244c99313b63eb42448fb293b706d4afe8f0a93273c0cafe8fa88d2342bc7da81b11e191a2e348868b193d05760ae899320de06447f349938352065c7d1415d932640ec0ce90d082b305740ac484f907a213c2978aae895f276c7da8f0d033240ea160c4af09210ac615882c093d34f5427d49e383323c1a4efc16f2579113e227843d22752776379850293b723b47f381a9035a3b924ecc63707f9275e17882f7009e1b5414682911311166e2cd8522939f1c4c96240a19f0e3f8c7a0906b204e021c05049c7ab3240224e2cbb10a5e2eca4e0d00f22620dbc87749bf8d86590a4dec56b134a11d24c8c7450cca5a8c45c493992720eba4c4c02d0632119a27cc5af0e7501264c88fc7224e012482641fd83fa3eba01ccfa50072422a19fcd6509f2356a0fed0a1067e41e20abc9891f5d0126024815703f926e613795bb062926d615a8314933300cc01b80311db9126611493cf133103b61ba873b0d9e1262071c0e301d9259e024896682b305647c481531f4d26ce5dd852f177103a62b6837281c703a407140ed81c603b40728f0693631edc1d749afa5aa592c3f048d380020b0c6c68e651ce620a471c449985ee234a119c499046526b64d6913b20420db487d49ad935a40441b49004935b0dac1b790f09357188c92242e19fb60b8481049a98d8a5c1a2c4c11f0b11269632e927c930b01144c24989a10a428481a80a920f111264c49135089244224d0c2090059267e84990a1088642a24c0c0e91301264e4c98fae93373fa48038f8b1ffa02a4800415d82ae0572001c3030005265e7d78577219526464cb89909333197c39d4997893e129c89249939f4a1c7c7da4989888a113c889487184be506a01ac0350cc2128c4384341868249049c94985808e010c7a8481b903641da2cec1d50b39059e0b383a7134e052a0acc15902ae053c7f946b58d6a3f1a041c98f1306261404180a1131122260258888932344b42519120931f3c1c38d8f0c8d6b442480686b521d1039e06d80e71ee5262e137827506c503ae791871b1e3d038e4c580e301d63c7a4c5ceff01ce424a06ec0dd1316039c0708ec493173c1c06d8f6481bb038c07580dd1d9d10e68848439223526267fc871b1ff5261e81d871b206926167b2871b1ecd260e7d7871b1f6905760ae81511f19260697292b11ee525fe849871b213125ee7e5871b1f8d25e6137827506bd25de7e08fc508723e924b9c7bb0f6227d23d4c7a914621e7451d497186120c0c58947a98f361ea451a496f8f2a0c0c58849639f9e3ca47bc8963202125b6225909a92d71e94b8d42f5962e1ebc58a40958522) (ReplayFast.packedGroup 6 0x643bb8789009215b448b84d50cb648445f8869f257a078c215842500fe231c06c8463075a19e4472884e89ab01242b6891700321e2430d862309121d842dc87c109aa113a48bca35175623d680f86c7287d113e2a3844e89ab1e242dc86230a8e57243b085bd060e135450a956f03ca260421286a504da19e4472c85f00d60f4cb7f488994a6426a024c0190f1216e431185470c3612243b085bd111248440e780489113151c30d80190f820126024844e8f83151cae4861b253e07240e681cf0b4a01d406c82a526b21b2412683ad146619e6544912a891316fc3bb876509124844b0b826b0cf215a4a9a94292a7d1ed62d488210f82245a33cc4890eca1ddc2df865b0c0e19e42de862312c912262dc80190f6a122438ec61b2b92180499c83148c0f4af41a6805689f303e401f448980321e242df85bd0f6a1d9413a88890b7250143bb86230c36572416091db27d20c6c03184890ada1c7421592c902620d3427c44898912181c524884f089a454a3dac5b900321ed42bb86230c3657242a386011042244c3c385a90d7a1bc480f8793084a239448b884f11ea29bc3e44917832a06447ec48e58c46151c3e087bb13291f0638d80388f6b16e400c87890f1b188c30d85470d6a086238fc193032e3d0238ec1e5146a2eac08685af287d03ae075871d12ad1ad61838a488d3310a4152467f80d201942e24607931e261c4c181991492213c86544d589aa432a290c97b0e3a255200cc611003113363d88b0b0f6a2bca00cc019039502864278a490141006600c8577099a05bc3bb852102de1ddc4a1898d06aa09d41cf933b07f914863c286bf12850c061aa876484330c0410c44cd8032184431185470c361ddc2bb84cc89ab1c8484b44cd82de250c35f86cd0f0a0eb473887211d7512be07c94f7007d02ae0558a391f5d119e15d95e686031c841804461897215421bec73b06fa1d9219cc65b1aee055a055c0ab02950c0638d912e843344ac38e916683eb2c544b885dd12dd03ce079803e82bb25ec38f895480930c1c024814b0fe2051e4728146829741ac7f1819121950426a6f8dd4815706a40cb8f9c80931c847e44039904216a44cb81910e3a3f9200cc61b0c4616fc2de85b9079a00e405580b900321d8443b8049039e078c0f0842b084a1e441fc833b0212176c2ba814b17e21a7c03f414b82b2151cae4814b14d207d20a5c2c1062a167c3c6885f06060e34493891d1dfe24847d24109ab920c542a3859f12ca19fc3528273029604240fa815d14d107d6ae483150a8e23d435a83010f9105764768a3882970c543c6885f06063f22024c0ab0b7e16f430d803900321d8431185b90091032642f8085843207d4523911e8093484416087930d8e1b2436586bd10ee02e42a3861b2b921ddc2cf8315253e02a43c285db0ad215d439d84670092077c1c289ad14d2217c181838d123a10ec8474049a6d6079404d81170cea052a00cc0b90b72188c2a395c90b7e16f41e687770b3e1d94157929f2c2e01242158425062a0ffc1fc88210b52055c1a4839b27aa1cec03f8569129e006414e808512f5012631185bf0b7a1d941579617058216e494f80b90a8e57243c9936b0d7a1b2c03f803f04a2038c2d480a90f0a176c2ba8048815700e403a80630156078c0ef80c92422162499587650f261af43bb815d07fe0fe448b878482bb1e4c365933b2caa4da494b40ab80ea00e42dc86230a8e57242de80ab0ec205740e78791062a040c05b8025004655cca9f84fe82bb01d43e840ab80ea00e42dc86230a8e186cae483cd0eee167c3b280ab039e10ac212955d062a00ac1ff8103013a00642b4873b02af1f04290871d1cd90066ae483150a8e1e1436c8157109e240447a87c9061200648958aa3154a177454e415782ba1c747e440ab8f261b2c1e28913015359541ff4039ab92188c2df85bd0072012c92281e303be1e4c35e86cb015201fc01f8607058e09cc3b240a98c4648443c986cb0d7a572492285bf00ea03cc163824926561d941a9839f040a0e1a01cc699015616fc2de861b095e21dc3b08681052e16e431185470eee00e40f087911516019c128869f04e6055c3de968b0e6e18040e0944908c200941d680b501ba02a45114157ab9220144c28159084a10ac20282970a8e0f343bb83fd099a158c37887851f6e176c2b4873b134a0c7c19c84d5016a1b5c06e827b132229a44b1845302ad264642f806b1366281cb6187730db621644c883bf093e136422e92d6951721dc34484fe9447213c05040398b7e16f443b87610b72188c3bb879303ca4dac363811700fe00fc0a5827327c2151c01c8438932f41347e38191212500e64d98721007225fe220845322091a6605585b9253d12be2dc8765253e188c2df85bd055e585c16085472b921ddc1e2842b084a12bc128839b04ea0ff426685630de21e142ed85690e760ce405a80dd0b520126511884f11ea0c0c02445a9a34225fa257c07f252e5a2c4b943c58eca16fc3bb879303ca059c3638117072e052a055c0ab27b21d8403a861b2b92188c2de87770fa210ac2128791078a0fdc37887850ad21cec4d2957325ba1a921e2c76100ea16f42dc860107fa259499584ff25ba2a2a054c30711ca02a2055c765078a03640318075052e16e431185470c3657243bb859f02ce0784215955d252e)))) (q (q (ReplayFast.packedGroup 6 0x217c03583031e36423c0d2897682cf0ef43c385ee8193000c0ed87930d7a1e1404181c303b21d840ea861b0c4612f42df80c880d701ac204885e81931e4c9f992112b921ad490f80dd020621dc064867882470d241fd40838106000c0ed95c90c36048c04587930d8e1b2c3bb928b0b7e059c08e8765015600640c7856925f24cdc39d839f0236081403a956682cf12d404587930d8e1b2c3bb85bf27aa04743b280ab023608140c795672aa646e40a0c075073d048e041800303b61222041c0030106022c0ed87930d8e186c3bb8123023a237c3009343031d048e0ed87930d7a1e14ae4928b0b7e02ac3c64083800607640b381db0f261b1c35e862324220b04ae4861b03aa1ddc2cf81410ad215d439d8765040a0c7c06e896702ee18043c383cd077a0d241fc886d052e0d94091884f0106110417041239332201409187bb02f606d4220840902b62e420daca8d216905ee62c8c5118c21a9c62341238eca0e2442f806b140e1c644d9871b04660a0432b8745076e533442c8857230a495c420883f0cca0d1410a845d09b2048c96b41418006076c3c986bd0f0a4a2c363862324220b04ae4861b02ce07543bb86b50f1a05044c98106828326d40a093d508ea0ef409541418282432c870916122ce409c8b18f411fc6125c4384141909e281c38d8a730281059e0e180038c22000a0aec1b50bd206748184117a42210a44e740ef94a6290c1f38aaa81c70e348b940398b52208401c819102b9035e28385a481a7193c2bc84fa815b1cdc39a85b6814b23b40a38197035a3b42038c6f313ba15d4280403f83623bda015c1b3036a3bca00cd5c30f25000e00181ca80131af4b5a4003ab9216fc2de86230032497c3bb84450012153c001802b0af215dc2b68a63135213ec303873b0fee277c4d580ab26f61abc9e582528057000c00484452b9216fc2de86230032497c01f8791084a00acaf485bf0b7a21dc3b0925f00e20d8c5af827309fd01c62de87610a9e112484d817b138a0f841f1402b8a9e1d949fb802a807f4dac3c99359007e01fc038876104e60d8c105816680e3153c015c7b5020d000e2de86230012153c2df80190eee000c2bc857714c6250a001c5bd0c4600242a784452b9216fc00c925f0eee00ac3c881e103c610ac21283ff07fa01c43b08877014a57a400140a5857e0acc1af873709da13ac0e04003aa721d8419d93cb0b7a135c3bb80e313d21cdc196800305821a94033890c80e3497c1fe83ff079a16fc2de85f30eee1d941c482af07360d24b0b807f063627a433e88110672208415984ed02f2086449885df129100aeae485bf0b7a497c3bb921126d61e4c160803f00fe1b2c363802b0ec209cc4de80a901a6035c0f2811702320cc4486402b8f261b2c2df85bd26d601fc01f95c924be1d9413883c50152034c06b400980ea00ac3b080a500561114004801901de018c03a95c90b7e497c0f28425015a14fc07c80710af215dc27d40ada7b21d8492f8777015a15dc02b89df047202c4129d09b14a628c448742398bee07fc444890e83ff0bd452740ad8ec201d492f80ad0162297c0b3d09b126a05660bd80d9a7060f9458d40ada4be01c60968106805716fc00c87770eca00ac0f087930d7a1b24363811906ee15a42b584fd01f61412015c77700321d940568445001203bc03180752b9216fc31181e50f2210ac0159309252e0b04038853f01f20c544f493cb2a720cb448640ad8b7e15e42bb860714c603ec530407180ea57240f2842b00560b0494b876500c616fc92f877701b246640388739285224349e580ad1436041e3dd8a1681b301d40f2842b252e572401584250eca018c2f9925f0eee167c107834b01b202c405680fb044e16243da820309da24043e4821905462a8c55285df155503660f284250856018c2de87770b3e04b408185b71202149439a856908e21f241518aa312222a7a004c0750032059c3b08009014b07843e840098eee00640b393d914321d8407780d900c601d4ae485bf0b7a188c92f84d703ca1e44215842507fe0ff437980b106761a94004853f055a27a436b91af25b90026001828724920b1a001c66b052e05643ab877708c60ac42238009061602940ff8002814b095c26a4009820e000c0ff8303001250ac4978fa680131fbc3fa88230fba207c11c93890012029478741ffa1a63f0448e8f1703fe1f7c29d4003a1c63eec7b480031e25041e26a836d10a2094c083810b1f251356228845320fd111e61092a508aa266a0b3c0ef00ea188c22381e102cd03be03a85bf0d2a078c0778489adea1e4a223c76500c601d4ae4925f0eee059c21584252aba268c015824d252e0ffca9c93cb01620c642db44458032169494f82778d921af407f80f704ed0dbe1b6836f220909de52e930c82971134223908a815703e48ed8067007d028678381b721510126055814a803318440e584890ec216fc2de85b900321ddc311861b2b92151c02484af0e3a09dc4c6831527d21e2414b921f2422078405087f72c260eb4227884f2196454c2229140889f285450890ac8143151c06e812d01410126ae4861b0c4612243b085bd0b7200643bb80490aee15a430089130f0e1bc435e86bf0f26407c39d8425089e1a7c96e8801134a122a227d32b089e02e409640498b72188c2a395c90c3612243b085bf0b7a) (q (ReplayFast.packedGroup 6 0x33ec96c8c62850f34840bc8c68849b021406b85f5079d03ae290832d01d5081e2bb808581ae0214a2e81cd05e2013ca3581c3049a18943bc82070d92546a126d45d039a51ac42a8715265a1e141ff423794161892042c08501ae070c11b86250ef2481450c4237810a035c1e781cd14161dd450c42059a36179464b408581ae070c0428625253e01dca8d855909a6160a042d3e701ae51740e181cd0392186494f807500c60be40428205079e1e1405588530b0607042f884fd0eca4cac33b8381082612d414382152c09081617485030409021635e870d27e61e14152824d0d6a02145328085046e346c5ca8d4d0bce021206bc61b253e4f9c17c868b122615d406b86008d17186c31180030b3e48442d293f315de33ec68d8cd51a86325c3a8847b0bca236a185c8790615036e06d93d68d074cdc19785f08cfb1cd4a8f80008cf3000423489448be317c41e5466badae15fa332d113228e10dc89a4629940624f416146078e6e1cd42be45f78e6e5b4c1b04435ac1a447c21a90968b7718e42dd45e98e5243644b48f2c8bc70cc41c045df8c5620ca2ebc6351ff116ee31a903482770dac09d45a98c7641a2092c08b024915e62aa8752882b2d545908415164d0c5e5988837169d09be78181a12061080e13782ab24c646c418b8203237d15aeb5e951a811f15642f9808e8acb1bbcb30453f8ab215fa29dc0fb27810b4e15782d28a0f1e8465944fda9562bd227dc789079d13ae1578d4e89d313a468e43e3873a0f8a077c0ef14a628c203dc07b2d8913a631786330c5643221e7c96b079d13663c0968e806b000401a84b11c851356475880886e320246398371186d0dde1bb85072c3902be057890c896f31a41b88c24896b3f7c83381991e75126e2f685e11a61122664e85e51a41120664e809f16a911d62f085eb19190b4e658852919d10856169821505a20b547634215842a3b32169c47503320b4c16882d51eb10b4e7ae82d3208111d64ae8fbd05a63d3221ec4b7087a428a238c00109c2136c6cc446398c6102c6a7428b937e0b1c1458988887b12dc21e910a88bb000425184971d6d11263b09492888f3aec31d8e30888b2e1c60581dd19c50fee3a786e287cf102c34d43e3873601fa1e7d327189105f600084692a0a38d475e8d9f1c2e05f46fb43c58e1e5872079c04b01e50ba6263807085bf0b7c17486d6877b1e94157c7bb055d0e368318f3703323f6a1bbc6c10da214021a2c45512fd03d607a846086731eec3d28af4866b21cc240432d83322082187c10b29a50c2e33a838085eb19344a842f38ee2597a131d68b0669026604c8262829f053ca1542e18d8e257a133c76127a5089613882248493099c124403d897200f2159c40d10690ac63bd8628855f336c2958c9c855b065c0c98d9c846f08dc5cc879717350a8e3dd87b70f310a1e1438b7f0bca2e32143c5eb0bc22df211bc7a3046d094eae887a3162908e607f854e846f1ebc5d342338ef64c8a10fc77b077a1a3c39d42198606217a10ac2d31e29082e38a969309d1081eb498564840b506405441ff8bc6252a0a5c68b0295078635e86c505e506ce188830f00fd05760d9815d03c23ecc0ca8fa083c317a40d18f9082bb06cc0ae81a7147906ce0d98fa90bd23f5a0d9c15d215a064482f41af836606540d78e1483673a5c0cb8e068143296451780a0828f18942f98546814b051c05281e11dda06cc7c841e18342067476941b5836a283c7d741b789a256e20daca09034a06a47a0417b80a216ec24289a082d306dc0d18eee8057067401541678046081c357414b97c6328a092c10f031d01ae4b6806a81cf0394073411b879e0ff2069d21b043d01ae0a5909a802f005c7ce8a672069005e00b8a6703263b7a00bc9e31f5d00260b4909280071ddc00180090aee046c00b857900d618442bc816f021e04d4045857705f219fc32789ff2b7a520cae186c30bae076c97b969680d716e42de806b2b8652d200bc11b001215dc00b8579046e034a091c7e10d062d6a08dc6110396000c004810f02de1ddc00b808b026a50bc46f86070fee049430d818e81d3202c3b240178006076c07480170b7a00242dc80030aee1ddc90887930d7a1b1c38987851432487c0e181ff020d03a600181db00121d943bb816f0f261b1c3034017800600240ed80170ec216f490887930d7a1b2c3e8921f1835005e2b687770eca553400b879301d253cc16540e9893615b40b7873b01d20d341cf401789361b1c00b873b06ae4f3a055c4b5010702f4aac85228033114c89d40098c22072c308801909720024035c62327fd002604180190eca01ac2e080030eee188c0ed81c32b92151c3c9925f001202ac08382f514f902ae1de812280131b1c9ea873b0ad20022035c06b01071d8400c80030c46076c9f587d080d7006425c800303aa1d9431181db0a8e51bc9f587930de6276c36582c704920d4c1028387252d0066001808300d6076c00c9211265656f200cc5bf0006076c3c986c72422020c3b095c90c3601ac25e87770156046c9ea873b0ad2006499593c082371e4c08d820b04e61f42064d2112e321a62035c00303b61e4c06496f30106000c0ed9211097a487c001808303b61e4c35e80c90eee1b1c2b4873b02ce16fc311921103b2572430d81c30ec212f40ea859f020621dc1c289ad0872) (ReplayFast.packedGroup 6 0x4cdc0bb821508aa083a1dec1891139083e2a983190b9e55a4454820f0d750eee20e832f0caa4a3434143b7914e07cc69f401980320bd21a0c5c9032e174217ad20318d1006600c8146826705e44f8401987a60f3c099925f05ea34046128c9d080e006414383bb1a41006692f80550c3217d444e92e90a7e336c2758547242e1e240ec954d03b6070c00c8f6285eb0f3c17a80550f120cdc92f9447289651142bf42f5a4be17d417a433782361e22099c3cf00aa497c99787630ece1a041a082f5050e34842448d011a9e32745ef85550dbe0c8c97688a9115a20c446288bb101a483419b963326a60edc5aa8b9b080a10fc13d86b702661c8c6a483bd0ea2586433843c7884e0a143d596a4868322742fa91a90a7d04d6117874a80ab015400186230b3e04d430d83408777155401d432d8c463352050cc631a3605e40504135826a0152050ccfb1a9a318c68d83dd0bce155405085ca840f0cb4103405580aa051eb3e83ae80ab167c02a80030c46186c1a0814687674c54256437d898a0b9e2aa82e6868357245778cfb19aa346c5ca84c50aaa0d0421292110f26350c35e875108f61e142ed88da8683318c06f817905d30a042049168855f2b545628a91154a29944258aec836758ccb168b6e8353305c5c68d19109633120a3c055026b186c311800315de33ec66a8d1b1a9a179cb4083e901431f1447e85451a75023e32a933680ab13f40d483cf014201542df81b316aa0d0404781472dbe497c5aa8d4f0612122424096e5014a3c8409a80b30629051e6808d210aaa2d546a7830907ca31a413f828705d1023e6a786190be6023c0a382af09023bdc38f8f0686831dd468085db0bea17fc6908c9d0aaa1d4c45488ad10622034906965b17360cdc2108340866f31a4143962e836706a41e786f10f0a16f42df8d010bea17fc3128d21193a15543a988ad241a4d0c69089fd18d20a1c1e984ad2c6630945cd842703650cb6b39967a851753fc71041a9879e06a414593430f4a0f945a7428b8f4a037a0d4c3cf24be0cb41e7828b0b7e028419b8421268606a21bdcc872cb62e2219bc77500aa0cdc1a081a98f4a33ec64b8b95169e1d340d44341a69a1a4c08c889a866f0fd49bb432d879e497c14582f58f4a0bd2185cc51187e15e462c42f599f6346c631820508c64b620d9c0d503650a2e15280a181422bbc050833883531f4c47f965a814302841e7828b19f6353c17a83d307c20f940d442f59a3615540bb82f518c64d0c5a7925f192e081410a875308aa1104454853710621b9217acd1b081622ac92f820485170f3c05086250f4a3404690855505160f4c1f083e518d22f7cb848b54851734840ec81db02ee0bd4634934316aa1b84184830b0d7209f42e88b9b115222b442a825b110220c4406828b04d206340f68489193a1204196916d0882114c79e87611e4d0cb65aa8489193a120415084e70cc23502185c17705d3497c17442f59a4227f42de85bf02ee497c2448c9d0b9622a44568831101a4834b19962f17362d540d9c71503664cb2174cd210912172cb358c9c83db17fc28141a998c62f64b848b4e814305dc30c8189014227b467d8d4f08c6318c0c3874d0df21e3c1e9890322ea07b41d940a1831202843d28c6881430f3c30c85d30ef216f402a81a928de0a2c2b287a5019a0abc0508a19036906a62e983cf03b2076c02a87a505d22e6cb3989d90606447c847897f035255347e242e9a8d64742145d51501f24a0c9e04277915e225c78281911db503ae07192a508a23e9c7808199205d01569f68055071203ac00189130b4a57245778b951a9a1c2c1f48d4304ee10942158c6303ba307a13bd29f01d6169413b891327ce023430d86010d1503ae0e780ea82f71d342a6861681d74a7c078806300ea4f9ca2e808d00aa1d840e182e90c4a282c0bd80eb0516093639c85f081d70f3c126877505ea286407542f58f1215dc075c0eb09f905ee10582f10e2a01b417b86d3051a0c6439d80ed11424a5c1be817b06964c2a174c1c3054b22741e7428b85161cdc249428b8d064be494b424d95de33ec6a78c631a362e541e991d480ab073c02a422980860d0206fc3d318c5001e06f8006842b2bbc68d8c9711862d3a065d1c70195082623d88da80ab023402a41178bd2443a060d0591fa20664796405584524a7c03a945d00aa070c0e681c90182000c31180c92422045c9ac80d199f633546318c1f172a212c6a140c1a53e08a4104807500ee4f9ca2e8055038607340e48625079e1e243c393390aee1a943628853082e12141e380d101820c2c27e821508265812114d29f0eca0be210ac215162a2e52104c0550386186c0894207973610246344113879e035e2fa856a810b3cec0cf906680e33c947e6819920a50156046945d039a0154178808501ae070c0e4929f27ce01d417a82f906f615dc2b480710bea189442a871504164cb41fc9433234e1d92038c2f1009e16dc178820900e24cdc8e3883a80e308241ff83fd064e028a02ac207010a176c06b945d079a070c0e681c9049a1894505929f27ce01d403182f505f215d42b480710f0613f43b2873b065a044c8db8385054a178c02a83f90cee08a414541138826044c6a782e91a350cb60318293066e0eec2ec932a822758143908451227501c62ba8601098e01c408980a885d3))) (q (ReplayFast.packedGroup 6 0x181402a421180aa05ec10787b1186631cc1ee8ce91ade11ec3808751144e28ac3ab86051a6615542f384c52dee2e5c46d88a9114e1f1444388c5112623f428788f30e9616442a284a701c209640aa938a841f05ec3cd87a519ce35b463880550c0a34c409987c512120f9a0bdc17b036607a63748d1483671e6c0d4c7a51a1d05ee02a817b2e2606a46778c771af61bec3028d3702f2131409988a9115a221c9069637095a13dc5d38c3b16ce1c3c213916b048a0a1423b872b05f506a6b89860503121ec469985e72dee1f1447e85451ac506263d88ce882f701543cd817a82ff1e94698417b82f61e94638417b8c0a1e942058ce702f634c206fc85d0265015600c862301422b5400c805501be2b142128aef02fe5a1c0d98aec81bf02845528ac515aa006402a8aef01be2bb40d48189036726c43c9861b0ec61af456f86810f0a23cc2ed81e8835310ac216892c831302840bfc10715dd04e63a89399112a50ca06fc0a115de2a9400c8055048610b453281070c362b7c56284c515de0c0c14086fb0ee6497c559883d0dbe26c43b186810e46234457540a18032188c09c83af0032028406f861b084a4d0c90891f124be1edc67d8d1b172a33546a18b4f040a325c3b887032d02196413e9601115104e600c80a101be109402a87632d3648443b3868104f204e4a4e86a4827310943c986bd0f0a176c36386f526660f3490893432d36188c8f8861b26760cbc99b817703aa154c1c3822f24be04e42e588a9114e220441888c511260dec8b2823519a632548f28b4c8273346c5c68bcf168a20bc68b40df8032188c06f801900aa062409c8cfb181e26c462887672b920f4c1c481b28273062406f80a10032015410781a902fe006405080df0312083c0d485552b9204e20d4cc592b9206a20c4c0df0142006430d818919f631446788cf90cb21bdc108842917110846140901f24be1af464387870dbe0f341b341898032028406f861b00aa10a40c4821102ff318c6308c47136213142aa876302fe1a041e0421183120f4c0bc82a1075e1edc2aa8b9504223352150c17907a615543b1932f066e1a042ed85cb115222b4462920d2c6e2e4c4798b828313316468d8d19198a2e344d88763265e1a045e788f32476550206fc0190c36037c67d8c5119e2188c00c87731972131437d8189181e12b442c9211085a2e2414083bf19ed0626b82801881bf006431180190142186c02a8243080a10ac2168189075e1edc6318b9501be33541be8d1a83131d8c34082a10aaa04e46318b75188e317c37d8303098a1b6c0bf88a911761c8c92f882482ff0c2c0c485c882730f4c0bc813910b61f142e885cb098a176c94e817e8543316468d8c17198a2e3468b87730df61d7c18182810db6216441c88bb077e0b7428587228487484400c41e9a49e5a020d9cc5119f207745c4413985d205e40d940a18032028430d8139075e07a467d8d4d1a365a1c6a1832d0bce15543a3847b242a236c45488c50eb223ca09cc0a10032188c3ab861b084a07a44f589e719f6353468d8cd50aaa179c26296811152229c44388c5112608d460f87552422350c380847b0e9623cc46d8b970a1e164412c84a901c204e491442358c36346c3118cd50aaa27b4212832f0caa0a541dd93370632090c3398d4283d3028400c86230c3610940f487b119fe347c6118cd90ee213141508d47046a2f7419492f716a61b841598b990e260a3c9a5817703b20ff417d8bdb115108d600c862319b233fc3aa861b1a3e1dc42aa89f5084a0c841c5823517321c4c349828f01660edc15242358eaa08d420688490e950a961fe921502ee1ad414988d72ca90a86b43801883d3028400c86230c3610943bb832f0caa0a541dd928d0e7605dc18c849d048607a43d88d4719fe347c5cc8cd907fa11ec3b884c51152221c46293250a1e23cc3a582d70e2e58aa121c24303aa0e1a050c2a50032083c0508c670542124c61186231a3e05e41fe88ad241a12b2249c3af1a3e05e46a68cff0856188c66c83fd11522314b5692111a8d0a866338d1f02f20064b3782a1184612b442d87c509250a866338d1f02f233fc2158623273233641fe82a1045e09144548bc11a8d028610787b10141124e31183fc85d32e348408c16854b0064ae48623041e59dc15087b118c62f645ca8d1b0646102498742a199fe319c68f8b9919b205e42aa8211898a0ba2107c61b0031072e1d781cb2cb107a637e86f71725006600c84fc8313176c94e40198032497c10791c88033083c680801900aa353c0c48d210aaa0f3c9a18b5509020f9418482a517be07a4b3e83af042202cc9a687670ec64b04a4380730d4605c405c80e28423353c5aa8c9d1a42130c680855509122e6cb538a57105907a66a78b5506120f942408c9d0312348426184890dbe27ec4fb817711be173c45488ad2cfa2204418880d0a321394b2d82a122da14d45cd821103d2110421092291e710a9619483f32ada5b74249418983120a92249c3151e31120e26291d92d010ff667f8d1f13e233621bdc37b167d04de09b937c841f00641e7820f07d74da410ac1db2d35083e1e780190f4a33ec1de8d1b0aaa346c5ec925f2686081464b8b4f0ea60fac45488a71062211cb2d8b95041e307c1fd8b0509063352107c69326862d3c92f8c97013e346c4f682950776) (q (ReplayFast.packedGroup 6 0xa561c5882a841f083c6884289917a0b72141c2d716c909f667687b719d1090eb658d34845702bc2fd8054841b1e9459d41f78f4a2d1a0f9c7a5199507462f28217049e21fa0d4c0b72d9202e20cbd5f1035206b40cb8ef0835340bc0d08f00831357940ca81ab1ddd05fe3ca8b3282871bb413e82d8827b25c45c740af80aa183c02a8611026601540bf818903e61a4c2108143015e0ca48f78177030a34542aa8cef098a174445488c51af604f46ba94a311e504f697b832914760a3c38795a525f2083418c40af9af62fe468a8cef098a1554210828f0ee202bc2019655083605dc61d85d10eaa04f2057cd1519de2fe40e88cb70aaa1dc40d48c3b0eaa02bc09ec8a7049e35a2057c6f31a2a33bc26285551476108405996810ba2176c0bb91ef05261ce42d1813d0f3e1c3c24880af0a3624320d4cbf903a232dc51d8421065e4d340d483b71af9074637d84c50aaa0b3c3b885e50ea614ac36f88a9114e21f44408887095608ac288849708ee11e423d86a91aea1f9c8b5886518761d54127846c83531d1c2628555269a05dc2e888a9114e231444996ad03ee35d20a1c13303e606240bf814303520ca48f781770aaa1d3414a84c50ba2229c3e28893121232b414187a503f230d20a1c189035206240bf813303e601540e885e5052a0d9c656874d0aaa1dc40a187a517e630d40fc83210e8224120a1c421065e4d340a1928d056907460bf8555031204cc0f981d1052a100c20d87a507f630d20fbc32f026907462aa82950f4a0fec51281d1186907ce0c4817f026601540f982431a2a33bc2628ba714761dc46bd82890bb6179465b970916ce1b8413e83a3195a35d42dc869d0ece0e741cd81f70db90a265d38d15098a1dc4b4088a92e122d9cb818d68850710741414243851206a412185550e9a0a541968b17098a10443e98903121647b443185d10682068c22b83892df632b21b3c7a5195d0cb626292f72bf610140bb84d8851306a42aa874d065907ce0c4817f026601541b88cef174e1c2468a84c50aaa2fe43b88d7b07c20c0c0f98b6708060c54370827d1cc6233c1bd848283e72e9c6bd830317f23454262837d0bca32dc656828907c2155451d87711ad20d9c61d8755081a0e2c190854103e62184453834108ad0d9e20e832f06cd0df65d38d152d0222a446288bb06fa32dc5d38d7b06061c2451d85f9195a16e46b486db23d635d434e96fb0ec609e434081f72e021c8a1dbc14305690df66bd83030e1214ac36f8723195a1a04a954371831206a43a6817f0aaa06240998371052a131458b8403062a1e945d08b610fa61044481910f23da073c1a0908c86f722a427181a10ba10dc614a84c505121d342aa87710f4a2fcc5d087d3120647b46b085d10a8205dcac58c3486cf050c15a958a865b0a54b3f841104850a563d28ce6831305fc0998295065a1e6c37481892dee1f1447e956d079a179c1b3429582fe0cb43cd83710dd20a543d88ba2852b0624b7b87c511fa179c14a83e90a8a1f821b8c133031213142f395fb02ee0dc468483e90a8a4db447b4371adee1f1447e85e707d20d9e2a287b11ac50cfe206870326390a5626285e70ee21bac1f782950e4e22a490a432d82fe1e6c374832d0f622fd2196c5e703125bdc3e288fd0772472a14ac3ef0e4a467a0bfc055052a18140bf42b58bf216e4b7d928f072e150a150d5d1174632c4b1f8b62852b01543cd86050f6234ca05dc7710e0202ea11fc2a10ea50746210869305120cbc14a841b2b16074418c933683a355a411f82b503a20bc2185c0b701724abc010829500e623c2179c70f05ed0ba6307805482670154307813285cf09fcb04882d1146461447c42dd8f6e32d216bc7b716c50a86b34965a82f73c6c0d0904682670154308813302f6015415082d718e50a8602a817b02660b7417382e924be473c37882a10f6e31d2150c79d05410ba630287a518b90b9e2fd8775239e16e4971944f02350b763d28c4e8543315462182a1165504ce02a861102650b66536965a854b2e3c6798d2b10963062150c55511790a0e99794330b3e163a107c7b71a2504ce02a817b041e1dd42fd82a505ae03346748d11023654f4150837116c60a0c6b787010c0a34cc26281330f8a34f46b142d78bf6046c3ea82a113910a9602a817b0bf61e94066811b2a7a0a8430282a50f6e0b5a150c5fb0eea4b8c150878885af1bec69a8d1316ca05e4262876d02650a963db8cec854316e4a264283a2d64f7c23288d8823717ec08d9546841f497c10783d30c0a0a0c40487a119d22e8c6888d331962130420482e6841f497c2fd82830c0a0a843d287b7041e344a150c3cd0f110a0e2fd8775239e16e4a278336807705e401d427ba2963cb40d09058848b0cfcafa42438f4a2e8211ad649058d00ee203803a82ff05fc69b417b80aa183c0bd420f996a34d45d296370aaa083a117c57106c108461f18766841f217497641e98822232209bc40f17f904d68b58137268102ee23d86590aaa48545cb8483115202ec13d88c5026a0bea0d9c2d9264905ee02a861102f5037e06f84ac82f705ec0f481b302f705ec10782111aea33bc51b8c771af608d41178d36846b11ec38087510cb2155426281331152229c44388c51126144c28784df11e616342c887170a5a1a34278853105e61f9c14180be845f) (ReplayFast.packedGroup 6 0x64c7cf4191834a064477c41a7834e0a2215ad32d238a0bc213bd0ab04ee4172158d063033e3cda13ec27d22290a9e17f8b46854b16d42d9807e8543196c1e24295808a010c7a94293a0ba3cc40cc8fd4851f129424f914e851327e4854403f8466267c4b0819b007d0a0ea898e20841f44d480c9113041e3df213ed13720363dfc00390f684ef064c798425b82f25aac2978b3684ab3dec809800721e5093e16a8f6a8467416c7e981991e5d087e0cf8f0682cf08040b341e9881607a2107c00721e9081616984ea834f08140ca81a71f39081681a819b1f5d06162d685570b3a061415841359f0204d480e40d987a603620fec4750409032603b94788177452c89c8437222d005605d861b0176032405d8015041e07f4216842504660f4c10f80150176095412741fd841e02ec13e821f002a09dc9a191f104b607bc141831505fe423c3dd81fc84ef005411983d3043e02ec12795c904ab176c3dd8276841f005405d901f0856087c12785db0dea48443dd82552cca2f241078bd085071eec5b4427d8176032405d821f122634ba10fc0af0f66005410f80ae84ef07f45e48bad17a22ed4192881c84cf43947b7425b8f762c72119c7bb1769087e3dd8bf2802303e400884ec841b01c40a18437018107f65d6840d16d1074e0cc8fd683a334bc050415b80ea1f620a1cfc31e32066482240eb82d64af200ac0bb01d6407c37a842b0c22028430d8623002a1eec3d9849b1a1e34c4b87820f19cd0506141827681d702ec30880a10c36572431183e10f761ecc00a849b19ce343c6988c3517420c8420687fd103a5c3c2128c70802b497c05d80150193184405040158176186c69787bb03de189c0a083e10176188c48995c90a8e00546448cbf171633cc11584c30e121dc48548e2b02862d041fa8c530646102411f96c2802b02ec31186270282244c12785470bb657243dd81ef0eee00549678765254e1d9ca0092bd0aea15a439d831f01d6056c215901f10f20324198833324221af436586c903aa077c160878713120fe404d8467057e10e4106881882b7189c2a381ef07c221bc0ad90a903fa005c15f83f882b7189c039882504862072075d5c9084a4d0c999823303a20c540754073991a14a466540158176188c313814107c2244c12785472b9207bc3bb815b24f2454417e801508560e649088815257a10fc03990c9212622dc9f1801709220754862858b1ff101ce21f87bb0c6a083484a93430629005605d876304f2188c31385472b9207bca4e839f134601cc9a7929b002a074c31a85d70b16431490b84910916555c2c041d3a4f207bc3bb9095087e20543c881db2bda074a0adc3890176188c31381411226093c2a385db2b921eec0f785bf0aee15d42b4826704b60e7c964806704e209acb0b82c1043e056c31383e1104a0c8c1218445103a0a9210fd617084a4d0c999821f04fa0744141c43f01c5096e13386230c4e151cae489130eee10ac80f839724221b1c24c82c10e764cdc1ba827d041a056e8629085219a056c12d420d8c4e2094204820c84fb42ec40d90b32106096e3368d56849f0cdc3c28425260d090e203840916f62dc2116c82508122dec106d3672ccd050605d861b015e1ecc3dd81ef0c4e02ec300851f0c46151c6878caf1a62339c29483f12196073cb87407b80f608b2090d3fb02e2050205dc121017602bc313971a824302ec3d380ae8177048405080bb2a8d031603180c48383581c8de41bb98ea10245d2414d80ce01941d4887882431e9c2b387a7048605340f7877507c21eec6888a2d1a66178492f8cb1252a22a44568881106220349a18b6305420834376809f118606ec0598421051e33a43a481770242215412d846923de5934149826922de07043c185d884870ef40a641f78f9a08b20a6c14d0f4e1bfa0a6c7a70ace1e9c127925f03e60f843dd8c73196228b469983230aaa05e40fb86e7029a2d8c1408407174630dc12188c119d20fc48bc424f8bea0cda121d6a509a2133c2b18775078e19d4ac3423f90ba4d22115c22b18f214cc65f422b8a5e4d92107c75108f607e2106cb63230632c20fcc4c52d02236c4548635288507de1ed827f013e1bb48bf41f38bd6178464841d191be4dd41854135a22e001c87c40bb80aa04cc057860505d24d0c1e6822b24be473c35e86d903a20bb4121828304fa083c3b8855505b2195c144880917ea32c433187470e7e179411f875314b62e8c4538c37084202ec449832f026a35ba0e8d25f0faa18149a1866908d2512c99b824f03e607e40e881f7041a1e945e4420d8f4a08346828c110e5a0a520fbc5550f4a08345d681f7177908361068c07185217943a98217054e22a2106c3fb06420e2c2f2882b194107460e887a5197d07460e887a5178907462aa874d0ede1e946408c0b03a233720fcc20d03f21e945a041f98aaa1e945998b2303ef17941fd41f383ee07cc16b81f9120e495c15a87a517a10ad68b882b485af1e9467941f983f21e9460c42b58f4a3492127c2b5049e0b5c16e872d0aaa2f34684829518290b7616c82dd17ea22f45df42dd8e8a085c8b888b9117e228c42287532746302216ccca5117a358a16bc77119c22f1c6618c0d0cae1d142aa875528a5093e3b88b3d16862c7c3f08b35164a13142aa85e50eaa093cb4a42b596922f4c6948c1d0642))))) (q (q (q (ReplayFast.packedGroup 6 0xa0c01c84b9295d00e603b85ad007104260008469021e15dc08440398cb6197403b96f90072061c14186bf0cbe1d9400a80a106aa1f8c3c39469035b059c0c1c3cf00061ecc6b64167835a51d201cc0770b5a01dc14186c70072059c51081db0ba607643c9823680730a0c03b86c7007207640ed8a0b1562000423485d303060426531942e80730a0c0508077297a04241448015030e0004234865b0cbe1d943f18225116e51a401c81ad136e355a0d6c63b2599061e03b8283000211a436386cd0d7e0a4c18f80a1061615dc28081ad0f0a170c0ed8a0b0f2618940c3844708e217b44e1431f80ee1d84951430b80ee0a4c0b784bd0ec20004234857714c653dc27c949285cf15dc940427384e635da149c0770e6e196c00a87bd1aed01de3b3807705250afe70c8e211b0e20a471a42938ece19f414981250e6205b48d4954d0c0e0e6c15f8762855b0ab471742bf8ba60a0c36787370d7e1e1c2f7867927b248c418f8812824b1cc45ea8d2d0c0e174cb84812485271d9c33e82e704ee0d5400a42798ec609e44d18355057e0a4c91342e78e62181c33e81a90ec605b414182e724f20d0405042e789ea03eca7b83d483531afc2b181a906aa1e1a03bc2e700ee5c5c3b142e785064fea16dc16102be387a15fc5d508050ae671781551bbd011e02380451bc5089615f822485070a0c12ac63f04a90a0e13386cf0e6e1d9c14582832a9a0c7a156cd9b03563a42141c767051605b43b182790506099c36787370d7e0f241aa91cf0806521c2ea8293a69a4f6418d42838b720a2c127829329060a0c2fc94f685271d9c3b1828b04ce093c367873707920a0c1aa93d90f850a2e000846925110a2614594ff1bf2066c6e142838cb61d8c538865284ef544c1418d87033e37e20d6c1ad1b0e38c40d08df884cf189c305813284ab1cc42dc8606849f1cd439b87310c86191c2be424387b60b9a0ebc06900c615420d1c1af1c6637ec0d18e22824309540eb812103d22dca0d8cf4703623b1210fc5770291026e34b81df0135079603480670769074621283fe835b0ab470981ad1b0906ee19681d082f70b5c0fe81f502f5069612188248323492449982468313449c2c5900c82330c9c08c4185831257720c0d4eb1b0e38840d88dc2806b12c401a8eb682cf523425f41498292454418585bb0c6a087a051c381014505668328f3903323f72015c02b1db206847cc407980ea01e4a65414d8546000a0a4c277127e06ac0ca8ef8828b38bc70881931b35050e18381d28283059c051407185d201c2090c24f04cd029e657879b196100561988015005246a405387c703020e82053c015014e16b40a283f9014e00a419891a9002a182c30a8621079e1e1c35f8184814f00a40ec81db03860cc48d48145002a187c30586150c42029c1d0814d294a530c8e683f92b7a18b40dd87d681b318ec51481a4814f0cc400a80292352182c31083a118de155c2c0925f05b500a600a80290b5a0054198802901b21f1c0a28763290e1a8c0538015066200a406c877b02861f1c305812101c605040538015066200a406c877b02861f1c30581450292048430f8191293a056c2a782890c6a005a0a4c015066200a406c877b02861f1c053860b024204b20a1c16d110a269a06cc029002a16b40538145002a182c310833102920fe406c812d0526073c9fd891b018203fc0a182330e4218d42314149802a00a43058621066205b44d388850eea0f3a093c80f0f0d00a600a860b0662326400a8331024e029c014812d028a0fe2014c0150662049c19892c10042007401480150aae051419983f90eea1e1c35f86870741029e00a860b0662145c00a81490b5a00540a2833105721f1c053815b02b1029e00a80a7028a100c305861503c90ae600a8149014e051415c877507f24a0c3b1855706d221ec2c042b9814e051400a860b0c2a10040f2c15d065218020a4c14506620ccc0a48175075201d40acd25f0171052600a833102b205241d04159802a0cc40a280a706664abc0f287750aae497c33e80b906e60ae2093c7c70741029e0a280150662161c5d592c102da06a405380212b02465407d83a90b5a269c442877b080205648a88126830b1dd42ab836910dd06060c0818510d50ca62ab9456828b00540a2836706520cbc2d683698aae497c43582db817a0b6a0ddc1bb040d0d9e198816d06521dd42b192bc8667005416ec60b05b9051600a833106520ccc1d085ad0ec609e4a4381450aae497c43580bd25310d0631083ce86670e840b69487134d0cc600a92a3065f0054305832d8c42051a0ddc7b90f4e06ec5fb83e10f721e9c6768ba517ee31d469a823f11c5051e6978146839734bc0e54329802a188430583ce863f516c1e142dd8c4231ba0ebc2dd1382404c1b690f2834b3f4c79781a5215106460c881d6861718ec31c8f3f032616a217ed0231f0644f487e800722390b6600b86350c76075a0d4d25f035103e607c82d885d30ba40cf81b11f2d0ba676b819b1de10b764e0836b06d2400a093ce071bd63a4c0938e8e85b30044af641f383e61222168d13920ae067c795424f85a2093a12ad13104aa443a0e9cf3303a6417a16bd11f1f0a44fc812800721fd0b4e412840b040905160a48145073d09be2278a1514f209ba144c3f908425a120ced033033a3eaa0c8c1911dc2) (ReplayFast.packedGroup 6 0x49549d4800f006a170435f87870cb6060403e805d07be4e141c98122819f017c05485bd00264ea40ba800f095e0b2a054c01300be05d4964800f0d7e1e1c13a800108d21b34a2f80a90a024ecc325803d062610a4066924b246502a600986bf00be05d4964800f0f0e09d48ed8429021e0f3a030c2752dc5004e02f86bf0026000423480a914c612e4530800f0f1600d406793ff079e18740018060819f017c009800108d202a43228a628153003c938800f0d9e1afc00980a909ea0b2402f8761044a02c610b845511a502a6007805f0e6e033c054835b0cb609cc3b240a9819e004c33c805f006a196c32f81750ec20e541cd815728d202a411280b115fe1a2431f816715dd033e00792712936017c3b08157015300d4087807d95ee04145774061a6422c1a02eca77150229ec53f85331d79004e007805f0d9e1afc3c3801303521d94a7982c502be017403084b90fe2085c4698237149600047618e4910523672030c05d02be003c00981a90eca53cc35f87870d9e0b14030807d1a5a481435a407d82ae11c410b8633192d0176009857700bd004e02c81a900be1d940ba805d0972004c35f800f0f0e00d400084690d9e196c32e864b01ea1fc4a7782c9044a21acb7c845d0bde01f202ec05d02ae1d9435f800f000211a4367873702be02a41648225135e0d8446980ed0c7608dc14c81050fc102a602f85ad02be017c02e876502ae1afc0078787006a196c32e96f90152549c8c981ad15dd02a632d865d00be5be40af805d0eca1afc00786cf058a237c067405d80be12f4a00400f80be000423486cd0e621afc007810d030605bc0548a6314c2517c02e82bb06022a3a054c10d0306017c0b7800f0b5a0f3435f878502be061c02e803d0eca0c04aa6920501ca02a20c3c15f001e04340c1805f02de16b436381870eca0c04aa692c9240a16f40798a0b203e18920c3c65b00be433c0864183801e0162086c1bd00be061c25c815f001e196c32e85ad2df2000401b86bf0f0a06a43b28175002653a402c954d240a075c26b9551021a049400581d12a32196c32e96f903e24b340c141d78d9a0eb20e8c6331c5106f60078060830f06f435f81a9001e00042348a6302be1b343c2876500b255340c341bd8352057c00791df001e3b0c00084690eca111c13892231a7506a6224805e830f48141d6406180c238c20afc5b900bd003e02f857702be003c4c6415f801e524a076c00108d2325c9a396c6801f017c00780ed0c96049436381db0f2608f2076c05f0ec209c401a810f024a04140768af6820b000423492d529761984a5f40e5a5921b1c3d3901f019902a64e689f513c2275410d89ba80fb498400084690d9e1afc07282c7020a26ba007c05f0ec2196c32e800f0b5a5be422e84b904e205d40099261006a02a401e804d127624dc005897d00fa08c46ed40a980be1d84007864b0b5a12e40af865b0cba5be422e81bd04e205d40099261006a000423486cf0d7e039416389af0152497c082c0f503ae16bc08296d11b9102a605481d1079d049601a812482bf1cd44ad400f821e196c32e805f0b5a5be43b08035019e22dc007812502ce1eec57f412595de03b60a68338819f017c3b086c7006a1cd4398865b0cbe055c5778aff1282059c8f0833d04d6578c07680cf0b11043e31f805f8ece07ac33e81a90b86196c32f816d23560e54a3494ef021e5534a79812501ba49e4165800108d21b3435f850100be00d432f865d15662bac4988a4d2d8e59d40168213053e02046c38d9b02be061a10bc2cb057e00020d4c03500be06a493c82170d9e1cdc1e486bf0f0e19f4a7982cb000211a436686bf0a022acc9ce9674842f49e400084690d9a1afc0d485010cfa53cc02f803506aa29ec5598aeb2d8e085c526856304f106a633e805f24f200d40d48aef006a041a138c7350e6209c41a98498846f00046c88e3d104e3a62072c0051c3a03946c342358d9e1afca4d8ae681531b3c39b86bf079608d405442258cbe4e920f5c65b0ff61d8a0c3c08b006a1d5c00080370f9648a491c8eb92afe366a0c0c2cb000211a436686bf0a0259d471e8ab514ee085c522405f80be1844066405f8d7e017c3c3818081db0de40764181806a01da074c9cb0571024e16d88dd1c5d022e000849f09423ae2007c731009e003c19e80ac80bf1d9c02f8355051501de3d2879b160d017e3b1947f0ece521c32a91e307f100e62d283ce806b1b1c01a80770506169406685ad044900d603b8093030200d413b800108d21b3435f85770a0a05bc01c86cf00be017401e81010eca019c00d94f32a620c4c0ed830c80bf196c32e80770126060401a85ad2df20b9c01c87350e6e1cc432f862901d215dc52786bf0f1605bc25c87e529e6004c22a8236806b060404980770aee061ca41845f00ee024c01c82830cb61974b7c80fb030215dc0c393c109ae108c0059483009e010435f878b0002022c02f805d02ca08dc05081eb006908de00084690cb638c471092cd25aa1dfc6ad408b8126060403b80390aee061c04580fb0d9e1abca799270830f169c5064181812600e400a835506020174a4940938072061c0c080930511061e0c38058844b1e9c0504187830e288436381d503b2076c93f82250f26033400a943307e60b840f44225830e28840ed82830d8e1e4c1e7418780ee)) (q (ReplayFast.packedGroup 6 0x3c327803d0026161c00286091c2e48fc2cb8df680a7004c02c40478026010c022805300b2003c000805d00f201fc6c384e1008d01fe02280530c66010c02f405d80a6011401c8043001e017423880478376011a02ec01300b2003ca4192050d6a158c05c82f9054607f45804053808a010c009805900a6017471a80130c12000403c8d9f09c218cc55940798026520c29392050ac61ad202ec00f0072004c02c804300a6193c02293d92d3a1f5430986b480a701140218053007a38d2029c013000200f43048ebd09b618c455940458072010c009800f000200dc2348e31000a01640b780531d86128c02e8a6314c212e432780fb2906161c03f8e1304a2165c6fa804502a24aec187405d802600e402c816f00a63b0c7188043012612e404d807900b9026e25c940480bb004c01c805900a63b0c02e94f328c101e60028013000211a407d853b13a655bc293807f1c2614246dd829704a201e411193950676488c0698e4880bb004c000846924460172049c03900263aec0298ec31c62010c00780010cb6024ca5e8eb5013614a426e8d9d2ade022c4668ac9159a1a14563409b8002116c0098ebb1d86128c002800f0cb6052c235886910ca222c3ed85390a1a36ec0ec956f1c2608ec6ce409380263b0c02fc00f0fd5014e009800f0cb65bac25e941528c1012e021808a808f26740078aba8087004c3ea80390c8a00e432d865d008616acb7c4043807a012c009800108d2298c0218e351c5a136c007865b029632843378ca68087001401e804b002600042348a630072003c39a865b0cba026c2d596b700be011c23884db08ce3af40218e8c808f000423495050026298c2cf8627001e196c02980cd0c1a000c6408047191a329c3538c8880bf004c000846914c6003c32d8603240a024c066810900be11c40a5409b807a000423495050096004c5318627001e196c0ab8809008e3af43d68244808f003c000865b09b6011c6508ca7111a19bc432940f1d6d024e009800108d2298c3019205021211c4053404b802600f47618ebb001e196c122871b15e1011e26d853c80871dfc12240398e62181c009c01300ca018c034800f0072011c02585c50bfe024c30f85490085012e009800f007206ec02540938072022e00781ba80970dfc00781e500a2013432d892b128e24dc49d86850599010e0258051119a003c0f2865b128e24dc49d8043125101f62e98812808f01f401cc5fb0071010e34286508073004c31f8039001e18443d4403986fe003c0f28051009a196c4e88a05142619bc166401380261afc3c3808a8027011c00986c70d9e010c07e94ad237a070c47d816b1c1200e415d81c08087003c0238043015a004c0dd803d1602534471a40438026011c021808b020219f492f84608087004c00781bb007a011c0008b01008638d475e8d9f297e19e426e8ab28087000450f951524da003c58088b71bb638d475e8e171c9636f474183ed008609741a1404781261b1c0e780468127004c00781bb0cb61a845808e7308aa38d2045c01300fb003c0dd800f099a481a009c6410025017e33c800f00023af46cf84dd00a71e6c28340138c7e17ec0094029a6d200a2023c793019a003c176403587e6099a009c643002601f433e81d50135004e03e867900a6189c00780010cfa017c00996d3008e00f458080351d7a367c725829f09ba2912023c05f2da603a400782ad29b6000410b8035035636646cf8d8904be04ba01ac679001e0004234865b2cea00d474c814b1941004e02f80e90016022c0078001006e1b3c39b86bf0cb6197c16594f32186011c049803d296e004c58092291d81024e02380e90016022c0008037055a00f4a5b80132451017e007865b00be1a84a7980b080fb014c33e9483001e01f436787370792099a029c627001e014c33e80a9015a024c06785c301ba0754936954511f6011c045800f000200dc32d86a1296e498440492291d721c6c76040cf80a6033a03ec61100fa0332067c67d0152003c056809b24da189c32d86a1296e033a04dc6cd0d9e026a067c00f0cb61a84049808b000200dc005954511f6011c930922902fa051458040ad84ea4e5a054c05f06aa08d203ec7a10f362c2a029c67d0bf2014a02fc00f0cb61a840ab901480a7003c32d84670d42055c40494b706aa530c3e1403d801e536a01cc73100a5003e01e805f0d7e1e14363800f04aa00e202fc6c7001e193409285a50479017636786bf058e57e43f0403d807a1d8a029c1cd039202b201ec7310c0e1d9c00793d900a500d60008e3d0cc23a62009c01304ca096472740139d06095c72f400f80262634009800f00be00d435f81750f0e017401e80a900be191402ec15f00be1d8435f805d29e6003c3c38035020e01f2030ca250f6627b202ec0590026197c007873700ba0d849c386bf00be05d401a800108d21b340308501007a000423486cd0d7e140432580ce80c3004c007805f02ea00d4030864b007a033e35f8787015324c43d9894880c3017c3b0865b0cbe01741ca9469001e004c2fb81750d7e1e1c087806101e61974505848d01520c44031800108d221ac01a86c70d7e196c300818b035a0aba054c05f0ec2196c32f839528d2004c13a8175006a1a241f1865b1262059c49d40618b7a017a02ec0590026017c3b080a9019e018400084690e6a) (q (ReplayFast.packedGroup 6 0x5c4aa182c306ae00ac09a81d2806302ec1958118803f003400a81cf03864c6c13381f72b5207240e693752de2017c037808500f6039c04382d30a12007c88189c71ede4114804815301b5007e018801f201e3fac7a982610332068416a82291f1e40742bb814a806300c421b9052806300c40cc81a1086e3f341688f770aee15ecabc9137051e44cc3f387ed09ba13c444893c7060a14e2043d135086e444a042c1cf039a072400a81c32636003413395a92de2017c03780ef236e02c40914071870a0bc4091406f80be00540e781c32636099cad496f126ea07dc06280c90392073403780ef0562001c06b80b50c3e021c03880a7010a1e2c0fe85e102d251ac4b84071802a4cd40388190814f4c6c07795a92de203242bb80a7055202c6a358786814f123c33b87691a5d021e237878680df0a54796901320b23dec060910f228e09ec898803101ce042c0a985770af609848a4828f2302450c2b987cf0962254c3fc80c3228a1164ace806e80bf00540e781c32636099cad496f126ea00340fb81c9039a34bca19805f010e048c169946b014e03ec07740a79d1e416c797823303420d348a98571008d021e98d8087069a029c04d81130c49029e3ba80ef1d0d021e06080b50719017e0e78015039234bca1981c32636099cad496f126ea00340fb80c9039a017a038c775002a0bc41058875048201b4242802d0c6e1574029811e80bf142400a931b079e1e243c386bd28d6020c091805f056218d403890471132094c0bf40718336067c76d85771e71017e8c08f2d20b23dec8878795278d003600a81cf03864c6c13395a90392073430d86210c460284053800d0c02244c02f80712606021c193838704020ec2038d5a92de201c2043d5a90161017e48995a92de24dd402f808701634fec98180b1064e08ba043d3ed2b525bc49ba81f701920d8c2bd86ab022e199411589390b42574c89b405fa7da07dc02f8087018e0d4410640c7a36e46748c9827d0c6a083a043c7390ae20d7202fc1f72b52032498d930306960d5c02f8387018208cc2ad855d0ade0924116848b13ad0036ad496f126ea07dc98d800d010e0d2c1ab80c701de050a063c913260646c41c34087ab525bc49ba81f726361e2404340b587a62092043c0ef060e454c82f91171e664374412829b04b5003698d91b7010e1e2ca35800d02f6031c0d281fd03ea05a4889408781de021a053c0c52b520324053812101ee02d4aa193fb004a008c0b591b709160d8c15a95110d4a5a2c3b281ca8243029c06295a913de0b0c4ed95b904424cb418c88f5048e017c0908135ad161802090d3dd060e031a02fc77700bd031e16882d7086204d2053c7770192517448d91bd27d205ac389836306ba029c39c95590b01001e09f8145033e411c7f68f5d000e410205dd1b7048e0482043c307017501eead493751e5a3ba47658ef31e4a042c21b808702763c643ff91bd01fa0c4c3f4816b059e54cc06380e10a1201ec1194071a6ea01c40a8819f0862110c78d41518862110c8234071a6ea01c409f816b03f60544219904282a3067c2199190829705840a9901a828b3c6c7758ecd000e3c5209fcf27033e4152091cc0502450036924800c827b0d1409e843b087e422a09ec345276104de2fd8789026e04f41f98014827b04dc2d58627026504de2fd87850de21af43c485b90b5604dc301800315ca2b6c4048a5115ee1d1c39e86570aaa1dc41e6813d15520fcc99e8a8128a62a5209ec5552312407c54a41378b720422097c015100e04ca091c1e9024504963be801282472dcc2038b78823b102c09b411984420d6a07cc0f915d104464b882a70279043e3d28a8082130bb4084410d8dbe1bb45284109ad9a2c32022c5fb00890416184824281f70f343c340f98f4a2b92049c7670692024a000c00102310046000801081eb000407c40eb800203aa079c001257903b6000847c81d3000410140e580025972069c00106ed033e000943c819b000450c40cb80020b7a058c00113e502b6000961c812b000404a40a980020f5a053c0010555015e00080568137000491a40938002157a045c001279101fe00082ee80f300042ca40778002552a03ac0010239017e000955e80bb00049b7405b80024fc202cc00111dd014e0008110809700042c9404780021cea022c0430c22004a021c6270c1602ba020c00102da4b6c39d40398172579c03a8038807b09b453a4039aade02dc05c82f10046032a01bc1b11ec1004e03b8d5f161d003e15e95e68017055409f400583c213ca000c0130faa001401c808d0026002c002800f000211a4366873514c656d435a400f802600f4761800b0faa003c32d805a8017093c002c013001e0004234865b0cbe010c0028067009e01440f2800b1c624b3471a89e5140253541138563143a17b449d400b800a003c32d800b009624dc4a386851275002e002804d0016003c0f28051009e004c00084691bee3adc0a8803709ae29840b284b0806f001400780430e62004c303867f0b0e00dc0f280630036000405a8d9f011613844924037801e0794028845d009a002c02780410026000401b8df51cba3ad4761815104b2116c33683350f7d00160078005007a38d40258b00800b001402180450c66017a002c0050c660112002c013000211a40238a61008600e453180532906) (ReplayFast.packedGroup 6 0x151c562814d09d1019e3dd804500f5017e3d8852b09ae213c2928acf0f6e2b3402f87a515a1017e4898011008a194a014c02915ba184456a805b8f762b6a014c7a515b5000e06b8029000647dcb26805b084a4ce41a3936901d6295202dc12700070fd41f9801500062b945848771084a188c0338acb011e131454a91f124be48440548ab880070fcc00a83f500061094210841d150e295454d805f068d000e033800323e202cc1f980150f6e0214073833880070eec06d83f3002a0d1c1fa80a7062a03bc02d80eb01ea000c051840d010e4412001c0030ecd03d6a4e815b0c22153a077c0150c4603ae5438a9b00bf0c841c5805f15f9016e03383f30eea03bc09b85fb00b603ac32940ef87e60054074c7bb00f5036e03383f3002a0fd451f8a550c46023c520838b23e20d1c18a80a7081a44141d0949d02b6184448980030a9e205c02540d781ae1e949b483bb07ea00545288a81152a036c53584210166019c3d382ed00f6039eb7d92c100b5036e1c5832100be2bda06bd369002a1e242fd80c78f4e01ea062c57f28961612061c0c501862dd2062c6270c1604cc1a340c38f762dda060c8a52402067205dd68b0029016e09b92c68087010c02d40b58aae4a8c0208472813f1c241a3401b8036027a03ec01b042101be00d859a80d7006c152406780360932032c01b0929018e00d82b680a3006c324404f8036550a026c01b0ac1010e00d8598805b006c18c402b803600b200ec627176e1734261802a803701bc00e80150086018c00d806700ca076c026831b00d61ddc027968b232a01440c280e3037601a61aa80cd0ecd01360328043085a0132032c07d00860194031806700d24dac409861b009901f600e8015008601ac212969b009d01be02180c480d7010c02640618daa148a021c01d00c20054021821504cd018600e801500864da4133404d809a11fc5164051929e256417f8974809f25cc030404d8f761e944fe401d803a073c0378949009a4ce40618067009e019402883a7009a018c18e806a80a32fc4026806300ce01a44a0831d00d64b2c3dd8763002224c2027c01d018210ac4a5404d92820074026842b0f4a252a026c0b512460f34037894900ca018c0338069123e013448a83f712320e2c061801d17e210b449d81dd068d013648f80b51246007493b88591072030c5f8842d12760cfc1a3401d816a007400d804f009a0144062936b031e186c0ff4051809e01344a386110175013e05a806500c6019c034807d0d664daa026c06f1292250405a892300a2013c026806700d20cdc3c28937286654f435e81b9123e50ec27f867b068e12cc49d40c38182252a05ac06300a2019c03480c112962fc430886210c4647c449d89410a9e0c6c498892b1252029c05a40c18f4a250205dc7a1129501be03786110f6624c205ac52f08f6449a043c38f0716021a058c2ff14a102a657f834714a2043415940a786060d1a051c7b7152d027e31b804681270b049fa8762803f0a0400f4087802a2a0a042c21d161901b603b806c80f701ec02a40838b5a024a03dc62109f9000e2d6800280e701d4b124071aade016c957406f8f36252a008c5b10005003e07a8011001d017e1ef955510860e42025c62100a9007e3a8801e807f187c305803f00961be43b9840b0f4a335469d84c50cae2bbc00a81790f363534b458b4f04fe107c358404b8c16185401f87a51a3500fe305862100be182c31086150c3e00fc0378c25075e472419383950eea012c3b3406f9a42336c0378d551a4213141d7807300e2017a039cd210756176c57a8287076501c63ba809b2a7a11cc5aa8af5069e353c0829283193901be1928407261e2bd201fc7a10c42182c01f8775075612dc054805f802a2bd201fc75705b900c609780ae805732243dd8c86803f11ec32c87730aaa1314473953711aa220c0d986ac801b01cc299852f18f5001e10c968502fe14a459d82ff170d001600a81cf03864c6c13395a903ee003400380550c2a187c00293752de2007c015882505a60c5c7969059013e05e4645402ba636451c74791130466021c1ab84190152105200fd31b273a02d43ba82b101520f9420a4005802a073c0e1931b04ce001c02a861f001a07dc0e481cd000a02d401880c52b52032498d801f01ee550c9fd816b236e0d8c4cf82b5024600fc4b0401f93b60ac49968206800f003400a81cf03864c6c13381f7018a56a406481c9039a007c002802b016a186402f800702e2550c16189db036e08841ab8083063204d42c14007ad5e4c6c0379543058646dc9248123000d01beb57931b02d605cc1b193352492048c31a82fc80bf031402f8014805707dc0158031923646f40b58363111e0ac421882e880570314ad480c9263600ac01880f72a8605ac99a899f02822584038803f8336418a018d31b05860ac401f822100e20d44051402b818a56a4064931b02e2550c4ed82b1265a048c1ca8d2e800b003400a81cf03864c6c13381f7018a56a406481c9039a00ac03d800502e2550c161835700dd00160188285000a4cb4a3582f313b64bbc125954302d64cd203dc1f72636246c8de816b06c6223c037c0c105a608ca015c00d002a073c0e1931b04ce03140e481cd0c3200ac02fc91b237a4fa407e816b0e2a0d8c1ae87330c9203a2015c0c52b52032498d96af0062)))) (q (q (ReplayFast.packedGroup 6 0x1ec008806d0bb6188c21683470f76294454a8aa915960f44840885d242900a6059808e8023000c05d807b0f4e02ec04280110006029c312801100060ce40444011ad16005492f80032d1600d40539343005201ec04280b315ca2ae45549295115a4834ae480108167000c074406b800601aa058c003018d029e31080a681571dd402340a7ad16005405380a99612000c19c40a7ad16000c00a80c6800b155c0b180bd000a16740d3409f80061e9c1024085810a1e9c04f40858006021204fc003010a027c30d87bb161102961a48766813f00542fa8006812b114489e408f80064d12044c6231611020e08e894c808b000c0a34011aa820d1a001c6110106046c00880890b8e17ec09b928f000500ee03e880880234b8c0228137002200ec2bf4011808a4b8c008860f0a9502263028083002a03e2043c52f00ff1d440fc862b0d4d01f63db807f021201fc0a3807d002a020e2fd800680ff1eec094407d839618446564079885e048c3eb40718692026a036c007066d017e1a4804680b31e9cae840578e2a01b2024c5710081010e148809500fe0bda01dc5850ab64d7a01ccff51dce3fdc7fd88291fdd00d601a810f150d00d601d8a81006a017c53b929d007100ee540803500be29dc07485fd00731ec4542403595021834074401981960c52008c0070eea03ca003c011000e00d43c4401180221e241f9800715ee54f45288019152a4a7455c8aa90e5e49dc42c80391596183426a87750b72031403c9446807309fc32b84cb0c222c2200cc78907e61e140088aa92a7a294413f8af70cae4a7455c86d90d7a00645658039203e2c2201cc3cd08161c1200cc60f000d00463d28007253a006455f860f002100663088007800e01ec697800700f61eec3c28789000e00e403d80190db20fcc94e953d0eea2aa457b8a510e5e195c13f80472896511c2d680290c462b2c02c8ae50146010c216809e8073015c03d40078eea001c01880b500a900c60258146800f34bc00c929d2a7a1e243ba80311226188c21681db0a8e0c5427480cd1f92001c024403180321e14361878907e64a74a9e8775007200c419383950fc6033c997856d24ce1ef411391b100460e0c63280b7038e0292018c7bb010e4d7401887a70aaa344201cc5ad2546020c9978349008e154c3dd8031a6ba1e9c04440198f0a1af4a9e8775003201c43c98146805f0d1c05380b080331e1435e8793028e00c42d6801900ae051c01885ad00324a74017803b007207bc3d390b90bd632c201dc1470f1200c42d6801907e600e43d38c37080e31ca01cc147006216b43dd8018806300c403d81470f120fcc94e953d0eea015430a92a306920e6c1aa80470aa600ec01c92092de2119c0da92910c3e0b4a01dcc1f192e346c01d8c62806300c402bc33926f100c63c281470f120fcc94e953d006213a490485470072105c30c84750246227a018c627011e54f43ba8057005f54f43c295a92de2032494e81f7011e1b1436186bd0f120fcc054814700fa00e401785592b6900bead496f103ee4dd423a803105ee048c2ef911f22b618940bf80ab005d00c60df803080fb16b4059807c8153023c0548146816703c417b81230bbe455c317915a81534de4a9e95a92de200e2051cab90bba2b92047d3070f09022e0dd806b9a5e01ea02bc327028e200c02b932e80731e2419c806b0f7600e41aa92a3014101ae3dd87850de24a743c483f30d8a1af403581d905ed01ae46f83390826094c78d87a5090100e619c878907e61e14378929d0f7600e4209825301824dd4b0240398f0a1bc436286bd253a00e417b80a501e256a4064805500d601f2044ccb118e62c2401d8c3680e34cbc0388802810f076ca8d406d811601b2038c16f01d9018e308804a80031ccc00040438ee2120a018c1e300c64abc00a92f704ce00c43108063255e54f41e74031806207340388063255e010c00a81cd0576021c1aa843f1f91021e0e68063255e010c15d81e3087901c60f181ef2171010e038808700c64abc0f19377039a42e485680a300860bac21a4043a55e55bc379801526ee028c05481cd02ba068c029804280e300540438063255e078c9bb956f0de602240f381af02ba023c13380a309f61c4c03884c90152014c01540a9a5de0b94a9c40a39356048a047d067032a452a043c1df00c64abc0f19377002a54f4a1982670395018e0438063002a073481c826f06aa114c82b406383c6005404780871e76064c85c81c5204a067c8a5834f06aa44fc031836506da43fc0438ea302d6028c8de82e50c4e463ca2c803080c7023c0438f3b032642e40e29025033e452c1aa913f06b2437c12e833b021621443ae875b22b6457403180a388a2447a047c015039a09bc04383550876065a043c1cd0149021630a805480cf25e418e405f80be004c308810700bf03a4008c0110f6e0bb43088b0c8023004403387848023019c07480110c8a03a400884d70c221e2437880850df6017c36f808f0f4a0c2457e87630d0212ec39188e11162199c3b38a8706aa19aa008c0e9010e244c0088652810f1bc40438309011f1e9452a40878d7a1b14378805f01d2021c26b93750c8e023c14e87a50de21b1435e80bd0c162b740e4808f031244a2047c3152de209a470440878b72194a042c4d70f622b3c3db8acd0f4a2b4448980670c22) (q (ReplayFast.packedGroup 6 0x56a400896f1005e1dd40074007800200ec4898003010a189401781c9039e50cc0e681c3000a56a400896f10eea001c00580170246105c0298008802f00a4001816b2b52032402780112de200bc832911d1e72067c8a483550129002e00b8003000256a401781c90076073ca198913010a18940e68055000a0044b7887750262002c00e84170011002e0028003000256a400896f10c6a446a004c71504160bdc0218875051a12140154007805e000400181c90076073ca198913010a18940e681c3000a56a400896f101921dd400493752b0203dc97880070dde0094011805727f601748e3812305fa002c00ec0030002015400cc0110076244c02c400ba08e402c7e290e71ee2446488d91050066095c1b780e10015002600080030052073c0e18055000a002400b86350719005e01780010006072401d81cf2866244c0428625039a0014ad480112de21dd4091800f8e2a082c20b82f7008621d41468485005a006a004c02f0002000c01481c90076073ca198913010a18940e681c3000a56a400896f102b2048c178820b28ce21d2003c0f700d500160018001019208e431180450006000404680ff27f61d9a000c00500da188c018801100020014ae4831500da076c99980070ad2006409e4007805e0004042802903aa00ec0ed9433000a57243c986bd26661dd403a818f01220044001831500e6040c02587670ec6205c1ce954d00ca034c003843f0011001e00286230006012cae481a4800b00bc0028006801b00a404280030f4e07ca002c0050aee00ec2b8877500821d9a002c08500021dd4039800500760214000812b004e003c00b803501aa1c5400681db006e022400e80390042025c03791bf28ce123a01cc08500021dd403a818e806f105c3c3401d805e00444c5818c801b00040028569005e1dd40148085025600ec007801b0122003400b803d01ba025c04080750132011c99f81150b3e0b3c2ed81770676004402b88b30dde02f40ed82630fae46fc04191a7003a1a4445188b501b200dc01c863d017e1c6c3f380770fe6053c7d4403d8062028c38a81db119500c600185ff0a8d0066017877500bd003e00280190f0600bc2b480e50062003a01ac08500061892018c001010a1dd403a8031031d003e006802900220c540074031810a000c3ba80570c4900663c18005001a00ec04280010256009c017801100064cbc052801903b2076c3128817024600c438a80350ed60d7c01e969f2b1201844dc40358e2a00bc1cd946910ea0bec04486d5091e22ca018c001010a1dd41504019800a1e0c042800100061dd4056851d0c49003e091842f00b20b8a002c02f000a00d401d4005a506187c007877500520034001809f0a8e001404d4017807600bc014933f00f1003e2d6803a801b00ec0018029010a0004050812b005e1dd400385ad0ec61d9c92f809b009251240b14001801a000400c8003005201140258011062a1c4c00b8089005e1dd400392830aee003ca028148803300340008019002e022401780290006016c0039283280a087a00cc00d0002005c017801900d216b41a687668033000c02a4017805e00a4008812d13165b8a000c0010062000c0178029006a0282000c003005206ec0178007011e01c40088003001a0c5404486a3005e00a404287750f06016c03385ad24be15a4a028017013e02ac00080510032226a033c05b005e00a400882d9014a0404033408f80220034ae4831480e300bc1aa803b00da15dc3b340698aae02aa006c00d00e200a404280030f4a1eec034902d00960a1a034c00d0f761e9401780070bb601c40148011010a000c2208453089a012c1438b5518d2411435890430dc209fc1aa8515013a038a006c07100520044042800300ee0034846928303de325c5a78c630486346a006c02900060034631803f01410036017800700e200a4008800303de1e9c816806901c62134849807d0c4600342ff8824801b00a40f78011109a424c04281790bfe003203ec029010a4d740bc8c7280d334bc017877500d101de014801126a101c603e80a7013a10fc2288455002201dc0388b2880ef0bfc049843f08aa112c01780070bb600a403b8179074a1c1a03bc2ff087e021403b407d805e00a4042808f07a61154228843f014e01c417f80a902f201de03e807726b902a68188eed205e0a6c1a9902880ef00a400880850c4657240888b87047e1c1a038c02907a600bc00385db06760044042877500e25afcb559031205e0d241ca8b2300ee011a053c01100060c243d287bb00962d52047c08f06120bfc049c0c30006318c3d395c918e5023e008800316521eec593407d802202140018b450612346a018c003006101de2a9886680e30044001807d1aa101ae008877501724654377807680b7004492f95e6807700ec00187b9006100d63ba8071254500be00a8029805e1884014402f800601ec02d802900d6161c01a808f0022188c2029211000601ec48995c9012600bc22087bb21222bfc23d8aca8147004400192832411023e01a8405002200a44748314811300442774035811200a4001807b010a00d404787bb0bb64a740514035806a000c03d8d2f0c7218d448990b524be188c2a3408f806a4844001807b0f762bfc3a882090c462b2a01ac0b1006a0226042800300f61eec5724035815210ac21285550006) (ReplayFast.packedGroup 4 0x1bd447492110c22018c00e800f004e008c99d81d5286600540748020804f001c3dd802d0031001e3dd800680471eec00b401d804631840058027003a11ec04340338f66018a00dd3630011003e00787bb0035003e00787b3172900c63d98018805f00bc3088000805f01ec07487b30041007e1ec87430646007a016c0110ffa0022009c60b005500060008012805700040574029800225aa013c001189900960008d4c8047000462b402180022c1a00ec00118b5006e0008b98803300046874017800230d2008c00119cd003e0008ba0801b00046bd400b800231c2004c0011a61001e0008d6c800b1ec466a4003879e000601783eb0002073c00587bb001a0024017800700060004ad480112de2001431080452866002c0e1800f208e1e9c03e400f8f4e101c61b400d800a188400593570f76002e00280030c4200fc17a4009800a000c0088009007e318c1848b26801300bc0038001000a000c01d9433039a56a400896f10eea002c17880091142026a005c019000100260028001000600ec0e680072b520044b78802f0eea0bc412082f30522013400d84872951001e0e48000800b000401d89130052000c02a80052b520044b78802f010a070c0e481cf039a1894a19800727ce07b4006800902460074b028577223d002600280030002))) (q (ReplayFast.packedGroup 3 0x184401240058c4e001c0068009002e022c215800480130024003800d084a184401287b9000a2022003c0070c4e002a004c009001700ac01040098012189c00140098c4600440058019005e037c30d8008800f1e9c0124005800e1ecc00386210c22001400787b119f5001600387930e221844002400f800e003c1d586210f261c4437a88e9242218443d88b951a86034423d861b0036155400f813917b1001e03186210f261c4400a80070f7600c200ac7bb0021001e90880070ea218443c986f508f60054317852f03f2186c00d4015a422001c3c986f5002a186c3dd8008802b11ec03f400f8c3600cc31087930e22) (q (ReplayFast.packedGroup 1 0xa2000c0050052004c00040058f76018a001c0050f660014001806300560492001c60b0096000a002c0070006188400240078c160016003800d000a) (ReplayFast.packedGroup 0 0xc00280010c4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37149 : (runProg 6 (evenMask 217) (s37149,get4 s37149 0) p37149).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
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
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h106 h111 h114 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37149 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3428,Z7215,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4676 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1551 u78 78),Z5428,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2398 u78 78),Z6246,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨Z175,Z3675,Z7412,Z175⟩,⟨(R u53 Z1038 53),(R (R Z4795 u78 78) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,(R Z5659 u120 120),Z1789,Z1789⟩,⟨Z2666,Z6518,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z379 68),Z3881,Z7619,(R u68 Z379 68)⟩,⟨Z1186,(R Z4895 u78 78),Z1186,Z1186⟩,⟨Z1973,Z5801,Z1973,Z1973⟩,⟨(R u53 Z2818 53),Z6782,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z637 79),Z4272,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R Z1390 u123 123),(R Z5254 u120 120),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5958,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3183,Z6997,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,Z7259,(R u65 Z28 65)⟩,⟨Z895,Z4708,Z895,Z895⟩,⟨(R u79 Z1593 79),Z5491,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6310,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩⟩,⟨⟨Z249,Z3732,Z7438,Z249⟩,⟨Z1097,(R Z4817 u78 78),Z1097,Z1097⟩,⟨(R u4 Z1833 4),(R (R Z5694 u114 114) u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6582,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z440,(R Z3994 u78 78),Z7661,Z440⟩,⟨(R u57 Z1239 57),Z5095,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2021 111),Z5822,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u64 Z2879 64),Z6825,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z661,Z4374,Z661,Z661⟩,⟨(R Z1442 u96 96),(R Z5308 u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2248,Z6030,Z2248,Z2248⟩,⟨(R u64 (R u32 Z3271 32) 64),Z7064,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩,⟨⟨⟨Z88,Z3566,Z7323,Z88⟩,⟨Z956,(R Z4753 u78 78),Z956,Z956⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5528 u120 120),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u111 Z2482 111),Z6370,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R Z303 u15 15),Z3786,Z7464,(R Z303 u15 15)⟩,⟨Z1120,(R Z4850 u78 78),Z1120,Z1120⟩,⟨(R u53 Z1874 53),Z5722,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z6682,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4036 u78 78) u120 120),Z7719,(R Z518 u15 15)⟩,⟨Z1305,(R Z5161 u120 120),Z1305,Z1305⟩,⟨Z2061,(R Z5842 u114 114),Z2061,Z2061⟩,⟨(R u57 Z2951 57),Z6870,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u79 Z734 79),Z4506,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1487,Z5366,Z1487,Z1487⟩,⟨Z2285,Z6106,Z2285,Z2285⟩,⟨Z3331,Z7107,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3615,Z7362,(R u4 Z158 4)⟩,⟨(R u4 Z987 4),(R Z4775 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u65 Z1692 65),Z5567,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,Z6450,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z341 4),Z3828,Z7553,(R u4 Z341 4)⟩,⟨Z1158,(R (R Z4877 u78 78) u114 114),Z1158,Z1158⟩,⟨Z1942,(R Z5742 u114 114),Z1942,Z1942⟩,⟨(R u53 Z2757 53),Z6743,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4188,Z7804,(R u4 Z566 4)⟩,⟨(R Z1339 u122 122),(R Z5188 u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2123 121),(R (R Z5858 u114 114) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3098,Z6936,Z3098,Z3098⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4652 u114 114),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u32 Z1512 32),(R Z5403 u114 114),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2352,Z6178,Z2352,Z2352⟩,⟨Z3380,Z7158,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3451,Z7228,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z4682 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u32 Z1555 32),Z5453,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2433 111),Z6258,(R u111 Z2433 111),(R u111 Z2433 111)⟩⟩,⟨⟨(R u65 Z202 65),Z3689,Z7421,(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R Z4799 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1808,(R Z5676 u120 120),Z1808,Z1808⟩,⟨Z2670,Z6538,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z392 1),Z3885,Z7637,(R u1 Z392 1)⟩,⟨(R u32 Z1197 32),(R (R Z4900 u78 78) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1977,(R Z5806 u114 114),Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z6788,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u79 Z641 79),Z4302,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1394,Z5278,Z1394,Z1394⟩,⟨Z2191,Z5974,Z2191,Z2191⟩,⟨(R (R Z3207 u122 122) u128 128),Z7038,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,Z7293,(R u65 Z32 65)⟩,⟨(R Z914 u114 114),(R Z4718 u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1597,(R (R Z5495 u114 114) u120 120),Z1597,Z1597⟩,⟨Z2465,Z6322,Z2465,Z2465⟩⟩,⟨⟨Z254,Z3738,Z7447,Z254⟩,⟨Z1102,(R (R Z4822 u78 78) u120 120),Z1102,Z1102⟩,⟨(R u4 Z1838 4),Z5699,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2717 u120 120),Z6606,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4008 u78 78),Z7673,(R Z464 u42 42)⟩,⟨(R u121 Z1268 121),(R Z5111 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2032,(R Z5827 u114 114),Z2032,Z2032⟩,⟨(R u57 Z2922 57),Z6833,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z665,Z4394,Z665,Z665⟩,⟨(R Z1446 u96 96),Z5313,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2268 u42 42),Z6046,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3275 64),Z7072,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3577,Z7335,(R u4 (R u1 Z92 1) 4)⟩,⟨Z966,(R Z4759 u78 78),Z966,Z966⟩,⟨(R u32 Z1620 32),(R Z5538 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u111 Z2489 111),Z6386,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨(R u79 Z309 79),Z3792,Z7474,(R u79 Z309 79)⟩,⟨Z1126,(R Z4854 u78 78),Z1126,Z1126⟩,⟨(R u117 Z1903 117),Z5727,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),Z6719,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4044 u78 78),Z7736,(R u79 Z538 79)⟩,⟨Z1315,Z5171,Z1315,Z1315⟩,⟨Z2078,Z5846,Z2078,Z2078⟩,⟨(R u57 Z3003 57),Z6888,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4540 u120 120),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1498,(R Z5386 u120 120),Z1498,Z1498⟩,⟨(R Z2316 u47 47),Z6122,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3341,Z7114,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3633,Z7383,(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),(R Z4779 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨Z2585,Z6462,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z351 4),Z3837,Z7572,(R u4 Z351 4)⟩,⟨Z1164,(R Z4882 u78 78),Z1164,Z1164⟩,⟨Z1951,(R Z5749 u120 120),Z1951,Z1951⟩,⟨(R u53 Z2761 53),Z6754,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4224,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1346,(R Z5204 u120 120),Z1346,Z1346⟩,⟨(R u106 Z2163 106),(R Z5862 u114 114),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3102 u122 122) u123 123),Z6960,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u32 Z770 32),(R Z4658 u120 120),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1516 32),(R Z5408 u120 120),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2362,Z6194,Z2362,Z2362⟩,⟨Z3386,Z7176,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3470,Z7242,(R u1 Z18 1)⟩,⟨Z875,(R Z4694 u120 120),Z875,Z875⟩,⟨(R u32 Z1562 32),(R Z5477 u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6274,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3696,Z7427,(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R Z4806 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1816,Z5686,Z1816,Z1816⟩,⟨Z2677,Z6550,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z421 65),Z3954,Z7644,(R u65 Z421 65)⟩,⟨Z1211,Z5061,Z1211,Z1211⟩,⟨(R Z2001 u47 47),(R Z5813 u120 120),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2846 117),Z6800,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z653,Z4340,Z653,Z653⟩,⟨(R u32 Z1407 32),(R Z5292 u114 114),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2215 u47 47),Z5990,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u111 Z3257 111),Z7053,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3531,Z7297,(R u4 (R u1 Z36 1) 4)⟩,⟨Z922,Z4724,Z922,Z922⟩,⟨(R u32 Z1607 32),Z5502,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2469,Z6334,Z2469,Z2469⟩⟩,⟨⟨Z270,Z3749,Z7453,Z270⟩,⟨Z1107,(R Z4841 u78 78),Z1107,Z1107⟩,⟨(R u68 Z1854 68),(R Z5704 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z6630,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4024 u78 78),Z7688,(R u106 Z476 106)⟩,⟨(R u121 Z1276 121),Z5131,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2040,(R Z5833 u120 120),Z2040,Z2040⟩,⟨(R u121 Z2939 121),Z6843,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z669,(R Z4408 u120 120),Z669,Z669⟩,⟨Z1469,Z5329,Z1469,Z1469⟩,⟨Z2274,Z6062,Z2274,Z2274⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7077,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3586,Z7341,(R u68 (R u65 Z118 65) 68)⟩,⟨Z970,(R (R Z4764 u78 78) u120 120),Z970,Z970⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5552,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2498,Z6410,Z2498,Z2498⟩⟩,⟨⟨(R u79 Z322 79),Z3801,Z7484,(R u79 Z322 79)⟩,⟨Z1134,(R Z4858 u78 78),Z1134,Z1134⟩,⟨(R u117 Z1913 117),(R Z5732 u114 114),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),Z6732,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4134,Z7754,(R u4 Z551 4)⟩,⟨Z1322,Z5175,Z1322,Z1322⟩,⟨(R Z2082 u120 120),Z5850,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3013 57),Z6904,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4608 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 Z1502 32),(R Z5393 u120 120),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R Z2321 u47 47),Z6138,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3355,Z7128,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3641,Z7398,(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),(R Z4783 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u106 Z1743 106),(R Z5582 u120 120),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z6478,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z365 68),Z3861,Z7582,(R u68 Z365 68)⟩,⟨Z1176,(R Z4886 u78 78),Z1176,Z1176⟩,⟨Z1962,Z5789,Z1962,Z1962⟩,⟨(R u117 Z2788 117),Z6768,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4234,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1363,(R Z5218 u120 120),Z1363,Z1363⟩,⟨(R u106 Z2169 106),Z5866,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6973,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4664,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1531,(R Z5412 u120 120),Z1531,Z1531⟩,⟨(R Z2374 u42 42),Z6210,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3413,Z7190,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,Z7251,(R u65 Z23 65)⟩,⟨Z885,Z4699,Z885,Z885⟩,⟨Z1571,(R Z5484 u120 120),Z1571,Z1571⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6294,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3725,Z7432,(R u65 Z219 65)⟩,⟨Z1087,(R Z4811 u78 78),Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z5690,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2691,Z6562,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z428 65),(R Z3984 u78 78),Z7653,(R u65 Z428 65)⟩,⟨(R (R Z1232 u96 96) u120 120),Z5072,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2009,Z5818,Z2009,Z2009⟩,⟨(R u64 Z2873 64),Z6819,(R u64 Z2873 64),(R u64 Z2873 64)⟩⟩,⟨⟨Z657,Z4358,Z657,Z657⟩,⟨Z1430,Z5296,Z1430,Z1430⟩,⟨Z2224,Z6006,Z2224,Z2224⟩,⟨(R u64 Z3267 64),Z7058,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3540,Z7303,(R u68 (R u65 Z62 65) 68)⟩,⟨Z940,Z4730,Z940,Z940⟩,⟨(R u32 Z1612 32),Z5507,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u64 Z2473 64),Z6354,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R Z280 u78 78),Z3775,Z7457,(R Z280 u78 78)⟩,⟨Z1115,(R (R Z4845 u78 78) u120 120),Z1115,Z1115⟩,⟨(R u68 Z1862 68),Z5718,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z6654,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z503,(R Z4031 u78 78),Z7693,Z503⟩,⟨Z1282,Z5141,Z1282,Z1282⟩,⟨Z2053,(R Z5838 u114 114),Z2053,Z2053⟩,⟨(R u121 Z2944 121),Z6851,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z676,Z4486,Z676,Z676⟩,⟨Z1476,Z5352,Z1476,Z1476⟩,⟨(R u106 Z2280 106),Z6082,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u64 (R u32 Z3283 32) 64),Z7089,(R u64 (R u32 Z3283 32) 64),(R u64 (R u32 Z3283 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3594,Z7353,(R u4 Z154 4)⟩,⟨(R u4 Z980 4),(R Z4769 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1659,Z5559,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6426,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z334,Z3808,Z7522,Z334⟩,⟨Z1146,(R Z4871 u78 78),Z1146,Z1146⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨Z2753,Z6738,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),(R Z4176 u120 120),Z7783,(R u4 Z560 4)⟩,⟨Z1331,(R Z5182 u114 114),Z1331,Z1331⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5854 u114 114),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u64 Z3069 64),Z6919,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4634 u120 120),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1507,(R Z5399 u120 120),Z1507,Z1507⟩,⟨Z2346,Z6154,Z2346,Z2346⟩,⟨Z3373,Z7135,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3649,Z7405,(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),(R Z4791 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1776,Z5654,Z1776,Z1776⟩,⟨(R Z2660 u123 123),Z6502,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u68 Z372 68),Z3875,Z7593,(R u68 Z372 68)⟩,⟨Z1180,(R (R Z4891 u78 78) u114 114),Z1180,Z1180⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨(R u53 Z2808 53),Z6774,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z609,Z4246,Z609,Z609⟩,⟨Z1372,Z5234,Z1372,Z1372⟩,⟨(R u106 Z2177 106),(R Z5870 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6986,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4670,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5417,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u106 Z2385 106),Z6234,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3422,Z7196,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3430,Z7217,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4678 u114 114) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5429,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2430 111),Z6250,(R u111 Z2430 111),(R u111 Z2430 111)⟩⟩,⟨⟨(R u1 Z176 1),Z3682,Z7414,(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z4796 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1790,Z5660,Z1790,Z1790⟩,⟨Z2667,Z6526,Z2667,Z2667⟩⟩,⟨⟨Z384,Z3882,Z7633,Z384⟩,⟨(R u32 Z1191 32),(R Z4897 u78 78),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1974,(R Z5802 u114 114),Z1974,Z1974⟩,⟨(R u53 Z2819 53),Z6783,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z638 79),Z4286,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1391 u123 123),Z5261,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R u106 Z2187 106) u122 122),Z5962,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3204,Z7004,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3498,Z7260,(R u65 Z29 65)⟩,⟨Z901,(R Z4714 u120 120),Z901,Z901⟩,⟨Z1594,Z5492,Z1594,Z1594⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6312,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩⟩,⟨⟨Z250,Z3733,Z7440,Z250⟩,⟨Z1098,(R Z4818 u78 78),Z1098,Z1098⟩,⟨(R u4 Z1834 4),(R Z5695 u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2714 u114 114) u120 120),Z6588,(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩⟩,⟨⟨Z452,(R Z3996 u78 78),Z7663,Z452⟩,⟨(R u57 Z1242 57),(R Z5098 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2026,(R Z5823 u114 114),Z2026,Z2026⟩,⟨Z2882,Z6827,Z2882,Z2882⟩⟩,⟨⟨Z662,Z4380,Z662,Z662⟩,⟨(R Z1443 u96 96),(R Z5309 u120 120),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2264 u42 42),Z6034,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u64 Z3272 64),Z7066,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3568,Z7332,(R u4 (R u1 Z89 1) 4)⟩,⟨Z958,(R Z4754 u78 78),Z958,Z958⟩,⟨(R u32 Z1617 32),Z5529,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u111 Z2484 111),Z6374,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨Z304,Z3787,Z7466,Z304⟩,⟨Z1123,(R Z4851 u78 78),Z1123,Z1123⟩,⟨(R u53 Z1879 53),Z5724,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6694,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4038 u78 78),Z7733,(R u79 Z525 79)⟩,⟨Z1310,Z5164,Z1310,Z1310⟩,⟨Z2067,(R Z5843 u120 120),Z2067,Z2067⟩,⟨(R u57 Z2953 57),Z6872,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4508,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1495,Z5368,Z1495,Z1495⟩,⟨Z2287,Z6110,Z2287,Z2287⟩,⟨Z3333,Z7108,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3619,Z7364,(R u68 Z160 68)⟩,⟨(R u4 Z989 4),(R Z4776 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u65 Z1698 65),(R Z5568 u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2580,Z6453,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z345 4),Z3829,Z7567,(R u4 Z345 4)⟩,⟨Z1160,(R Z4878 u78 78),Z1160,Z1160⟩,⟨Z1945,(R Z5743 u120 120),Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z6744,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4198,Z7819,(R u68 Z574 68)⟩,⟨(R Z1340 u122 122),(R Z5189 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2125 121),(R (R Z5859 u114 114) u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z6937,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4654,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u32 Z1513 32),(R (R Z5404 u114 114) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2356,Z6182,Z2356,Z2356⟩,⟨Z3382,Z7159,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3456,Z7229,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4683 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1557 32),(R Z5460 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6262,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3690,Z7423,(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R Z4802 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1813,Z5680,Z1813,Z1813⟩,⟨Z2671,Z6542,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),Z3886,Z7639,(R u1 Z398 1)⟩,⟨(R u32 Z1200 32),(R Z4901 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1981,Z5808,Z1981,Z1981⟩,⟨(R u117 Z2843 117),Z6789,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z644,Z4306,Z644,Z644⟩,⟨(R u32 Z1395 32),(R Z5281 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2198,Z5978,Z2198,Z2198⟩,⟨(R Z3208 u128 128),Z7041,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3505,Z7294,(R u65 Z33 65)⟩,⟨(R Z915 u114 114),(R Z4719 u120 120),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u79 Z1598 79),(R Z5496 u114 114),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u64 Z2466 64),Z6325,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨Z257,Z3739,Z7448,Z257⟩,⟨Z1103,(R Z4824 u78 78),Z1103,Z1103⟩,⟨(R u68 Z1848 68),Z5701,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2718 u114 114) u120 120),Z6610,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4016 u78 78),Z7674,(R Z465 u42 42)⟩,⟨(R u121 Z1270 121),Z5112,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2033,(R Z5828 u120 120),Z2033,Z2033⟩,⟨(R u57 Z2927 57),Z6835,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z666,Z4396,Z666,Z666⟩,⟨Z1447,Z5320,Z1447,Z1447⟩,⟨(R u106 Z2269 106),Z6050,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u64 Z3276 64),Z7073,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3579,Z7336,(R u68 (R u65 Z115 65) 68)⟩,⟨Z967,(R Z4760 u78 78),Z967,Z967⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5539,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2491,Z6394,Z2491,Z2491⟩⟩,⟨⟨Z310,Z3794,Z7475,Z310⟩,⟨Z1127,(R (R Z4855 u78 78) u120 120),Z1127,Z1127⟩,⟨(R u117 Z1905 117),(R Z5728 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),Z6721,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z543,(R Z4048 u78 78),Z7737,Z543⟩,⟨Z1316,(R Z5172 u114 114),Z1316,Z1316⟩,⟨(R Z2079 u120 120),(R Z5847 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3010 57),Z6889,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4592,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1499,Z5387,Z1499,Z1499⟩,⟨(R Z2318 u47 47),Z6126,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3351,Z7116,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3635,Z7384,(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),(R (R Z4780 u78 78) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1734 u42 42),(R Z5577 u120 120),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2613,Z6466,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z352 4),Z3839,Z7574,(R u4 Z352 4)⟩,⟨Z1165,(R (R Z4883 u78 78) u114 114),Z1165,Z1165⟩,⟨Z1957,Z5750,Z1957,Z1957⟩,⟨(R u53 Z2762 53),Z6755,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4226,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1347,Z5207,Z1347,Z1347⟩,⟨(R u106 Z2164 106),(R Z5863 u120 120),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3104 u122 122) u128 128),Z6961,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨Z771,(R Z4659 u120 120),Z771,Z771⟩,⟨Z1517,Z5409,Z1517,Z1517⟩,⟨Z2363,Z6196,Z2363,Z2363⟩,⟨Z3388,Z7178,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3471,Z7248,(R u65 Z20 65)⟩,⟨Z877,(R Z4696 u120 120),Z877,Z877⟩,⟨Z1564,Z5478,Z1564,Z1564⟩,⟨(R u111 Z2438 111),Z6278,(R u111 Z2438 111),(R u111 Z2438 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3719,Z7428,(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R Z4808 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1817,(R Z5687 u114 114),Z1817,Z1817⟩,⟨Z2680,Z6552,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z422 65),(R Z3958 u120 120),Z7646,(R u65 Z422 65)⟩,⟨(R Z1229 u96 96),Z5065,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2003 u47 47),Z5815,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2847 117),Z6807,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z654,Z4342,Z654,Z654⟩,⟨Z1418,Z5293,Z1418,Z1418⟩,⟨(R u111 Z2216 111),Z5994,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7054,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3534,Z7298,(R u4 (R u1 Z37 1) 4)⟩,⟨Z926,Z4726,Z926,Z926⟩,⟨(R u32 Z1608 32),(R Z5503 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u64 Z2470 64),Z6336,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R Z275 u78 78),Z3756,Z7454,(R Z275 u78 78)⟩,⟨Z1110,(R Z4842 u78 78),Z1110,Z1110⟩,⟨(R u68 Z1857 68),Z5705,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4026 u78 78) u114 114),Z7689,(R u106 Z482 106)⟩,⟨(R u121 Z1277 121),(R Z5134 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2044,(R Z5834 u120 120),Z2044,Z2044⟩,⟨(R u121 Z2941 121),Z6844,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z670,Z4412,Z670,Z670⟩,⟨Z1470,Z5333,Z1470,Z1470⟩,⟨Z2276,Z6070,Z2276,Z2276⟩,⟨(R u64 (R u32 Z3280 32) 64),Z7078,(R u64 (R u32 Z3280 32) 64),(R u64 (R u32 Z3280 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3589,Z7343,(R u4 Z144 4)⟩,⟨(R u4 Z973 4),(R Z4766 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5555 u120 120),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨(R Z2506 u128 128),Z6414,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z323,Z3803,Z7501,Z323⟩,⟨Z1135,(R Z4868 u78 78),Z1135,Z1135⟩,⟨(R u117 Z1914 117),Z5733,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2750 117),Z6733,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4162,Z7755,(R u4 Z554 4)⟩,⟨Z1325,Z5176,Z1325,Z1325⟩,⟨Z2083,Z5851,Z2083,Z2083⟩,⟨(R u57 Z3014 57),Z6907,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z743 79),Z4622,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u32 Z1503 32),Z5396,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u111 Z2325 111),Z6142,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3357,Z7131,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3642,Z7399,(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),(R Z4784 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z1749 106),(R Z5583 u120 120),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2639,Z6486,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z366 68),Z3866,Z7588,(R u68 Z366 68)⟩,⟨Z1177,(R Z4887 u78 78),Z1177,Z1177⟩,⟨Z1963,(R Z5792 u120 120),Z1963,Z1963⟩,⟨(R u117 Z2789 117),Z6769,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4238 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1368,Z5221,Z1368,Z1368⟩,⟨(R u106 Z2171 106),Z5867,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6976,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u32 Z778 32),Z4666,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1533,(R Z5413 u120 120),Z1533,Z1533⟩,⟨(R u106 Z2379 106),Z6214,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3415,Z7191,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,Z7252,(R u65 Z24 65)⟩,⟨Z887,Z4702,Z887,Z887⟩,⟨Z1590,Z5485,Z1590,Z1590⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6298,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩⟩,⟨⟨Z225,Z3726,Z7434,Z225⟩,⟨Z1088,(R Z4812 u78 78),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z5691,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2692,Z6570,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z430 65),(R Z3986 u78 78),Z7654,(R u65 Z430 65)⟩,⟨(R (R Z1233 u96 96) u120 120),Z5074,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2010,(R Z5819 u120 120),Z2010,Z2010⟩,⟨(R u64 Z2876 64),Z6820,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z658,Z4362,Z658,Z658⟩,⟨Z1435,Z5297,Z1435,Z1435⟩,⟨(R u111 Z2233 111),Z6010,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7059,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3543,Z7305,(R u68 (R u65 Z63 65) 68)⟩,⟨Z941,Z4732,Z941,Z941⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5508,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R u64 Z2474 64),Z6358,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z281,Z3778,Z7459,Z281⟩,⟨Z1116,(R Z4846 u78 78),Z1116,Z1116⟩,⟨(R u68 Z1863 68),(R Z5719 u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2736 53),Z6658,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4032 u78 78),Z7699,(R Z514 u15 15)⟩,⟨Z1288,(R Z5144 u120 120),Z1288,Z1288⟩,⟨Z2055,(R (R Z5839 u114 114) u120 120),Z2055,Z2055⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6852,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z678,Z4488,Z678,Z678⟩,⟨Z1478,Z5356,Z1478,Z1478⟩,⟨(R u106 Z2281 106),Z6086,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u64 (R u32 Z3284 32) 64),Z7096,(R u64 (R u32 Z3284 32) 64),(R u64 (R u32 Z3284 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3595,Z7356,(R u4 Z155 4)⟩,⟨(R u4 Z982 4),(R Z4770 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u1 Z1663 1),Z5564,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6430,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3809,Z7525,(R u4 Z335 4)⟩,⟨Z1151,(R (R Z4872 u78 78) u120 120),Z1151,Z1151⟩,⟨Z1935,Z5737,Z1935,Z1935⟩,⟨(R u53 Z2754 53),Z6739,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z561 4),Z4178,Z7787,(R u4 Z561 4)⟩,⟨(R Z1336 u122 122),Z5185,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5855 u114 114),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u64 Z3070 64),Z6920,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4638,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1508,Z5400,Z1508,Z1508⟩,⟨Z2348,Z6162,Z2348,Z2348⟩,⟨Z3375,Z7139,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3651,Z7407,(R u68 Z172 68)⟩,⟨Z1023,(R Z4792 u78 78),Z1023,Z1023⟩,⟨Z1782,Z5655,Z1782,Z1782⟩,⟨(R Z2661 u123 123),Z6506,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u68 Z373 68),Z3876,Z7599,(R u68 Z373 68)⟩,⟨Z1181,(R (R Z4892 u78 78) u114 114),Z1181,Z1181⟩,⟨Z1970,(R Z5798 u120 120),Z1970,Z1970⟩,⟨(R u53 Z2809 53),Z6775,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z619,Z4250,Z619,Z619⟩,⟨Z1373,Z5247,Z1373,Z1373⟩,⟨(R u106 Z2180 106),(R Z5871 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6992,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z4671,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1548 u96 96),Z5422,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u106 Z2386 106),Z6236,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3424,Z7200,Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3441,Z7221,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z4680 u114 114) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1553,Z5430,Z1553,Z1553⟩,⟨(R u111 (R u79 Z2431 79) 111),Z6254,(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩⟩,⟨⟨(R u1 Z180 1),Z3683,Z7417,(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z4797 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1803,Z5661,Z1803,Z1803⟩,⟨Z2668,Z6534,Z2668,Z2668⟩⟩,⟨⟨Z387,Z3883,Z7634,Z387⟩,⟨Z1195,(R (R Z4898 u78 78) u120 120),Z1195,Z1195⟩,⟨Z1975,(R (R Z5803 u114 114) u120 120),Z1975,Z1975⟩,⟨(R u53 Z2820 53),Z6784,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z639 79),Z4296,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1392 u123 123),Z5263,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5966,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7005,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,Z7261,(R u65 Z30 65)⟩,⟨Z911,(R Z4716 u120 120),Z911,Z911⟩,⟨(R u79 Z1595 79),Z5493,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u111 Z2448 111),Z6314,(R u111 Z2448 111),(R u111 Z2448 111)⟩⟩,⟨⟨Z251,Z3735,Z7442,Z251⟩,⟨Z1100,(R Z4819 u78 78),Z1100,Z1100⟩,⟨(R u4 Z1836 4),(R Z5697 u114 114),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6594,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩⟩,⟨⟨Z461,(R Z4004 u78 78),Z7665,Z461⟩,⟨(R u57 Z1248 57),Z5101,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,(R (R Z5824 u114 114) u120 120),Z2030,Z2030⟩,⟨(R u57 Z2916 57),Z6829,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z663,Z4388,Z663,Z663⟩,⟨Z1444,Z5311,Z1444,Z1444⟩,⟨(R Z2266 u42 42),Z6038,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 (R u32 Z3273 32) 64),Z7070,(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3570,Z7333,(R u4 (R u1 Z90 1) 4)⟩,⟨Z961,(R Z4756 u78 78),Z961,Z961⟩,⟨(R u32 Z1618 32),Z5533,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u111 Z2485 111),Z6378,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R Z306 u15 15),Z3789,Z7468,(R Z306 u15 15)⟩,⟨Z1124,(R Z4852 u78 78),Z1124,Z1124⟩,⟨(R u53 Z1885 53),Z5725,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),Z6716,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4039 u78 78),Z7734,(R u79 Z526 79)⟩,⟨Z1311,Z5165,Z1311,Z1311⟩,⟨Z2071,Z5844,Z2071,Z2071⟩,⟨(R u57 Z2955 57),Z6879,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4520,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1496,(R Z5369 u120 120),Z1496,Z1496⟩,⟨Z2293,Z6114,Z2293,Z2293⟩,⟨Z3337,Z7109,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,Z7365,(R u68 Z161 68)⟩,⟨(R u4 Z990 4),(R Z4777 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1700 65),Z5569,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6454,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z346 4),Z3830,Z7568,(R u4 Z346 4)⟩,⟨Z1161,(R (R Z4879 u78 78) u120 120),Z1161,Z1161⟩,⟨Z1948,(R Z5747 u120 120),Z1948,Z1948⟩,⟨(R u53 Z2759 53),Z6746,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4206,Z7833,(R u68 Z577 68)⟩,⟨Z1341,Z5191,Z1341,Z1341⟩,⟨(R u121 Z2126 121),(R Z5860 u114 114),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z6940,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z752 79),Z4656,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1514 32),(R Z5405 u114 114),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2357,Z6186,Z2357,Z2357⟩,⟨Z3384,Z7161,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3458,Z7232,(R u1 Z16 1)⟩,⟨Z859,(R Z4686 u114 114),Z859,Z859⟩,⟨(R u32 Z1558 32),Z5463,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 Z2435 111),Z6266,(R u111 Z2435 111),(R u111 Z2435 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3691,Z7424,(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R Z4804 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1814,(R Z5683 u120 120),Z1814,Z1814⟩,⟨Z2673,Z6546,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z415 65),Z3930,Z7641,(R u65 Z415 65)⟩,⟨Z1205,(R Z4902 u78 78),Z1205,Z1205⟩,⟨Z1984,(R Z5811 u120 120),Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z6791,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z645,Z4310,Z645,Z645⟩,⟨Z1398,Z5285,Z1398,Z1398⟩,⟨(R Z2210 u47 47),Z5982,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3211,Z7042,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3527,Z7295,(R u65 Z34 65)⟩,⟨(R Z916 u114 114),(R Z4720 u120 120),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u79 Z1599 79),(R Z5498 u114 114),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2467,Z6326,Z2467,Z2467⟩⟩,⟨⟨Z258,Z3741,Z7449,Z258⟩,⟨Z1104,(R Z4825 u78 78),Z1104,Z1104⟩,⟨(R u68 Z1851 68),(R Z5702 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2722 53),Z6614,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4022 u78 78),Z7676,(R Z466 u42 42)⟩,⟨(R u121 Z1271 121),Z5113,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2036,Z5831,Z2036,Z2036⟩,⟨(R u57 Z2928 57),Z6839,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z667,(R Z4400 u114 114),Z667,Z667⟩,⟨Z1450,(R Z5323 u120 120),Z1450,Z1450⟩,⟨(R u106 Z2271 106),Z6054,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7075,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3581,Z7337,(R u68 (R u65 Z116 65) 68)⟩,⟨Z968,(R Z4761 u78 78),Z968,Z968⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5540,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2493,Z6402,Z2493,Z2493⟩⟩,⟨⟨(R u79 Z315 79),Z3797,Z7477,(R u79 Z315 79)⟩,⟨Z1128,(R Z4856 u78 78),Z1128,Z1128⟩,⟨(R u117 Z1907 117),Z5729,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z6722,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,Z4122,Z7739,Z546⟩,⟨Z1317,Z5173,Z1317,Z1317⟩,⟨(R Z2080 u120 120),(R Z5848 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3011 57),Z6892,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4596,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1500,Z5389,Z1500,Z1500⟩,⟨(R Z2319 u47 47),Z6130,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3352,Z7118,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3637,Z7386,(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),(R Z4781 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1736 u42 42),Z5580,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2623,Z6470,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z353 4),Z3841,Z7576,(R u4 Z353 4)⟩,⟨Z1172,(R Z4884 u78 78),Z1172,Z1172⟩,⟨Z1959,Z5751,Z1959,Z1959⟩,⟨(R u53 Z2763 53),Z6764,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4228,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1349,Z5208,Z1349,Z1349⟩,⟨(R u106 Z2166 106),(R Z5864 u120 120),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6967,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z773,(R Z4660 u120 120),Z773,Z773⟩,⟨Z1519,Z5410,Z1519,Z1519⟩,⟨Z2364,Z6202,Z2364,Z2364⟩,⟨Z3390,Z7179,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,Z7249,(R u65 Z21 65)⟩,⟨Z879,Z4697,Z879,Z879⟩,⟨Z1566,Z5480,Z1566,Z1566⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6280,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3721,Z7429,(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R Z4809 u78 78) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨Z2681,Z6554,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z424 65),(R Z3980 u78 78),Z7647,(R u65 Z424 65)⟩,⟨(R (R Z1230 u96 96) u120 120),Z5066,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2004,Z5816,Z2004,Z2004⟩,⟨(R u117 Z2848 117),Z6809,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z655,Z4344,Z655,Z655⟩,⟨Z1424,(R Z5294 u120 120),Z1424,Z1424⟩,⟨(R u111 Z2220 111),Z5998,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 Z3265 64),Z7056,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3538,Z7301,(R u4 (R u1 Z38 1) 4)⟩,⟨Z935,Z4728,Z935,Z935⟩,⟨(R u32 Z1609 32),(R Z5504 u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u64 Z2471 64),Z6342,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R Z276 u78 78),Z3758,Z7455,(R Z276 u78 78)⟩,⟨Z1113,(R (R Z4843 u78 78) u114 114),Z1113,Z1113⟩,⟨(R u68 Z1859 68),Z5706,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2728 53),Z6638,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4027 u78 78) u114 114),Z7691,(R Z487 u78 78)⟩,⟨(R u121 Z1279 121),Z5137,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2046,Z5836,Z2046,Z2046⟩,⟨(R u121 Z2942 121),Z6846,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z671,Z4416,Z671,Z671⟩,⟨Z1471,(R Z5336 u120 120),Z1471,Z1471⟩,⟨Z2278,Z6074,Z2278,Z2278⟩,⟨(R u64 Z3281 64),Z7080,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3591,Z7344,(R u4 Z152 4)⟩,⟨(R u4 Z976 4),(R Z4767 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5556,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2507,Z6418,Z2507,Z2507⟩⟩,⟨⟨(R u79 Z327 79),Z3805,Z7502,(R u79 Z327 79)⟩,⟨Z1137,(R Z4869 u78 78),Z1137,Z1137⟩,⟨Z1919,(R Z5734 u120 120),Z1919,Z1919⟩,⟨(R u117 Z2751 117),Z6736,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4166 u114 114),Z7772,(R u4 Z555 4)⟩,⟨Z1326,Z5177,Z1326,Z1326⟩,⟨(R u57 Z2095 57),Z5852,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3015 57),Z6910,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4624,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u32 Z1504 32),(R Z5397 u114 114),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2330,Z6146,Z2330,Z2330⟩,⟨Z3359,Z7132,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3644,Z7400,(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),(R Z4785 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1761 u114 114),Z5585,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2645,Z6494,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z367 68),Z3868,Z7591,(R u68 Z367 68)⟩,⟨Z1178,(R Z4888 u78 78),Z1178,Z1178⟩,⟨Z1965,Z5794,Z1965,Z1965⟩,⟨Z2806,Z6770,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z592 68),(R Z4240 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1369,Z5228,Z1369,Z1369⟩,⟨(R u106 Z2173 106),Z5868,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6978,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z780 u15 15),Z4668,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1535,(R Z5414 u120 120),Z1535,Z1535⟩,⟨(R u106 Z2380 106),Z6218,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3417,Z7192,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,Z7253,(R u65 Z25 65)⟩,⟨Z888,Z4704,Z888,Z888⟩,⟨(R u79 Z1591 79),Z5487,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u111 Z2444 111),Z6302,(R u111 Z2444 111),(R u111 Z2444 111)⟩⟩,⟨⟨Z228,Z3727,Z7435,Z228⟩,⟨Z1090,(R Z4814 u78 78),Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z5692,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2700,Z6574,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z431 65),(R Z3988 u78 78),Z7655,(R u65 Z431 65)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5084 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u111 Z2011 111),Z5820,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u64 Z2877 64),Z6821,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z659,Z4366,Z659,Z659⟩,⟨Z1436,(R Z5302 u114 114),Z1436,Z1436⟩,⟨(R Z2239 u123 123),Z6014,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3269 64),Z7062,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3550,Z7320,(R u68 (R u65 Z64 65) 68)⟩,⟨Z942,(R Z4751 u78 78),Z942,Z942⟩,⟨(R u32 Z1614 32),Z5521,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2476 u47 47),Z6362,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨Z291,Z3780,Z7461,Z291⟩,⟨Z1118,(R Z4847 u78 78),Z1118,Z1118⟩,⟨(R u68 Z1864 68),Z5720,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6666,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4034 u78 78) u120 120),Z7700,(R Z515 u15 15)⟩,⟨Z1299,Z5147,Z1299,Z1299⟩,⟨Z2056,(R Z5840 u114 114),Z2056,Z2056⟩,⟨(R u57 Z2948 57),Z6854,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4498 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1479,(R Z5359 u120 120),Z1479,Z1479⟩,⟨(R u106 Z2282 106),Z6094,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3596,Z7357,(R u4 Z156 4)⟩,⟨(R u4 Z984 4),(R Z4772 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u1 Z1666 1),Z5565,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6434,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3823,Z7527,(R u4 Z339 4)⟩,⟨Z1153,(R Z4875 u78 78),Z1153,Z1153⟩,⟨Z1937,(R (R Z5739 u114 114) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z6740,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4182,Z7792,(R u4 Z563 4)⟩,⟨(R Z1337 u122 122),Z5186,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5856 u114 114),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u64 Z3071 64),Z6923,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4644,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1510,Z5401,Z1510,Z1510⟩,⟨Z2350,Z6170,Z2350,Z2350⟩,⟨Z3376,Z7140,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3671,Z7409,(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R (R Z4793 u78 78) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1787,Z5656,Z1787,Z1787⟩,⟨Z2662,Z6510,Z2662,Z2662⟩⟩,⟨⟨(R u68 Z377 68),Z3878,Z7600,(R u68 Z377 68)⟩,⟨Z1182,(R (R Z4893 u78 78) u114 114),Z1182,Z1182⟩,⟨Z1971,Z5799,Z1971,Z1971⟩,⟨(R u53 Z2810 53),Z6777,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z620 u15 15),Z4252,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1375,Z5250,Z1375,Z1375⟩,⟨(R (R u106 Z2183 106) u122 122),Z5872,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3158,Z6995,Z3158,Z3158⟩⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨(R (R Z1549 u78 78) u96 96),Z5423,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2388,Z6238,Z2388,Z2388⟩,⟨Z3425,Z7203,Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3445,Z7227,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4681 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1554 32),(R Z5450 u120 120),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2432 111),Z6256,(R u111 Z2432 111),(R u111 Z2432 111)⟩⟩,⟨⟨(R u1 Z186 1),Z3684,Z7419,(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z4798 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1805,Z5673,Z1805,Z1805⟩,⟨Z2669,Z6536,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z389 1),Z3884,Z7635,(R u1 Z389 1)⟩,⟨(R u32 Z1196 32),(R (R Z4899 u78 78) u120 120),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z1976,(R Z5804 u114 114),Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z6787,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4298 u120 120),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R Z1393 u123 123),(R Z5264 u120 120),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2189,Z5970,Z2189,Z2189⟩,⟨(R (R Z3206 u122 122) u128 128),Z7023,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7279,(R u65 Z31 65)⟩,⟨(R Z913 u114 114),(R Z4717 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u79 Z1596 79),(R Z5494 u114 114),(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2454,Z6318,Z2454,Z2454⟩⟩,⟨⟨Z253,Z3737,Z7444,Z253⟩,⟨Z1101,(R (R Z4820 u78 78) u114 114),Z1101,Z1101⟩,⟨(R u4 Z1837 4),(R Z5698 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2716 u114 114),Z6602,(R Z2716 u114 114),(R Z2716 u114 114)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4005 u78 78),Z7667,(R Z462 u42 42)⟩,⟨(R u121 Z1265 121),Z5108,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2031,(R Z5826 u114 114),Z2031,Z2031⟩,⟨(R u57 Z2917 57),Z6830,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z664,Z4392,Z664,Z664⟩,⟨(R Z1445 u96 96),Z5312,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2267,Z6042,Z2267,Z2267⟩,⟨(R u64 (R u32 Z3274 32) 64),Z7071,(R u64 (R u32 Z3274 32) 64),(R u64 (R u32 Z3274 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3575,Z7334,(R u4 (R u1 Z91 1) 4)⟩,⟨Z964,(R Z4757 u78 78),Z964,Z964⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5535,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨(R u111 Z2487 111),Z6382,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R Z307 u15 15),Z3791,Z7472,(R Z307 u15 15)⟩,⟨Z1125,(R (R Z4853 u78 78) u114 114),Z1125,Z1125⟩,⟨(R u117 Z1900 117),(R Z5726 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2742 117),Z6718,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z535,(R Z4040 u78 78),Z7735,Z535⟩,⟨Z1313,(R Z5168 u120 120),Z1313,Z1313⟩,⟨(R Z2077 u120 120),Z5845,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3002 57),Z6886,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4538 u120 120),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1497,Z5372,Z1497,Z1497⟩,⟨Z2295,Z6118,Z2295,Z2295⟩,⟨Z3339,Z7112,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3632,Z7366,(R u68 Z162 68)⟩,⟨(R u68 Z999 68),(R (R Z4778 u78 78) u114 114),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1706,Z5570,Z1706,Z1706⟩,⟨Z2582,Z6458,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z347 4),Z3835,Z7569,(R u4 Z347 4)⟩,⟨Z1163,(R Z4881 u78 78),Z1163,Z1163⟩,⟨Z1949,(R Z5748 u120 120),Z1949,Z1949⟩,⟨(R u53 Z2760 53),Z6749,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4222,Z7838,(R u68 Z580 68)⟩,⟨Z1343,Z5192,Z1343,Z1343⟩,⟨(R u121 Z2128 121),(R Z5861 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z6944,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z758,(R Z4657 u120 120),Z758,Z758⟩,⟨(R u32 Z1515 32),(R Z5407 u114 114),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2358,Z6190,Z2358,Z2358⟩,⟨Z3385,Z7168,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3469,Z7238,(R u1 Z17 1)⟩,⟨Z864,(R Z4690 u114 114),Z864,Z864⟩,⟨(R u32 Z1560 32),Z5474,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6270,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3692,Z7425,(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R Z4805 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1815,Z5685,Z1815,Z1815⟩,⟨Z2675,Z6548,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z418 65),(R Z3950 u114 114),Z7643,(R u65 Z418 65)⟩,⟨Z1209,(R Z4903 u78 78),Z1209,Z1209⟩,⟨(R Z1998 u47 47),(R Z5812 u120 120),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2845 117),Z6795,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4336,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u32 Z1401 32),(R Z5288 u120 120),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2212 u47 47),Z5986,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3237 u47 47),Z7043,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨Z35,Z3530,Z7296,Z35⟩,⟨Z917,Z4722,Z917,Z917⟩,⟨(R Z1601 u96 96),Z5500,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u64 Z2468 64),Z6330,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨Z264,Z3743,Z7451,Z264⟩,⟨Z1105,(R Z4838 u78 78),Z1105,Z1105⟩,⟨(R u68 Z1853 68),(R Z5703 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2723 53),Z6622,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4023 u78 78),Z7683,(R u106 Z470 106)⟩,⟨(R u121 Z1274 121),Z5114,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2038,(R Z5832 u120 120),Z2038,Z2038⟩,⟨(R u57 Z2929 57),Z6842,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z668,(R Z4406 u120 120),Z668,Z668⟩,⟨Z1458,Z5326,Z1458,Z1458⟩,⟨(R u106 Z2272 106),Z6058,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u64 Z3278 64),Z7076,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3585,Z7339,(R u68 (R u65 Z117 65) 68)⟩,⟨Z969,(R Z4763 u78 78),Z969,Z969⟩,⟨(R u32 Z1623 32),Z5541,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2495,Z6406,Z2495,Z2495⟩⟩,⟨⟨(R u79 Z321 79),Z3799,Z7479,(R u79 Z321 79)⟩,⟨Z1129,(R Z4857 u78 78),Z1129,Z1129⟩,⟨(R u117 Z1909 117),Z5730,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z6725,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4124,Z7743,(R u4 Z548 4)⟩,⟨Z1320,(R Z5174 u120 120),Z1320,Z1320⟩,⟨(R Z2081 u120 120),(R Z5849 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3012 57),Z6895,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4606 u120 120),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u32 Z1501 32),Z5390,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2320,Z6134,Z2320,Z2320⟩,⟨Z3353,Z7122,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3639,Z7393,(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),(R Z4782 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1738 u42 42),(R Z5581 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2634,Z6474,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z361 68),Z3854,Z7578,(R u68 Z361 68)⟩,⟨Z1174,(R (R Z4885 u78 78) u120 120),Z1174,Z1174⟩,⟨Z1961,Z5752,Z1961,Z1961⟩,⟨(R u117 Z2787 117),Z6767,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4230 u114 114),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1358,Z5215,Z1358,Z1358⟩,⟨(R u106 Z2167 106),(R Z5865 u120 120),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6972,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 Z774 32),Z4662,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1520,Z5411,Z1520,Z1520⟩,⟨Z2368,Z6206,Z2368,Z2368⟩,⟨Z3412,Z7188,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3475,Z7250,(R u65 Z22 65)⟩,⟨Z882,Z4698,Z882,Z882⟩,⟨Z1568,Z5481,Z1568,Z1568⟩,⟨(R u111 Z2441 111),Z6286,(R u111 Z2441 111),(R u111 Z2441 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3722,Z7430,(R u65 Z218 65)⟩,⟨Z1076,(R Z4810 u78 78),Z1076,Z1076⟩,⟨(R u4 Z1822 4),(R Z5689 u120 120),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2690,Z6556,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z427 65),(R Z3982 u78 78),Z7648,(R u65 Z427 65)⟩,⟨(R Z1231 u120 120),Z5071,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u111 Z2008 111),(R Z5817 u114 114),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2871,Z6818,Z2871,Z2871⟩⟩,⟨⟨Z656,(R Z4354 u120 120),Z656,Z656⟩,⟨Z1429,Z5295,Z1429,Z1429⟩,⟨(R u111 Z2222 111),Z6002,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3266 64),Z7057,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3539,Z7302,(R u4 (R u1 Z39 1) 4)⟩,⟨Z938,Z4729,Z938,Z938⟩,⟨(R u32 Z1611 32),(R Z5505 u120 120),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2472,Z6350,Z2472,Z2472⟩⟩,⟨⟨(R Z279 u78 78),Z3763,Z7456,(R Z279 u78 78)⟩,⟨Z1114,(R Z4844 u78 78),Z1114,Z1114⟩,⟨(R u68 Z1860 68),Z5707,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2729 53),Z6646,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,(R (R Z4028 u78 78) u114 114),Z7692,Z493⟩,⟨(R u121 Z1280 121),Z5140,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2052,Z5837,Z2052,Z2052⟩,⟨(R u121 Z2943 121),Z6850,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z672,Z4420,Z672,Z672⟩,⟨Z1472,Z5337,Z1472,Z1472⟩,⟨(R u106 Z2279 106),Z6078,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z7087,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3593,Z7349,(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R Z4768 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u32 Z1627 32),Z5557,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6422,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z330,Z3806,Z7512,Z330⟩,⟨Z1141,(R (R Z4870 u78 78) u114 114),Z1141,Z1141⟩,⟨Z1924,Z5735,Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z6737,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4174 u120 120),Z7782,(R u4 Z557 4)⟩,⟨Z1328,(R (R Z5179 u114 114) u120 120),Z1328,Z1328⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5853 u114 114) u120 120),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3052,Z6917,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z745 79),Z4632,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1505,Z5398,Z1505,Z1505⟩,⟨(R u111 Z2336 111),Z6150,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3372,Z7133,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3647,Z7402,(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),(R Z4787 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨Z2649,Z6498,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z371 68),Z3873,Z7592,(R u68 Z371 68)⟩,⟨Z1179,(R (R (R Z4890 u78 78) u114 114) u120 120),Z1179,Z1179⟩,⟨Z1968,(R Z5796 u114 114),Z1968,Z1968⟩,⟨(R u53 Z2807 53),Z6773,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z599,Z4242,Z599,Z599⟩,⟨Z1370,(R Z5231 u120 120),Z1370,Z1370⟩,⟨(R u106 Z2175 106),(R Z5869 u120 120),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6982,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z791 79),Z4669,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1544,Z5416,Z1544,Z1544⟩,⟨Z2382,Z6226,Z2382,Z2382⟩,⟨Z3418,Z7194,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,Z7255,(R u65 Z27 65)⟩,⟨Z890,Z4706,Z890,Z890⟩,⟨Z1592,(R Z5490 u120 120),Z1592,Z1592⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6306,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩⟩,⟨⟨Z248,Z3729,Z7436,Z248⟩,⟨Z1093,(R Z4815 u78 78),Z1093,Z1093⟩,⟨(R u4 Z1831 4),(R Z5693 u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2701,Z6578,Z2701,Z2701⟩⟩,⟨⟨Z436,(R Z3992 u78 78),Z7656,Z436⟩,⟨Z1235,Z5087,Z1235,Z1235⟩,⟨(R u111 Z2012 111),Z5821,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2878,Z6823,Z2878,Z2878⟩⟩,⟨⟨Z660,Z4368,Z660,Z660⟩,⟨(R Z1441 u96 96),(R Z5307 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2242,Z6022,Z2242,Z2242⟩,⟨(R u64 Z3270 64),Z7063,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3563,Z7321,(R u68 (R u65 Z65 65) 68)⟩,⟨Z954,(R Z4752 u78 78),Z954,Z954⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5525,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R u111 Z2481 111),Z6366,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R Z302 u15 15),Z3783,Z7462,(R Z302 u15 15)⟩,⟨Z1119,(R Z4848 u78 78),Z1119,Z1119⟩,⟨Z1865,(R Z5721 u120 120),Z1865,Z1865⟩,⟨(R u117 Z2738 117),Z6674,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z517,(R (R Z4035 u78 78) u120 120),Z7701,Z517⟩,⟨Z1302,Z5158,Z1302,Z1302⟩,⟨Z2058,(R Z5841 u114 114),Z2058,Z2058⟩,⟨(R u57 Z2950 57),Z6869,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4502,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1481,Z5362,Z1481,Z1481⟩,⟨(R u106 Z2284 106),Z6102,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3613,Z7358,(R u4 Z157 4)⟩,⟨(R u4 Z986 4),(R Z4773 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u65 Z1689 65),(R Z5566 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6442,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3826,Z7535,(R u4 Z340 4)⟩,⟨Z1157,(R Z4876 u78 78),Z1157,Z1157⟩,⟨Z1939,(R Z5740 u114 114),Z1939,Z1939⟩,⟨(R u53 Z2756 53),Z6742,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4186,Z7801,(R u4 Z564 4)⟩,⟨(R Z1338 u122 122),(R Z5187 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2121 121),(R (R Z5857 u114 114) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3072,Z6934,Z3072,Z3072⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4650 u114 114),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u32 Z1511 32),Z5402,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2351,Z6174,Z2351,Z2351⟩,⟨Z3378,Z7141,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3674,Z7411,(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R Z4794 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1788,(R Z5657 u114 114),Z1788,Z1788⟩,⟨(R Z2665 u123 123),Z6514,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,Z7601,(R u68 Z378 68)⟩,⟨(R u32 Z1184 32),(R (R Z4894 u78 78) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1972,Z5800,Z1972,Z1972⟩,⟨(R u53 Z2817 53),Z6781,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z621 u15 15),Z4254,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R Z1389 u123 123),Z5251,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R (R u106 Z2185 106) u122 122),Z5954,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u64 Z3174 64),Z6996,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4674 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5424,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),Z6242,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3427,Z7205,Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37149 ok37149)
