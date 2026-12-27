import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s31437 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 15570108464) (lf 90117)) (node (lf 15369412773) (lf 136348368306266) (lf 15369412773) (lf 15369412773)) (node (lf 14564335817) (lf 113255738097718) (lf 14564335817) (lf 14564335817)) (node (lf 15638257833) (lf 990873291277369356) (lf 15638257833) (lf 15638257833))) (node (node (lf 1646761) (lf 3408249) (lf 1646761) (lf 1646761)) (node (lf 1071961176664260774) (lf 117653515976732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395977) (lf 9371972912422530613306) (lf 53331750395977) (lf 53331750395977)) (node (lf 974899) (lf 990895281644470286) (lf 974899) (lf 974899))) (node (node (lf 10403094675) (lf 918829990421299246) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 6862999539014284247086) (lf 66524279136309) (lf 66524279136309)) (node (lf 119311441649815) (lf 1135030259721961562) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 6936804516513626652694) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 18143888187405) (lf 136348502523958) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819341497) (lf 927840484519755828) (lf 12819341497) (lf 12819341497)) (node (lf 123710025212113) (lf 15235022880) (lf 123710025212113) (lf 123710025212113)) (node (lf 3227925) (lf 7969885240535582031904) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3473751) (lf 990896384243122236) (lf 1204363)) (node (lf 1384489) (lf 1117018059967332359) (lf 1384489) (lf 1384489)) (node (lf 12249124497688531386436) (lf 139646433181750) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 122055186317324) (lf 909387) (lf 909387))) (node (node (lf 13624369291) (lf 3408255) (lf 13624369291) (lf 13624369291)) (node (lf 12148170899) (lf 1135009369000722460) (lf 12148170899) (lf 12148170899)) (node (lf 14027432081) (lf 1144026463994593356) (lf 14027432081) (lf 14027432081)) (node (lf 2056371) (lf 6789077440436839301140) (lf 2056371) (lf 2056371))) (node (node (lf 810731505810817156) (lf 1135002772669693998) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1116994424494424216) (lf 1035923578652377134) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287348809) (lf 9372081019704308629600) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 14765178902) (lf 2072827) (lf 2072827))) (node (node (lf 10403111055) (lf 1008908580172857402) (lf 10403111055) (lf 10403111055)) (node (lf 13624729795) (lf 8412634130898297126964) (lf 13624729795) (lf 13624729795)) (node (lf 811075) (lf 15235514416) (lf 811075) (lf 811075)) (node (lf 3473693) (lf 8560118002699601379364) (lf 3473693) (lf 3473693)))) (node (node (node (lf 122887) (lf 3440993) (lf 990900782423916606) (lf 122887)) (node (lf 15637881001) (lf 1144050653250650117) (lf 15637881001) (lf 15637881001)) (node (lf 990906280989720716) (lf 918836584605384762) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 8389501029) (lf 1044956069225103372) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961593105863866925062) (lf 98959536390149) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025196665124454420) (lf 1117005965339246620) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352197) (lf 1135020364117262414) (lf 14564352197) (lf 14564352197)) (node (lf 16980549861) (lf 122055723188244) (lf 16980549861) (lf 16980549861))) (node (node (lf 5972893717) (lf 98964972716084) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 918829987535618094) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711885001) (lf 1022420479036063758) (lf 16711885001) (lf 16711885001)) (node (lf 14093884496544902529086) (lf 990893083426488346) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1318945) (lf 1026932874152804428) (lf 1318945) (lf 1318945)) (node (lf 56630687948871) (lf 1026919677798596660) (lf 56630687948871) (lf 56630687948871)) (node (lf 1099005867797004452) (lf 12617474108) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3211569) (lf 999902482509824038) (lf 3211569) (lf 3211569)))) (node (node (node (lf 598033) (lf 3309929) (lf 14899773508) (lf 598033)) (node (lf 12684927117) (lf 1144009971319816220) (lf 12684927117) (lf 12684927117)) (node (lf 122609439695047) (lf 8412679170193105797178) (lf 122609439695047) (lf 122609439695047)) (node (lf 16040911023) (lf 7969714093854136991758) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 125351036682245) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 1026943867054456860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1098999269451923604) (lf 1135024762163773526) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 7986667575) (lf 122060555845652) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437539397651) (lf 102263507337270) (lf 32437539397651) (lf 32437539397651)) (node (lf 2072765) (lf 1135002771931217966) (lf 2072765) (lf 2072765)) (node (lf 140202833862871) (lf 1022408384944848918) (lf 140202833862871) (lf 140202833862871)) (node (lf 3211529) (lf 120957016866848) (lf 3211529) (lf 3211529))) (node (node (lf 11208532131) (lf 1008923973335646294) (lf 11208532131) (lf 11208532131)) (node (lf 5436416071) (lf 9372062981116543303732) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 1802339) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359035) (lf 12348489776) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3375437) (lf 103366441533496) (lf 155659)) (node (lf 30239724199971) (lf 139646903238746) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302231115) (lf 1144027563506122806) (lf 5302231115) (lf 5302231115)) (node (lf 15638241481) (lf 5903651734897633214476) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812045835) (lf 3506553) (lf 1812045835) (lf 1812045835)) (node (lf 8781505959233624260750) (lf 126450682740764) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573325) (lf 9298276008120105762874) (lf 123709085573325) (lf 123709085573325)) (node (lf 111830139851395718072385586) (lf 999903580410855438) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013723795) (lf 95666572050478) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 810743596478529582) (lf 66524279119897) (lf 66524279119897)) (node (lf 118211661586583) (lf 1135033558256894042) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641107641) (lf 990895282181341206) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10478020865789331144716) (lf 139646432886789) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 104466222612640) (lf 1135006070465806388) (lf 104466222612640) (lf 104466222612640)) (node (lf 123710025113761) (lf 1022418281623388198) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162391) (lf 114359947362336) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3227993) (lf 108864268189756) (lf 1597587)) (node (lf 7046766631) (lf 1144039658604183652) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531337228) (lf 1135030259721961526) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 990895281510252556) (lf 614443) (lf 614443))) (node (node (lf 81000833945388945089052676) (lf 3539327) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1482805) (lf 112156226453532) (lf 1482805) (lf 1482805)) (node (lf 1728595) (lf 9372081008709192351820) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 7674539170375017906196) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546404981246148614) (lf 98964972421172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638710399003) (lf 7527109347266800336942) (lf 34638710399003) (lf 34638710399003)) (node (lf 12691792317210438467608) (lf 9298276032309361573990) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065756268) (lf 990879889286758426) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14966546575) (lf 1035930175722176517) (lf 14966546575) (lf 14966546575)) (node (lf 11953832472922519257092) (lf 7896134304032744914996) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1859747) (lf 1007664) (lf 1859747) (lf 1859747)) (node (lf 3244321) (lf 14765293604) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1171591) (lf 3375461) (lf 990910678028714046) (lf 1171591)) (node (lf 1433771) (lf 810743593928343580) (lf 1433771) (lf 1433771)) (node (lf 12322920481182758551622) (lf 9150503897146556252218) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523735143) (lf 999880490666328078) (lf 8523735143) (lf 8523735143))) (node (node (lf 13892706443) (lf 3624108037) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995749) (lf 1008923970718318620) (lf 103915996995749) (lf 103915996995749)) (node (lf 16443482329) (lf 9371954909019137376334) (lf 16443482329) (lf 16443482329)) (node (lf 16443547829) (lf 7674692292762348781588) (lf 16443547829) (lf 16443547829))) (node (node (lf 10268893333) (lf 1035926877187244037) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504349) (lf 8265069182209072152622) (lf 33539064504349) (lf 33539064504349)) (node (lf 9150593986187843141784) (lf 124809469083662) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1148555360443678942) (lf 990895282449776666) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10625756950164750401552) (lf 1135019264605519877) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118210990497987) (lf 1144013269855060020) (lf 118210990497987) (lf 118210990497987)) (node (lf 57731273252903) (lf 15235268670) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 999903582021468198) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253511) (lf 3457387) (lf 14765654096) (lf 1253511)) (node (lf 12617810060) (lf 927840484519739420) (lf 12617810060) (lf 12617810060)) (node (lf 122609439662223) (lf 9371909862027747311674) (lf 122609439662223) (lf 122609439662223)) (node (lf 16040927441) (lf 90169483231246) (lf 16040927441) (lf 16040927441))) (node (node (lf 14026940559) (lf 126452897726492) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 1144037459110920220) (lf 34638441930791) (lf 34638441930791)) (node (lf 47834326425623) (lf 9150593984532266614870) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 6936669408524805292054) (lf 17114783975) (lf 17114783975))) (node (node (lf 50031738707979) (lf 113254932594695) (lf 50031738707979) (lf 50031738707979)) (node (lf 69823216705583) (lf 9150593962542034059310) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699579599) (lf 1044959918186889238) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 101165807632416) (lf 3326217) (lf 3326217))) (node (node (lf 12013854883) (lf 1035945571099918422) (lf 12013854883) (lf 12013854883)) (node (lf 5973286981) (lf 963872580610506806) (lf 5973286981) (lf 5973286981)) (node (lf 57731273498697) (lf 1859806) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506491) (lf 120959030247472) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3359055) (lf 114361557975096) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1117015861950873696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107521035) (lf 1035945568885194806) (lf 6107521035) (lf 6107521035)) (node (lf 16712016073) (lf 720652909414711308) (lf 16712016073) (lf 16712016073))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 918836583665713180) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 927853679464792140) (lf 14027448521) (lf 14027448521)) (node (lf 2007251) (lf 114358739402766) (lf 2007251) (lf 2007251))) (node (node (lf 7748434236364146507923) (lf 1035923578652311557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11511308765289616048152) (lf 9371756733043346669614) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804116066455) (lf 1144052852273938522) (lf 135804116066455) (lf 135804116066455)) (node (lf 1121531563521802424) (lf 999903580947726358) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12819112091) (lf 918836583665713157) (lf 12819112091) (lf 12819112091)) (node (lf 12752191648) (lf 7896044232040197341236) (lf 12752191648) (lf 12752191648)) (node (lf 123709622460577) (lf 1022435873809694758) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293463) (lf 14899478560) (lf 3293463) (lf 3293463)))) (node (node (node (lf 172037) (lf 3391835) (lf 999917877149237308) (lf 172037)) (node (lf 3825606697) (lf 1135033558256893957) (lf 3825606697) (lf 3825606697)) (node (lf 121510062301381) (lf 1144039658134208566) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958091) (lf 104463000387596) (lf 1958091) (lf 1958091))) (node (node (lf 13758472331) (lf 113258757996549) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286613) (lf 1117004865827602460) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 8486466157483194499150) (lf 6107586579) (lf 6107586579)) (node (lf 8121131061) (lf 6936696429023057936404) (lf 8121131061) (lf 8121131061))) (node (node (lf 963853893275631750) (lf 918833285130780677) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 94905178124558541550600218) (lf 8264979110216524578862) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384969) (lf 1022401787203895308) (lf 14564384969) (lf 14564384969)) (node (lf 14020088513050675347516) (lf 6789149501329412243482) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841495) (lf 1116994970222804997) (lf 14966841495) (lf 14966841495)) (node (lf 13758963909) (lf 9150512901047276126260) (lf 13758963909) (lf 13758963909)) (node (lf 107598678076773038304280644) (lf 124809469427768) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 122056931147814) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204807) (lf 3539301) (lf 14765506622) (lf 204807)) (node (lf 11745452195) (lf 927837185984806940) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945547) (lf 927843783860142138) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735087) (lf 7305586271203111387150) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 112155286536197) (lf 1140973581) (lf 1140973581)) (node (lf 103916265447573) (lf 1135024762163740700) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443449493) (lf 9371981930616901648462) (lf 16443449493) (lf 16443449493)) (node (lf 8121147495) (lf 103364025614356) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 1116991671687872519) (lf 10805780629) (lf 10805780629)) (node (lf 1423205656064065564) (lf 963865983809404974) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1558312547386998810) (lf 16845488142) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 9408965512754617893054) (lf 118757591285786) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15100813465) (lf 1026933971449659397) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 9298167918430513791028) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777095) (lf 1044959921408114758) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 999917875672842278) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3359091) (lf 1818844) (lf 1253509)) (node (lf 34637904994319) (lf 1026919677798285340) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781587041621250719886) (lf 1135009369000984634) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1949904) (lf 91268994875406) (lf 1949904) (lf 1949904))) (node (node (lf 936836693155233932) (lf 138547525812252) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 34638307680279) (lf 1144039658134208540) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104419557713690646) (lf 9371972927815693402198) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2039929) (lf 7969714098252183502870) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 9060433974) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 9371972905825460846638) (lf 1564859) (lf 1564859)) (node (lf 1144037465621446862) (lf 1022420479841370138) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3162383) (lf 999902482107170848) (lf 3162383) (lf 3162383))) (node (node (lf 10773132748219717271556) (lf 1135024762768031830) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 7047159881) (lf 1035930175722176566) (lf 7047159881) (lf 7047159881)) (node (lf 13282128667113555558440) (lf 639588116121894924) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309887) (lf 13153894448) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 122060556140600) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1035953265466703877) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198019) (lf 123151745499190) (lf 13893198019) (lf 13893198019)) (node (lf 893027) (lf 87970325725196) (lf 893027) (lf 893027))) (node (node (lf 10403045515) (lf 3506557) (lf 10403045515) (lf 10403045515)) (node (lf 3691405347) (lf 1008908577555300380) (lf 3691405347) (lf 3691405347)) (node (lf 123709085556937) (lf 963882476483821644) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023635) (lf 14765113358) (lf 2023635) (lf 2023635))) (node (node (lf 10182836929063844724740) (lf 1116988374025961518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136901614280873) (lf 963865983540707374) (lf 136901614280873) (lf 136901614280873)) (node (lf 9076770979996205891734) (lf 9298194964217533874272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 114359276273686) (lf 1024123) (lf 1024123))) (node (node (lf 14966595735) (lf 927843786880041018) (lf 14966595735) (lf 14966595735)) (node (lf 5570601027) (lf 9297996781644673400884) (lf 5570601027) (lf 5570601027)) (node (lf 1013431976446263456) (lf 124806918242352) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3244315) (lf 122056796930084) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1220741) (lf 3539291) (lf 1044957171957956668) (lf 1220741)) (node (lf 12416524455) (lf 1144040758250029158) (lf 12416524455) (lf 12416524455)) (node (lf 990906280989769924) (lf 1144050653250650166) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2056395) (lf 990900779068473356) (lf 2056395) (lf 2056395))) (node (node (lf 43433863553039) (lf 138547525812229) (lf 43433863553039) (lf 43433863553039)) (node (lf 93089501971846011145191444) (lf 113255738097692) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728659) (lf 1008919572671840334) (lf 1728659) (lf 1728659)) (node (lf 16980582645) (lf 7231862348601457147924) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410071) (lf 927840484519739399) (lf 3825410071) (lf 3825410071)) (node (lf 103916399648923) (lf 9297996778346138517550) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709622509721) (lf 15234859020) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104999932092) (lf 91269800181786) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 999903581619568790) (lf 1135009369605242938) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 8412634141899923931268) (lf 9150548929844295155764) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 107598678076771388835266596) (lf 1022425979681292348) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408175) (lf 8560118003799113007142) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335877) (lf 3457383) (lf 8560181070686570725444) (lf 335877)) (node (lf 12550758539) (lf 1026916379263352860) (lf 12550758539) (lf 12550758539)) (node (lf 114912858267791) (lf 9298086856935755857978) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958095) (lf 999883789201260558) (lf 1958095) (lf 1958095))) (node (node (lf 2214731789) (lf 6040027141) (lf 2214731789) (lf 2214731789)) (node (lf 6936804533563976614036) (lf 126450683035676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16443285653) (lf 1008923970718351446) (lf 16443285653) (lf 16443285653)) (node (lf 8523800663) (lf 108861583835156) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563942553) (lf 1144013270325116980) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 9371909855430677545006) (lf 12685107381) (lf 12685107381)) (node (lf 16980386013) (lf 1022418280415428628) (lf 16980386013) (lf 16980386013)) (node (lf 3482023) (lf 7969741125347505913888) (lf 3482023) (lf 3482023))) (node (node (lf 15100813465) (lf 1135020364117164037) (lf 15100813465) (lf 15100813465)) (node (lf 8486466157489772093574) (lf 9150620987438333214772) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 135805189808295) (lf 124809469689944) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211577) (lf 14899527718) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1384593) (lf 3506547) (lf 1384593) (lf 1384593)) (node (lf 91277957943849737030778894) (lf 1144013269854748700) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1712209) (lf 9150593969139103825978) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 122055320535054) (lf 958547) (lf 958547))) (node (node (lf 1812127763) (lf 95666437537838) (lf 1812127763) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 1135043453861691420) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881991) (lf 9372081014206750490710) (lf 122610110881991) (lf 122610110881991)) (node (lf 13872496543863466164280) (lf 7231862349700968775702) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537319477275) (lf 125351036895239) (lf 33537319477275) (lf 33537319477275)) (node (lf 2089151) (lf 9372062977818008420398) (lf 2089151) (lf 2089151)) (node (lf 193520556769312) (lf 124805307564064) (lf 193520556769312) (lf 193520556769312)) (node (lf 3293455) (lf 990899680899006496) (lf 3293455) (lf 3293455))) (node (node (lf 12148056227) (lf 125351037190149) (lf 12148056227) (lf 12148056227)) (node (lf 15638012103) (lf 1008918473160097846) (lf 15638012103) (lf 15638012103)) (node (lf 15638257893) (lf 5682263784414951669772) (lf 15638257893) (lf 15638257893)) (node (lf 3195205) (lf 14496235568) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7010609525898806263864) (lf 155653)) (node (lf 8412526037914533249156) (lf 138546787336197) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638077641) (lf 1008919572671742006) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915977) (lf 999880490532110348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379454317793767374980) (lf 3424633) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1071952929991475342) (lf 6040240156) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750395921) (lf 9150620990736868098106) (lf 53331750395921) (lf 53331750395921)) (node (lf 811091) (lf 999902480899211278) (lf 811091) (lf 811091))) (node (node (lf 12013707411) (lf 927837189676056622) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136297) (lf 7527082325669036064814) (lf 66524279136297) (lf 66524279136297)) (node (lf 135804250415255) (lf 1144037459110920282) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 990893083158052886) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 33537319477269) (lf 138546787041285) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819341473) (lf 98962086740020) (lf 12819341473) (lf 12819341473)) (node (lf 123710025212065) (lf 1022418281489170468) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277077) (lf 999907979665391648) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3490135) (lf 104466221613116) (lf 1335435)) (node (lf 2751782949) (lf 1135032458745249797) (lf 2751782949) (lf 2751782949)) (node (lf 12248998395249496195084) (lf 1026943867054456886) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 909355) (lf 9395634188) (lf 909355) (lf 909355))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1144016568389681180) (lf 12550824099) (lf 12550824099)) (node (lf 15101206729) (lf 9150593979034708475980) (lf 15101206729) (lf 15101206729)) (node (lf 1859795) (lf 82473304375316) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 1144009971790233646) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1116988373153005614) (lf 1531963) (lf 1531963)) (node (lf 66526963769431) (lf 9298194966416557129828) (lf 66526963769431) (lf 66526963769431)) (node (lf 2089211) (lf 14899396630) (lf 2089211) (lf 2089211))) (node (node (lf 12819062935) (lf 1026922976333217797) (lf 12819062935) (lf 12819062935)) (node (lf 14161600707) (lf 8486421107193269551156) (lf 14161600707) (lf 14161600707)) (node (lf 1876195) (lf 15235530800) (lf 1876195) (lf 1876195)) (node (lf 3522845) (lf 999902482375606308) (lf 3522845) (lf 3522845)))) (node (node (node (lf 188423) (lf 3490145) (lf 999907981678657598) (lf 188423)) (node (lf 1044936279962468516) (lf 1144052852273938437) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 14765096972) (lf 7315693645) (lf 7315693645))) (node (node (lf 11745239183) (lf 98964972404764) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447603) (lf 1135020364117164060) (lf 103916265447603) (lf 103916265447603)) (node (lf 14564352149) (lf 1144027563506221134) (lf 14564352149) (lf 14564352149)) (node (lf 2072821) (lf 9932505108) (lf 2072821) (lf 2072821))) (node (node (lf 3825475609) (lf 1026919677798285317) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 9298077843139431333934) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711884953) (lf 1022425976594284558) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832141374) (lf 101165404979226) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 53328528777241) (lf 1035940071326973957) (lf 53328528777241) (lf 53328528777241)) (node (lf 98530627489893313900199942) (lf 1035926877187555380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1044961022799544484) (lf 16845865020) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244337) (lf 103365233573926) (lf 3244337) (lf 3244337)))) (node (node (node (lf 79791760605869320014184452) (lf 3342697) (lf 122060556255302) (lf 79791760605869320014184452)) (node (lf 12617859236) (lf 98959670804508) (lf 12617859236) (lf 12617859236)) (node (lf 113813078204559) (lf 8486466146488078221370) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114718415) (lf 990879888481452046) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436219409) (lf 125351036682247) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 1035951066443415580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1761367) (lf 1144031961552732246) (lf 1761367) (lf 1761367)) (node (lf 17114800375) (lf 14765162516) (lf 17114800375) (lf 17114800375))) (node (node (lf 32437539397643) (lf 102263641554998) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564735) (lf 1144009971320176686) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 1022418280549646358) (lf 15101321431) (lf 15101321431)) (node (lf 3227913) (lf 10737811488) (lf 3227913) (lf 3227913))) (node (node (lf 11476967587) (lf 1026938369496236037) (lf 11476967587) (lf 11476967587)) (node (lf 5973286983) (lf 9372080995515052818484) (lf 5973286983) (lf 5973286983)) (node (lf 9076870067985174806694) (lf 1859804) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391803) (lf 120958896013360) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3440973) (lf 990896383974686776) (lf 286731)) (node (lf 56628540203047) (lf 1035951066443415557) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 117653784674358) (lf 6107537483) (lf 6107537483)) (node (lf 15638241449) (lf 6936669403027247153164) (lf 15638241449) (lf 15638241449))) (node (node (lf 1812062219) (lf 3187075) (lf 1812062219) (lf 1812062219)) (node (lf 1369121227842846736) (lf 136347495350300) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027448525) (lf 9372062984415078187066) (lf 14027448525) (lf 14027448525)) (node (lf 2023669) (lf 104463134605326) (lf 2023669) (lf 2023669))) (node (node (lf 14161207443) (lf 1008901983103090734) (lf 14161207443) (lf 14161207443)) (node (lf 11511025036863824265240) (lf 8264952088618760306734) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 135804653068487) (lf 1144040757645852762) (lf 135804653068487) (lf 135804653068487)) (node (lf 136904835801273) (lf 999902481436082198) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10478020867438799912972) (lf 139646903238710) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12752224440) (lf 1144013269854765108) (lf 12752224440) (lf 12752224440)) (node (lf 123709890961617) (lf 1022420480646676518) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211543) (lf 990910676015448096) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3277145) (lf 999913479102660668) (lf 1597603)) (node (lf 3288670245) (lf 1144039658738401380) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 1144037459110920246) (lf 121510062301387) (lf 121510062301387)) (node (lf 109412288176133264657432618) (lf 999902480764993548) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887797105876965343236) (lf 9059926021) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339638579221) (lf 1008918473160097820) (lf 31339638579221) (lf 31339638579221)) (node (lf 6107619411) (lf 963883575995449422) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 990876590349172756) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238889312262) (lf 837768490630152197) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638576050203) (lf 7600896323561772761134) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900403601495359512) (lf 9372081023002843512934) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347516) (lf 999887088541499418) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14966841499) (lf 1035930177802911802) (lf 14966841499) (lf 14966841499)) (node (lf 97926681079912863791333380) (lf 927840485325258804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 2056240) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 14899511332) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1237127) (lf 3424613) (lf 118760007204926) (lf 1237127)) (node (lf 1400995) (lf 95661135872028) (lf 1400995) (lf 1400995)) (node (lf 12322920481182758551566) (lf 9298077849736501100602) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7449927759) (lf 81373390077966) (lf 7449927759) (lf 7449927759))) (node (node (lf 13892968591) (lf 9060139036) (lf 13892968591) (lf 13892968591)) (node (lf 103915996995733) (lf 1026938369496236060) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832836757) (lf 9298185947122674466894) (lf 14832836757) (lf 14832836757)) (node (lf 2007221) (lf 7969840197942238478356) (lf 2007221) (lf 2007221))) (node (node (lf 10805780631) (lf 1035926879268028468) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 9150512897748741242926) (lf 68723570860085) (lf 68723570860085)) (node (lf 50033349713947) (lf 9530269710) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443678910) (lf 103364428267546) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1297089471455625232) (lf 1135019265209892940) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 127008023060679) (lf 8412724202890844700724) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798918) (lf 16845881406) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 104464745218086) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3539307) (lf 14899871824) (lf 1384583)) (node (lf 1433647) (lf 963869282075574300) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 1008908577555562554) (lf 131405532684431) (lf 131405532684431)) (node (lf 15973810384) (lf 6936723447322287325198) (lf 15973810384) (lf 15973810384))) (node (node (lf 10805715085) (lf 136347495137285) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 1035953265466703900) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426780905495) (lf 9298167937122211463254) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783959) (lf 990876590483390486) (lf 17114783959) (lf 17114783959))) (node (node (lf 10404224881745549475850) (lf 113258757996598) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 69823216672815) (lf 9298167915131978907694) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967038159) (lf 15234940950) (lf 14967038159) (lf 14967038159)) (node (lf 3195149) (lf 7674692299359418548256) (lf 3195149) (lf 3195149))) (node (node (lf 8338730055520019054755) (lf 1117010363385823237) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028805) (lf 102260621656118) (lf 7047028805) (lf 7047028805)) (node (lf 57731273498665) (lf 2056414) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522875) (lf 122058541875248) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 990910677626060856) (lf 77978150488493595035746308)) (node (lf 127005338443943) (lf 1135030260326170720) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893214411) (lf 1117010363385823286) (lf 13893214411) (lf 13893214411)) (node (lf 16712016041) (lf 6936696424625011425292) (lf 16712016041) (lf 16712016041))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 927843783054671900) (lf 3691421747) (lf 3691421747)) (node (lf 15101206735) (lf 8265069198701746569292) (lf 15101206735) (lf 15101206735)) (node (lf 2007219) (lf 999917874062229518) (lf 2007219) (lf 2007219))) (node (node (lf 1220629) (lf 1035923580733145134) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 837765192095285294) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571270) (lf 9150612004428334268512) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9187586568371679461560) (lf 104463671476246) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14966595739) (lf 918836587491065914) (lf 14966595739) (lf 14966595739)) (node (lf 12617973920) (lf 8264979113515059462196) (lf 12617973920) (lf 12617973920)) (node (lf 1013431976714764496) (lf 124809469280294) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326231) (lf 91270471270436) (lf 3326231) (lf 3326231)))) (node (node (node (lf 303109) (lf 3440987) (lf 118759872987196) (lf 303109)) (node (lf 7046832169) (lf 1135033558861054054) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 1135033558256894006) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958059) (lf 7969876222341210996748) (lf 1958059) (lf 1958059))) (node (node (lf 13758505101) (lf 117656804573189) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 1135019264605519900) (lf 31339638464533) (lf 31339638464533)) (node (lf 12470404365078690807826) (lf 9150548944137946316878) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389566565) (lf 7674566191972782178324) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 918833288956182580) (lf 1253401) (lf 1253401)) (node (lf 94905178115550791936065562) (lf 8412553062806469427246) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885015) (lf 1022405085738827788) (lf 16711885015) (lf 16711885015)) (node (lf 139104664395965) (lf 6936723453919357091866) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966841487) (lf 1116994971095728186) (lf 14966841487) (lf 14966841487)) (node (lf 125907840344261) (lf 9298086853637220974644) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 15235219512) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3227943) (lf 1044926379994775590) (lf 3227943) (lf 3227943)))) (node (node (node (lf 335879) (lf 3359079) (lf 14899724350) (lf 335879)) (node (lf 12550791339) (lf 963865983540641820) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300559) (lf 8265069188806141919290) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449731119) (lf 82472901722126) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 112159246352412) (lf 2214731791) (lf 2214731791)) (node (lf 101716973625493) (lf 1144031961552699420) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443482309) (lf 9298276019115222040654) (lf 16443482309) (lf 16443482309)) (node (lf 8121147479) (lf 990896381558767636) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 1135006070465789957) (lf 12416393365) (lf 12416393365)) (node (lf 12685107381) (lf 8265105211006091182126) (lf 12685107381) (lf 12685107381)) (node (lf 12765696388194831515674) (lf 1022401787740766228) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195139) (lf 122060555894810) (lf 3195139) (lf 3195139))) (node (node (lf 1319057) (lf 1035941170838618117) (lf 1319057) (lf 1319057)) (node (lf 7896134315035445444742) (lf 9371954894725486215220) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288167) (lf 15235334214) (lf 135805324288167) (lf 135805324288167)) (node (lf 3473719) (lf 118758396592166) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3391859) (lf 15571058792) (lf 1384581)) (node (lf 34637770711055) (lf 1035926877187244060) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781650092566125297806) (lf 1144016568389943354) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1900752) (lf 936826793187737614) (lf 1900752) (lf 1900752))) (node (node (lf 1204243) (lf 139646903238684) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 1117019159478976540) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419007622332438) (lf 9298194958719975735382) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66528306077785) (lf 990879889018322966) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 102264984453258) (lf 123154362794038) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 9298194936729743179822) (lf 17114325179) (lf 17114325179)) (node (lf 1843297) (lf 138003474497562) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 103364830920736) (lf 3211535) (lf 3211535))) (node (node (lf 10773348921001831055364) (lf 1135024762902249558) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512069) (lf 1116994970222805046) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 990869992742436876) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 13288128560) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 14765457464) (lf 1138823)) (node (lf 1035920284480454790) (lf 1035953267547095140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197963) (lf 125351037190198) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 7231862344203410636812) (lf 893003) (lf 893003))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 3691405331) (lf 1026922976333217820) (lf 3691405331) (lf 3691405331)) (node (lf 14027432137) (lf 9150548943038434689100) (lf 14027432137) (lf 14027432137)) (node (lf 2023603) (lf 14899331086) (lf 2023603) (lf 2023603))) (node (node (lf 10182836931263069331460) (lf 1116988374160179246) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136901614280857) (lf 95663551856686) (lf 136901614280857) (lf 136901614280857)) (node (lf 9076798002144061472918) (lf 9371981940512506298464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 999917874599100438) (lf 1040507) (lf 1040507))) (node (node (lf 12819112079) (lf 963872583899070522) (lf 12819112079) (lf 12819112079)) (node (lf 5570650179) (lf 9371783757939645825076) (lf 5570650179) (lf 5570650179)) (node (lf 1013430876934635680) (lf 124807186710576) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3277083) (lf 1044925280483147812) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1351813) (lf 3318163) (lf 14899707964) (lf 1351813)) (node (lf 15637749927) (lf 1135043453861691397) (lf 15637749927) (lf 15637749927)) (node (lf 936861435992506508) (lf 1144052852273938486) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2056363) (lf 114358605185036) (lf 2056363) (lf 2056363))) (node (node (lf 9961448974183116652550) (lf 139647037456389) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93091568025198314593337380) (lf 1008919572671741980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134467) (lf 1026933971449757774) (lf 14430134467) (lf 14430134467)) (node (lf 16712114405) (lf 990882087907393556) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972893719) (lf 927840488345157684) (lf 5972893719) (lf 5972893719)) (node (lf 105015911276699) (lf 9371783754641110941742) (lf 105015911276699) (lf 105015911276699)) (node (lf 136903762043081) (lf 16845471756) (lf 136903762043081) (lf 136903762043081)) (node (lf 1139548161054572732) (lf 120956614213658) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 999903581619568782) (lf 1135009369739460666) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1630279) (lf 9298122882434240004148) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 138003474776124) (lf 134705812644005) (lf 134705812644005)) (node (lf 3440943) (lf 101166210285606) (lf 3440943) (lf 3440943)))) (node (node (node (lf 598021) (lf 3539303) (lf 108864805060676) (lf 598021)) (node (lf 12684976293) (lf 1035923578652311580) (lf 12684976293) (lf 12684976293)) (node (lf 131406606508239) (lf 9371873833230728282170) (lf 131406606508239) (lf 131406606508239)) (node (lf 1958063) (lf 84671925010446) (lf 1958063) (lf 1958063))) (node (node (lf 3288473613) (lf 6040027143) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759972) (lf 136347495645212) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098999269854691524) (lf 1026938369496268886) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8523800631) (lf 999913476418306068) (lf 8523800631) (lf 8523800631))) (node (node (lf 14564139161) (lf 1144013269854748679) (lf 14564139161) (lf 14564139161)) (node (lf 16980091067) (lf 1008901980485795886) (lf 16980091067) (lf 16980091067)) (node (lf 139103322218701) (lf 1022420479438716948) (lf 139103322218701) (lf 139103322218701)) (node (lf 3514795) (lf 91270202834976) (lf 3514795) (lf 3514795))) (node (node (lf 15100813457) (lf 1135020364721520718) (lf 15100813457) (lf 15100813457)) (node (lf 8486466157489704943750) (lf 9298194940028278063156) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266394310) (lf 1044959922616074328) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227961) (lf 120958627545136) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1646737) (lf 3539315) (lf 1646737) (lf 1646737)) (node (lf 105015105872015) (lf 102258474139676) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412365) (lf 9298167921729048674362) (lf 53331750412365) (lf 53331750412365)) (node (lf 958515) (lf 9529851918) (lf 958515) (lf 958515))) (node (node (lf 5570224147) (lf 95666571755566) (lf 5570224147) (lf 5570224147)) (node (lf 93696104730988573316399126) (lf 1144050653250650140) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653084887) (lf 1026943867054456922) (lf 135804653084887) (lf 135804653084887)) (node (lf 13872496543863466033208) (lf 6936723451720333836310) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 15944730714125) (lf 126452897726518) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 193520556703776) (lf 1022420480244023328) (lf 193520556703776) (lf 193520556703776)) (node (lf 3326223) (lf 999906880153747488) (lf 3326223) (lf 3326223))) (node (node (lf 15369281699) (lf 126450683035653) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 1035940071326974006) (lf 14027399365) (lf 14027399365)) (node (lf 136904835916005) (lf 5903624713299868942348) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227973) (lf 14899970096) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 990895284463042616) (lf 155655)) (node (lf 1368103) (lf 138547391594586) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 1117005965339246646) (lf 15638143177) (lf 15638143177)) (node (lf 136904835915945) (lf 81373255860236) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260750) (lf 123151745204252) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396576851988690042896) (lf 9298194943326812946490) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 811059) (lf 103363622961166) (lf 811059) (lf 811059))) (node (node (lf 14161191059) (lf 963865986829303854) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 7600869301964008489006) (lf 66524279136281) (lf 66524279136281)) (node (lf 122609976631495) (lf 1135032458745249882) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238745) (lf 101165136543766) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537319477261) (lf 138547391594550) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819308705) (lf 1008905279020384308) (lf 12819308705) (lf 12819308705)) (node (lf 123710025179345) (lf 1022420480512458788) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293461) (lf 108862389141536) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3178841) (lf 107764756545596) (lf 1597579)) (node (lf 3288670247) (lf 1135032459349426276) (lf 3288670247) (lf 3288670247)) (node (lf 12249124497688531386380) (lf 1035951066443415606) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 7231952416195958210572) (lf 811083) (lf 811083))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 927853678659469340) (lf 12550824083) (lf 12550824083)) (node (lf 15101206673) (lf 9371954907919625748556) (lf 15101206673) (lf 15101206673)) (node (lf 1859763) (lf 5903651739295679725588) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 1144009971924451374) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638710399027) (lf 1135002771930923054) (lf 34638710399027) (lf 34638710399027)) (node (lf 66526963769417) (lf 9371981942711529554020) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056379) (lf 6936696432321592819738) (lf 2056379) (lf 2056379))) (node (node (lf 14966546583) (lf 1026922978548154426) (lf 14966546583) (lf 14966546583)) (node (lf 8338874188302428700867) (lf 9150503893848021368884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 811056) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 103365099356196) (lf 3178785) (lf 3178785)))) (node (node (node (lf 319495) (lf 3514795) (lf 990906279982137406) (lf 319495)) (node (lf 1400875) (lf 1144052852743716988) (lf 1400875) (lf 1400875)) (node (lf 44535523106831) (lf 8412634134196832010298) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501005) (lf 14899314700) (lf 8389501005) (lf 8389501005))) (node (node (lf 13892722831) (lf 98959536390151) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740197) (lf 1144027563506122780) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832787605) (lf 9150593980134220103758) (lf 14832787605) (lf 14832787605)) (node (lf 16980549813) (lf 990893083023835156) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972959257) (lf 1026919680013271092) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 7896134300734210031662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136904298930377) (lf 1022431474152505358) (lf 136904298930377) (lf 136904298930377)) (node (lf 1720444884832075838) (lf 7674692296060883664922) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 53328528777233) (lf 1117004865827602437) (lf 53328528777233) (lf 53328528777233)) (node (lf 98531217785703672605851654) (lf 1116991671688183860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1099004218327990436) (lf 138003474792510) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260721) (lf 7305766428382346068006) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1106053) (lf 3359083) (lf 14765572166) (lf 1106053)) (node (lf 11409850508) (lf 837768490630152220) (lf 11409850508) (lf 11409850508)) (node (lf 122609439694991) (lf 9150548933142830039098) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718383) (lf 87970459942926) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 125353386082332) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930803) (lf 1117015860944044060) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106587159) (lf 8412724221582542372950) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712130791) (lf 14899380244) (lf 16712130791) (lf 16712130791))) (node (node (lf 50031738724379) (lf 112155286749189) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576148527) (lf 8412724199592309817390) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101321423) (lf 1022420479572934678) (lf 15101321423) (lf 15101321423)) (node (lf 3260681) (lf 7969822190140798730272) (lf 3260681) (lf 3260681))) (node (node (lf 12013838499) (lf 1026938371845161046) (lf 12013838499) (lf 12013838499)) (node (lf 7047028807) (lf 918836583665713206) (lf 7047028807) (lf 7047028807)) (node (lf 1908841) (lf 2056412) (lf 1908841) (lf 1908841)) (node (lf 3440955) (lf 122058407641136) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3457357) (lf 999903583229427768) (lf 548875)) (node (lf 88858040197222780681601030) (lf 1035951068658057312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 1008923970718318646) (lf 6107553867) (lf 6107553867)) (node (lf 136904835899593) (lf 990876589812301836) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2885804043) (lf 3219847) (lf 2885804043) (lf 2885804043)) (node (lf 1369121227842846736) (lf 138546787041308) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 114912858316945) (lf 9372080998813587701818) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056437) (lf 107761669537806) (lf 2056437) (lf 2056437))) (node (node (lf 12013756563) (lf 1026916379263352837) (lf 12013756563) (lf 12013756563)) (node (lf 94300641405253634983526424) (lf 9150395804158429397038) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122609976533143) (lf 1135043453861691482) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933528) (lf 103364159832086) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805797015) (lf 139646432886791) (lf 10805797015) (lf 10805797015)) (node (lf 104466222612640) (lf 7527109350565335220276) (lf 104466222612640) (lf 104466222612640)) (node (lf 123709890961569) (lf 1022421580158320678) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227927) (lf 122060555943968) (lf 3227927) (lf 3227927)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 114361826410556) (lf 7158066364012550996100)) (node (lf 3825541157) (lf 1117019159478976517) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 1117018059967332406) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958115) (lf 103363488743436) (lf 1958115) (lf 1958115))) (node (node (lf 9887797112474236461060) (lf 95666571689989) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 33538661834773) (lf 1026932871938015260) (lf 33538661834773) (lf 33538661834773)) (node (lf 5839151171) (lf 8265105228598277226574) (lf 5839151171) (lf 5839151171)) (node (lf 8389599349) (lf 84672327663636) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 837768495663366196) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665770) (lf 7896044228741662457902) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987383320) (lf 9372081032898448162936) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1711436586065756220) (lf 87971265249306) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12819030159) (lf 1035930175722176519) (lf 12819030159) (lf 12819030159)) (node (lf 11953940559313576148996) (lf 8412643138097551884340) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 64328477483077) (lf 1022420481854636088) (lf 64328477483077) (lf 64328477483077)) (node (lf 3195173) (lf 828753594659766310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3457381) (lf 122060556189758) (lf 1368199)) (node (lf 1532075) (lf 837765192095219740) (lf 1532075) (lf 1532075)) (node (lf 12322920480632667160590) (lf 9371864826031473524794) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7449927727) (lf 5903633721598635327502) (lf 7449927727) (lf 7449927727))) (node (node (lf 7600842263877932630150) (lf 102258473926661) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 99517816152213) (lf 1035945568885194780) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443449541) (lf 9371972923417646891086) (lf 16443449541) (lf 16443449541)) (node (lf 2023543) (lf 990895282047123476) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 1116991671687872517) (lf 12416393367) (lf 12416393367)) (node (lf 68723570860061) (lf 9298086850338686091310) (lf 68723570860061) (lf 68723570860061)) (node (lf 1558312547387064394) (lf 15234875406) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 1148555360443547838) (lf 990896381961420826) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10625756950164750401552) (lf 963883579015348302) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 118211393151171) (lf 8486511179185817124916) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798886) (lf 15235317828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 7969930279830390702118) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646727) (lf 3285391) (lf 14765719640) (lf 1646727)) (node (lf 34637904994343) (lf 98962086723612) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1035930175722438714) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1949928) (lf 990883187016384526) (lf 1949928) (lf 1949928))) (node (node (lf 14026940557) (lf 136348502523932) (lf 14026940557) (lf 14026940557)) (node (lf 31339772698647) (lf 1117018059967332380) (lf 31339772698647) (lf 31339772698647)) (node (lf 12618104419557713788998) (lf 9371954913417183887446) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577781975) (lf 84672461881366) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404368996933625331722) (lf 117656670355510) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1432179320012849198) (lf 9371954891426951331886) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 17114587351) (lf 16845553686) (lf 17114587351) (lf 17114587351)) (node (lf 3244301) (lf 7969840204539308245024) (lf 3244301) (lf 3244301))) (node (node (lf 1351717) (lf 1117010364392734806) (lf 1351717) (lf 1351717)) (node (lf 5973352521) (lf 1008908577555300406) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738633) (lf 15571116136) (lf 66527500738633) (lf 66527500738633)) (node (lf 3244349) (lf 12751192112) (lf 3244349) (lf 3244349))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 999917876880801848) (lf 1138821)) (node (lf 127005338427555) (lf 1135030260460388448) (lf 127005338427555) (lf 127005338427555)) (node (lf 13758980291) (lf 1135024762163740726) (lf 13758980291) (lf 13758980291)) (node (lf 9150634525732254580904) (lf 990879888347234316) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 963872580610506780) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573265) (lf 9298086866831360507980) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056439) (lf 118756785979406) (lf 2056439) (lf 2056439))) (node (node (lf 83417800140907063963435012) (lf 1035923580867362862) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622745) (lf 918829986595913774) (lf 12416622745) (lf 12416622745)) (node (lf 8191327264458147414166) (lf 9371972933313251541088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1121531562716496056) (lf 7305793441184017317910) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 10805764239) (lf 918836587625283642) (lf 10805764239) (lf 10805764239)) (node (lf 1597507) (lf 8486340042399976734772) (lf 1597507) (lf 1597507)) (node (lf 8302034753247350751392) (lf 15235072038) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162395) (lf 828752495148138532) (lf 3162395) (lf 3162395)))) (node (node (node (lf 565253) (lf 3473755) (lf 122060556173372) (lf 565253)) (node (lf 7046897705) (lf 1135033558995271782) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301325) (lf 1144040757645852726) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859787) (lf 990899679556829196) (lf 1859787) (lf 1859787))) (node (node (lf 918813498284261508) (lf 126452897726469) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325255864341) (lf 1144026463994478620) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761491) (lf 9298122896727891165262) (lf 1761491) (lf 1761491)) (node (lf 8389566517) (lf 999887088138846228) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 927840484519739397) (lf 1677910037) (lf 1677910037)) (node (lf 94905178124557991190806554) (lf 8486340039101441851438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384921) (lf 1022420478901846028) (lf 14564384921) (lf 14564384921)) (node (lf 139105000128732) (lf 7305658335394219212826) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 855771900466610318) (lf 1116994971229945914) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 15369576645) (lf 9371873829932193398836) (lf 15369576645) (lf 15369576645)) (node (lf 107598382910851810972958756) (lf 16845832248) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260711) (lf 11140464678) (lf 3260711) (lf 3260711)))) (node (node (node (lf 598023) (lf 3408231) (lf 7674737355146901635140) (lf 598023)) (node (lf 11745452171) (lf 95663551791132) (lf 11745452171) (lf 11745452171)) (node (lf 122609573945543) (lf 8486430117691059191866) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958119) (lf 6125012664882062114830) (lf 1958119) (lf 1958119))) (node (node (lf 3288473615) (lf 113258757996572) (lf 3288473615) (lf 3288473615)) (node (lf 134702591025317) (lf 123151745499164) (lf 134702591025317) (lf 134702591025317)) (node (lf 14832672917) (lf 9372062995410194464846) (lf 14832672917) (lf 14832672917)) (node (lf 8121147447) (lf 104463537258516) (lf 8121147447) (lf 8121147447))) (node (node (lf 14563877013) (lf 1135006071070359604) (lf 14563877013) (lf 14563877013)) (node (lf 1548475) (lf 9150548926545760272430) (lf 1548475) (lf 1548475)) (node (lf 12765696388194831515674) (lf 1022405086275698708) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260675) (lf 14765211674) (lf 3260675) (lf 3260675))) (node (node (lf 15100813457) (lf 1117005965339246597) (lf 15100813457) (lf 15100813457)) (node (lf 8486430125394151096454) (lf 8486529193584326639668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 16845946950) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 122060555993126) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646725) (lf 3424627) (lf 1646725) (lf 1646725)) (node (lf 91277957943850287122169894) (lf 1116991671687872540) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125265038) (lf 8412724206189379584058) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974965) (lf 972855590743572494) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 139647037456412) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 1135033558256893980) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 122610110882003) (lf 9298276023513268551766) (lf 122610110882003) (lf 122610110882003)) (node (lf 66527500640313) (lf 999887088273063958) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 18143888236565) (lf 125351036895237) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564847) (lf 9371981913024715604014) (lf 1564847) (lf 1564847)) (node (lf 53332287299617) (lf 15234973722) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244303) (lf 990896382364074016) (lf 3244303) (lf 3244303))) (node (node (lf 88255274414891845003001860) (lf 1144031962157006934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 1135009369000722486) (lf 14027399367) (lf 14027399367)) (node (lf 13282196222757367775272) (lf 999877191997177868) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3547567) (lf 13959299120) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3342675) (lf 1044957171689521208) (lf 1204359)) (node (lf 1035923583082487942) (lf 1117018059967332357) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1679437) (lf 136347495645238) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 990883186882166796) (lf 892971) (lf 892971))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 12550840499) (lf 1035930175722176540) (lf 12550840499) (lf 12550840499)) (node (lf 15101206733) (lf 9298122895628379537484) (lf 15101206733) (lf 15101206733)) (node (lf 2056419) (lf 127552879132686) (lf 2056419) (lf 2056419))) (node (node (lf 12147925139) (lf 1135002771930857477) (lf 12147925139) (lf 12147925139)) (node (lf 16711622825) (lf 1008901980485500974) (lf 16711622825) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 9298276029010826690656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 118757322850326) (lf 1007707) (lf 1007707))) (node (node (lf 14966595727) (lf 102263507599418) (lf 14966595727) (lf 14966595727)) (node (lf 13356277955) (lf 7600977391653600460852) (lf 13356277955) (lf 13356277955)) (node (lf 827491) (lf 124807857881136) (lf 827491) (lf 827491)) (node (lf 3375389) (lf 11006246948) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1613957) (lf 3375457) (lf 127555966140476) (lf 1613957)) (node (lf 12416524453) (lf 1135043454465704056) (lf 12416524453) (lf 12416524453)) (node (lf 990906280989769868) (lf 7600977394952135344186) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1663147) (lf 118756651761676) (lf 1663147) (lf 1663147))) (node (node (lf 9961593089371192508422) (lf 95666437472284) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 93091568025198314593337364) (lf 1026933971449659420) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430134419) (lf 1035941170838716494) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 91269397528596) (lf 2040053) (lf 2040053))) (node (node (lf 2214797333) (lf 963869285364187188) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 7600977388355065577518) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043033) (lf 124804099604494) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089087) (lf 122056125841434) (lf 2089087) (lf 2089087))) (node (node (lf 999903581619536014) (lf 1144016568860000314) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 47834058006599) (lf 9371909858729212428340) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 1044959920737026108) (lf 128108474179749) (lf 128108474179749)) (node (lf 3457327) (lf 7010609516003201613862) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204817) (lf 3228009) (lf 118760409858116) (lf 204817)) (node (lf 11476967565) (lf 1116988373152940060) (lf 11476967565) (lf 11476967565)) (node (lf 122609573945487) (lf 963872580879171642) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 720654008926339086) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 9060433948) (lf 5435957261) (lf 5435957261)) (node (lf 9002857885867424759956) (lf 138546787336220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269854691476) (lf 1035945568885227606) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 7986798679) (lf 114359142055956) (lf 7986798679) (lf 7986798679))) (node (node (lf 7969822190145161576596) (lf 1144013270459334708) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548469) (lf 1026916379263713326) (lf 1548469) (lf 1548469)) (node (lf 16980353229) (lf 124809469132820) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 936836688792387616) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1135020364117164039) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 9371981916323250487348) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266394278) (lf 15235481688) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 122058139172912) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384601) (lf 3252619) (lf 1384601) (lf 1384601)) (node (lf 131404458745999) (lf 112155286749212) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 9371954898024021098554) (lf 53331750412361) (lf 53331750412361)) (node (lf 974947) (lf 999900281875922958) (lf 974947) (lf 974947))) (node (node (lf 5570256915) (lf 837765197128482862) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 1144052852273938460) (lf 1515577) (lf 1515577)) (node (lf 122610110881943) (lf 1035951066443415642) (lf 122610110881943) (lf 122610110881943)) (node (lf 13872496543862660726840) (lf 91269531746326) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537051025429) (lf 136347495350277) (lf 33537051025429) (lf 33537051025429)) (node (lf 140200551866543) (lf 837768490630168628) (lf 140200551866543) (lf 140200551866543)) (node (lf 1585320401054597152) (lf 138003474546720) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178773) (lf 107762877497376) (lf 3178773) (lf 3178773))) (node (node (lf 12148088997) (lf 126452897726554) (lf 12148088997) (lf 12148088997)) (node (lf 14564270277) (lf 1144026463994478646) (lf 14564270277) (lf 14564270277)) (node (lf 16712016103) (lf 6051198665889813790732) (lf 16712016103) (lf 16712016103)) (node (lf 3260741) (lf 1802288) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548871) (lf 3342663) (lf 999902483717783608) (lf 548871)) (node (lf 30239724216359) (lf 138547525812314) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 1135020364117164086) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 990874390789013516) (lf 16712016101) (lf 16712016101))) (node (node (lf 1006739467) (lf 3473785) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664227982) (lf 125351036895260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396644407632502259728) (lf 9371981919621785370682) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 679987) (lf 990896381156114446) (lf 679987) (lf 679987))) (node (node (lf 10403111059) (lf 95666437832750) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 7896017207143898185774) (lf 66524279119913) (lf 66524279119913)) (node (lf 122609976631447) (lf 1117019159478976602) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641238713) (lf 7010609507207108591638) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 138547525812278) (lf 33537050976269) (lf 33537050976269)) (node (lf 12685090977) (lf 1116991671687888948) (lf 12685090977) (lf 12685090977)) (node (lf 123710025179297) (lf 15235055652) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326229) (lf 7969930276531855818784) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3211609) (lf 999907981544439868) (lf 1335443)) (node (lf 3825541159) (lf 1144039658134208517) (lf 3825541159) (lf 3825541159)) (node (lf 12249124496039062568972) (lf 1117015860944044086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 990893082486964236) (lf 811051) (lf 811051))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 837768498751226002) (lf 963882476215304220) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8265082710607389065360) (lf 9372062994310682837068) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1728691) (lf 6936669407425293664276) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 98959670804485) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 34638710399019) (lf 1144009971319881774) (lf 34638710399019) (lf 34638710399019)) (node (lf 66526963769369) (lf 9372081021903331885156) (lf 66526963769369) (lf 66526963769369)) (node (lf 2072701) (lf 7674566195271317061658) (lf 2072701) (lf 2072701))) (node (node (lf 12819062927) (lf 1026922978682372154) (lf 12819062927) (lf 12819062927)) (node (lf 1613893) (lf 9371864822732938641460) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 1859632) (lf 1859779) (lf 1859779)) (node (lf 3211553) (lf 990899681167441956) (lf 3211553) (lf 3211553)))) (node (node (node (lf 581639) (lf 3539297) (lf 999913479236878398) (lf 581639)) (node (lf 3959808043) (lf 1144052852877934716) (lf 3959808043) (lf 3959808043)) (node (lf 43435743043599) (lf 8486421110491804434490) (lf 43435743043599) (lf 43435743043599)) (node (lf 1957999) (lf 990873291411587086) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 98965106622492) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 117653784674332) (lf 101716973740181) (lf 101716973740181)) (node (lf 14832836805) (lf 9298167932724164952142) (lf 14832836805) (lf 14832836805)) (node (lf 2007269) (lf 101165002326036) (lf 2007269) (lf 2007269))) (node (node (lf 5973155865) (lf 1026919677798285319) (lf 5973155865) (lf 5973155865)) (node (lf 1548349) (lf 927837186790375470) (lf 1548349) (lf 1548349)) (node (lf 136904298930329) (lf 124809334865934) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 7969840201240773361690) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1297054836503805968) (lf 1117004866700378188) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 98531217821732469624815622) (lf 1135006070466101300) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 1044959920871243838) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 990896382766727206) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1187975) (lf 3391851) (lf 14899789894) (lf 1187975)) (node (lf 12617859212) (lf 918833285130780700) (lf 12617859212) (lf 12617859212)) (node (lf 131406606491847) (lf 9298122885732774887482) (lf 131406606491847) (lf 131406606491847)) (node (lf 16040714415) (lf 999889286759481358) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805715087) (lf 126450682527749) (lf 10805715087) (lf 10805715087)) (node (lf 31339772796951) (lf 1135030259721961500) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106488855) (lf 8486511197877514797142) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130775) (lf 6125012669280108625942) (lf 16712130775) (lf 16712130775))) (node (node (lf 50031738707987) (lf 112159246352438) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823216705591) (lf 8486511175887282241582) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114603743) (lf 124809469149206) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 999900283083882528) (lf 3293449) (lf 3293449))) (node (node (lf 11476983971) (lf 1035945568885194757) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 927843783054671926) (lf 5436416069) (lf 5436416069)) (node (lf 66527500755045) (lf 127558584352872) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 12616958000) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 286739) (lf 3490125) (lf 104465953177656) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1117015861816655968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107521091) (lf 1026938369496236086) (lf 6107521091) (lf 6107521091)) (node (lf 136904835899561) (lf 84671790792716) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5033385995) (lf 3375485) (lf 5033385995) (lf 5033385995)) (node (lf 167129056083984) (lf 139646432886812) (lf 167129056083984) (lf 167129056083984)) (node (lf 123709085573321) (lf 7896134317226884448332) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007267) (lf 108861181181966) (lf 2007267) (lf 2007267))) (node (node (lf 14161240211) (lf 1026916381478387758) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 9297969756748374245422) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 135804653068439) (lf 1144050653250650202) (lf 135804653068439) (lf 135804653068439)) (node (lf 1121531563521933496) (lf 990896381692985366) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805797007) (lf 139647037456438) (lf 10805797007) (lf 10805797007)) (node (lf 12752224416) (lf 7600896326860307644468) (lf 12752224416) (lf 12752224416)) (node (lf 123709890896033) (lf 1022425978204897318) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277079) (lf 14765260832) (lf 3277079) (lf 3277079)))) (node (node (node (lf 106501) (lf 3359067) (lf 990910677894496316) (lf 106501)) (node (lf 7046766629) (lf 1117019160351539302) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849485) (lf 1135032458745249846) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056431) (lf 990896381021896716) (lf 2056431) (lf 2056431))) (node (node (lf 9731940491) (lf 9060139013) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286629) (lf 1035940071326973980) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 8412679181188222074958) (lf 6107586627) (lf 6107586627)) (node (lf 8121131109) (lf 6789122476433113088020) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 837768495797583924) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 837765194242801710) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 1022398488668962828) (lf 15101272279) (lf 15101272279)) (node (lf 1711436586065690684) (lf 747682203760377882) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14966513807) (lf 1035930177937129530) (lf 14966513807) (lf 14966513807)) (node (lf 13758931139) (lf 8486430114392524308532) (lf 13758931139) (lf 13758931139)) (node (lf 57731139018789) (lf 1022421581366280248) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 120957419520038) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1630343) (lf 3506533) (lf 1044956072580546622) (lf 1630343)) (node (lf 1400971) (lf 918829986595848220) (lf 1400971) (lf 1400971)) (node (lf 114912858300615) (lf 7896134307331279798330) (lf 114912858300615) (lf 114912858300615)) (node (lf 8523735119) (lf 6124994650483552600078) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 102263641554972) (lf 1187857) (lf 1187857)) (node (lf 103916265447589) (lf 1117010363385823260) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564237461) (lf 9298194954321929224270) (lf 14564237461) (lf 14564237461)) (node (lf 8523817079) (lf 999902481301864468) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 1116991672560844852) (lf 14563877015) (lf 14563877015)) (node (lf 68723570810909) (lf 9371873826633658515502) (lf 68723570810909) (lf 68723570810909)) (node (lf 1558312547387064346) (lf 9530466318) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1148555359906676926) (lf 114359544709146) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1319065) (lf 1008919575289135182) (lf 1319065) (lf 1319065)) (node (lf 127008023044291) (lf 9150593965840568942644) (lf 127008023044291) (lf 127008023044291)) (node (lf 108203214782563297027211302) (lf 124809469542470) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 114360350015526) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3482023) (lf 14899937368) (lf 1187973)) (node (lf 26941189316623) (lf 1008905279020367900) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1116994970223067194) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15973810384) (lf 999890386271125518) (lf 15973810384) (lf 15973810384))) (node (node (lf 14027071633) (lf 138546786828293) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680295) (lf 1135032458745249820) (lf 34638307680295) (lf 34638307680295)) (node (lf 12618104419557713788950) (lf 9150611998930776129622) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1144050661371723990) (lf 6789122477532624715798) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 12550627475) (lf 117656804573238) (lf 12550627475) (lf 12550627475)) (node (lf 12819325103) (lf 9150611976940543574062) (lf 12819325103) (lf 12819325103)) (node (lf 17114587343) (lf 1022405086678351898) (lf 17114587343) (lf 17114587343)) (node (lf 3260685) (lf 990895282852429856) (lf 3260685) (lf 3260685))) (node (node (lf 55528894275619) (lf 1135024762163740677) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047094345) (lf 1026922976333217846) (lf 7047094345) (lf 7047094345)) (node (lf 66527500738601) (lf 5903597691702104670220) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244351) (lf 972885277557686320) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 118759604551736) (lf 1204357)) (node (lf 783718705347707014) (lf 1144037459715145824) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13758980235) (lf 1144031961552699446) (lf 13758980235) (lf 13758980235)) (node (lf 909421) (lf 999887087601975308) (lf 909421) (lf 909421))) (node (node (lf 13624254603) (lf 3473789) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 102260621656092) (lf 3959873587) (lf 3959873587)) (node (lf 14027448465) (lf 9371873843126332932172) (lf 14027448465) (lf 14027448465)) (node (lf 2023651) (lf 122060555796494) (lf 2023651) (lf 2023651))) (node (node (lf 10182728842672787832836) (lf 1116988373152940037) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622837) (lf 927837185984872494) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061571222) (lf 9150621011627589025888) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121530463204868280) (lf 7969930271034297679894) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 12819112087) (lf 927843786745823290) (lf 12819112087) (lf 12819112087)) (node (lf 4765294659) (lf 9150422829054728552500) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976714764448) (lf 16845684774) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195163) (lf 120957285302308) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1155205) (lf 3490139) (lf 14765490236) (lf 1155205)) (node (lf 11342766245) (lf 1144040757645852677) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 1135043453861691446) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 8560172032700990390284) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 136348368306183) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 963883575726948380) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 9371909873022863589454) (lf 1728707) (lf 1728707)) (node (lf 7852564533) (lf 87970862596116) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797335) (lf 927840488210939956) (lf 2214797335) (lf 2214797335)) (node (lf 105016045559963) (lf 9150422825756193669166) (lf 105016045559963) (lf 105016045559963)) (node (lf 136904298930391) (lf 124809469067276) (lf 136904298930391) (lf 136904298930391)) (node (lf 139105000128700) (lf 990883187821690906) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 999887088542466190) (lf 1135009369000722437) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 15369609413) (lf 963869282344288308) (lf 15369609413) (lf 15369609413)) (node (lf 107598678058756990325784612) (lf 1022421581634715708) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3309863) (lf 6936804525309719674918) (lf 3309863) (lf 3309863)))) (node (node (node (lf 139269) (lf 3424615) (lf 7969885260326791331908) (lf 139269)) (node (lf 12550758563) (lf 1008901980485435420) (lf 12550758563) (lf 12550758563)) (node (lf 131405666967751) (lf 9150512904345811009594) (lf 131405666967751) (lf 131405666967751)) (node (lf 2089199) (lf 990876589946519566) (lf 2089199) (lf 2089199))) (node (node (lf 5435957263) (lf 117656804573212) (lf 5435957263) (lf 5435957263)) (node (lf 103915996881045) (lf 125351037190172) (lf 103915996881045) (lf 103915996881045)) (node (lf 16443482261) (lf 9372081009808703979598) (lf 16443482261) (lf 16443482261)) (node (lf 8523800679) (lf 7305793440084505690132) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416458905) (lf 1144013269854748677) (lf 12416458905) (lf 12416458905)) (node (lf 16980091067) (lf 9298122879135705120814) (lf 16980091067) (lf 16980091067)) (node (lf 15101305037) (lf 1022407285298987028) (lf 15101305037) (lf 15101305037)) (node (lf 3416479) (lf 14899429402) (lf 3416479) (lf 3416479))) (node (node (lf 1843361) (lf 1117005966212005966) (lf 1843361) (lf 1843361)) (node (lf 8486466154191170060422) (lf 9371972909123995729972) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 15235416144) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 14765309990) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3473779) (lf 1253521) (lf 1253521)) (node (lf 91277957943850287122169870) (lf 1135006070465789980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 8486511182484352008250) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 958563) (lf 120955808907278) (lf 958563) (lf 958563))) (node (node (lf 1812111379) (lf 810743599364210734) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 1144040757645852700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 9372062999808240975958) (lf 119311441748119) (lf 119311441748119)) (node (lf 13872496543863466164312) (lf 87970996813846) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888236557) (lf 125353251864630) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114325167) (lf 9298276001523035996206) (lf 17114325167) (lf 17114325167)) (node (lf 193520556769360) (lf 16845586458) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260687) (lf 104464342564896) (lf 3260687) (lf 3260687))) (node (node (lf 11342749859) (lf 123154362794074) (lf 11342749859) (lf 11342749859)) (node (lf 14564270279) (lf 1144016568389681206) (lf 14564270279) (lf 14564270279)) (node (lf 13282196222757233557544) (lf 78074720927756) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3178821) (lf 122060286918704) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3424599) (lf 14899675192) (lf 1335431)) (node (lf 1035923583015338118) (lf 1117018060839911524) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 138546787336246) (lf 44535388872717) (lf 44535388872717)) (node (lf 909411) (lf 120955674689548) (lf 909411) (lf 909411))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 12148170915) (lf 1116994970222805020) (lf 12148170915) (lf 12148170915)) (node (lf 123709085556881) (lf 9371909871923351961676) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 5903633724897170210836) (lf 2056403) (lf 2056403))) (node (node (lf 12147957909) (lf 1135002772535476270) (lf 12147957909) (lf 12147957909)) (node (lf 16711622809) (lf 1026916379263418414) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 9372063005305799114848) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 122060555862038) (lf 1007675) (lf 1007675))) (node (node (lf 14966841505) (lf 102263641817146) (lf 14966841505) (lf 14966841505)) (node (lf 13624713411) (lf 918833286070501428) (lf 13624713411) (lf 13624713411)) (node (lf 843875) (lf 124808529051696) (lf 843875) (lf 843875)) (node (lf 3440925) (lf 990893084097576996) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1105927) (lf 3408225) (lf 990899682912272446) (lf 1105927)) (node (lf 15637749925) (lf 1135043454599921784) (lf 15637749925) (lf 15637749925)) (node (lf 990904631520952460) (lf 7896125300132025040954) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1126030763894587562) (lf 122060555780108) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 9961593105863934074886) (lf 95666571690012) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 93091568007182266614972436) (lf 1035941170838618140) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832836819) (lf 1117005965339344974) (lf 14832836819) (lf 14832836819)) (node (lf 16712114357) (lf 120956211560468) (lf 16712114357) (lf 16712114357))) (node (node (lf 3825410069) (lf 98962086723589) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 7896125293534955274286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711950553) (lf 1022418280012775438) (lf 16711950553) (lf 16711950553)) (node (lf 1720444884832141422) (lf 10335158298) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 999903581216882830) (lf 1144016568994218042) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 56630687899719) (lf 1008905279020679220) (lf 56630687899719) (lf 56630687899719)) (node (lf 1099005867797004484) (lf 15235252284) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178801) (lf 990895283255083046) (lf 3178801) (lf 3178801)))) (node (node (node (lf 335889) (lf 3260777) (lf 14765555780) (lf 335889)) (node (lf 12684976269) (lf 1135002771930857500) (lf 12684976269) (lf 12684976269)) (node (lf 131405666967695) (lf 8265105217603160948794) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 7674566188674247294990) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 123154362794012) (lf 3288604689) (lf 3288604689)) (node (lf 9002839869819446395028) (lf 139646433181724) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070428668052) (lf 1117010363385856086) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986798647) (lf 999917874464882708) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 102258474139653) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 1116988373153300526) (lf 16980091061) (lf 16980091061)) (node (lf 138553499295948) (lf 15234924564) (lf 138553499295948) (lf 138553499295948)) (node (lf 3178761) (lf 972865486348222496) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 1135020364855738446) (lf 2617548835) (lf 2617548835)) (node (lf 4899528773) (lf 9298276004821570879540) (lf 4899528773) (lf 4899528773)) (node (lf 8781695141208057757862) (lf 16846094424) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309881) (lf 1044936275599491120) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646745) (lf 3375481) (lf 1646745) (lf 1646745)) (node (lf 855780147877691534) (lf 113254932594716) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53331750412305) (lf 8486529196882861523002) (lf 53331750412305) (lf 53331750412305)) (node (lf 974931) (lf 101164599672846) (lf 974931) (lf 974931))) (node (node (lf 10134659219) (lf 837765197262700590) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 810743594062610478) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 1117015860944044122) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 10066722838) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 33537051025421) (lf 136348368306230) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325179) (lf 918833285130797108) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212121) (lf 124809469231136) (lf 123710025212121) (lf 123710025212121)) (node (lf 3195157) (lf 7674737335355692335136) (lf 3195157) (lf 3195157))) (node (node (lf 15369314469) (lf 136347495645189) (lf 15369314469) (lf 15369314469)) (node (lf 15638012101) (lf 963883575726948406) (lf 15638012101) (lf 15638012101)) (node (lf 15638257865) (lf 6936642381429482881036) (lf 15638257865) (lf 15638257865)) (node (lf 3293509) (lf 1818672) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p31437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224c43986888d3f46748cd91990d2a1a346da87110d3e430a6b6c1c9120b46ac3c6469f9bbe36ac34f86950c7618bc0258049009a013c6b68d511b2e0a0c6ea851904de139c48251bb904e1dfe446877ea333129425091988f831f0414751998abe37920e6c7a9039936d66da84a5092e14cc39191988ef31f1c41d87789b6b1c2c3098543010618bc024863b009a0a0c0258db51b5635b46a88d9705da09bc47d51b981ea049a878c28d061e1f6c3e1476ba1e21daa8dbc547236b129404151b386d62ce28cfcbf5233e30ea3e8c8850fa146c635b8875910a21d434447c991261f22414c87d105146be3d2877191161dc28d6c829235721f43d451a98dae192428c83bb0e8e44842e551a7a3021f9a8d2c3651875208636e84ed1042172a8d1c88d0ed546861b3919f86d22c928cec62f0cd9466e34a862f0d1a184433584010e1946662b88deaa32f1eb43b047cda3021f328cac52d0ecb018c3b2882a90331d8c43e8818a32701241444a2b945228ac041519181d2020a41bc6d90956153c41b88450fd2229c19886230e8d463e32d82848aab0cc48c58554a31b0a941519124a2771c8c332913aa3171fac3fa8838a3131c8c374865d0e95461e38f83672291440e3909102903f221440f50c58e3e059486251858fea1faa8c1c7d3230321bc42c517f8ace41fa883c71f06ce441a8bec3d10bb51d0644e87e10e361d04340832ca2f742fc44750b98e4a42e28bcc893107d2046447889f1021442e2cf910aa2ef1b5c324873ea2eb0f042e5511f9086447a85cd0b9067945ce2458470a2e30ffc041516f895615323cac88b0f2945b63d5916b8eca018a3edc87d0fb545a6450873e8fbf20ec3ef44ef895613ba8b3c5d50c2945963ae873ea2c7057c85951618ab241c28afc65b0ce121a6434862aa2bb195c3a4515b8cb60a028acc6eb0e9144261e090668eaf1d5c448475d8e3a2274450875d0eae223c41891090c361cba889c71d0816191488951578e4a094c1b78340a2ab094c31f5153876e10e28a8c51f09b9453e44f882ea23f1c742a8854f0c42447a3a2c71b0e8945363278744a297195c3a751498db61d0a421c719113a22843ae8757111e20c48a4475b8eb6210a8a4c5510a9e186c33c8728a23712dc25c802c8a371c9488d45158a361a6428a51478ca21c6c36d836b0e81451632c863e8837106c20c802ca2871c6c394844722831c6c36b86490e81173e2cf85cea27f169432f83d10dda178a89ec41321c944ee1be874aa27308ec11b85c090cb1d74432862aa26f158c2cc51358e6244ce315888f113e2192898c75b106d44be322912d8e3644a4394912b911e1d74417889d213944a6206864f0e3619d433c873f21761532893c8931061449620b8415005942ee85d8830a2470934392837b0679448688888a2a23f19fc39f511d8b4e16a4016511b86e20d1288cc6d90e7d445e44b880d90de203288ac6c32149444e4508757106222743ae888f0e5219e42a64f778e361d0276ac88f0fc71d7444e873e8f733ddc76a81811c611d66065825306f60a12223d0ff113909e62cf87e30fce1d5c3ac87b910aa21a413c85cf088e18aa888c88510ad443e123827490cf219c315510d86c21cda885c3c10b9d208642c886f1041429e8538746a2131c742a686790e59441e14b832ca20b091c14b83348e7f1c6c39f51038ab21b0c39a5101905e43fe44f888e8f7b21bc3de50fd842e198410d50fb809a085c33090cea1f300dc0828120a1ef0c3c03187dd0ecb21b43b250f5873a0f52171c03b046e078410142d985b21a4c17150f38efe43c644687a6a1df03640e34105820a040c3544f87853a0cf27c0c4f509f61aa27bfcf7f1f020f847c34f7f87c60fb47bf50ed8072054c04150eb8baa0fe486a50e98b4a175c31f50e7809a09241258218a0ef08dc131446188c241dc1ec83d708aa0e7421c507787e60fd421c446188c241da872c725049a18fa871c15b080a4372870c65f21bf104c31f50d5809a435286ec04d0472020a86dc10102414366118830aa1af04040a98120a1ab086c01583d68a0b142c28286a8a1a7013c1fc8082a1a30e147f647ad911a1eb2867c237009a078410d48039116200a866c7230dc6431a865c75d111e1cc2864c7190fc21fa43ae875b111e20dc2a785510cf2186c39850c78cca0ddc3a550c586661a1c2a947378e421b0439b50c3863a0c7c04150c1a1821cc4447875d0fc221c419686270d11430630c861d0d120cb443a88850fc942fe44f87e0a17b1c6c14b86db066a423c3a050bb8eae2282212c47b0812109285cc6930e6d42de1e6802ca16b11ec2bd50b386e242c6392824d06aa0d02857c7210d861cda856c0cb050942ae38d87e30fd21d5c3ad88a1106e1cfc3108550a1530d8413350a7a11e0cc2852c72506ae1cda851c7210d860d8439b50a18b4616fa84fc78d10fa1dd284ec71b0c9e103439f867f0a99426e18b82dca1330ff43865097a0f620f284ac2012127168c1db85c4a1231c6c3a187450cea185c395508f9142423644987e2a1170a5419650898e421cda843c47b0aed1cee390873aa10b1c6c41788310eba1d5c44788a10e52185c39f50838bca1be2840c7210aba1ce2433c89310cd41fe39183790e9d41f614b8332a0f7227c44e50798eb6229a83bc3a107b541d620483c10891) (ReplayFast.packedGroup 6 0x43ea87ec04d21f944e62d19138a1eb013c87a47598cce1d62910c64f22313e1e3928f86a1af00e486b50eb847643aa86dc03921b5431e39190c6842f013410b4219809a086210dc04d0435087e026821e87af013c1eb43db809e0f6a1eac04f07a90f4e02783d287b3013c1ec474d8e461d323a5c7230e951d3e391874e8e931c8c3a447518e461d4210ec04d04390d163928344816b00dc05a41eb8b5207aa1d2c5a70749048601c8120819b012406645e38b4a178a098c04b026117062d185c08bc316942f045df8b4a177a2eec5a50bb9176e2d285da840700ec10143b9807a0ee219ec72506790cfe392833e86831c941a043438e4a0d0a2e1c5a30b8517162d185c48e731c8439c47358e421cd2907c719241d410e01d9042a43f19043599142890f038c243521d8d7a1c3a3b1c0630ec621f43e1828ea4370d741c9448787c2121a25ed0011ff21bd47f044bb897612f401652199ee640b42ba9032a0f311442c084a6902f19242e647478e36193c225874720f2205a90bc24901d203b414190cf04c9113e22783a107a94856024804d0505484e35d92118c0e1c32907c71d0e3634428bec6e70cb216942fe917ca41b013c28a520b8c9a1b5c3a352098b5218dc10182649a4716742cf8d22a40f1af42a18710a40b1b5c36c8cf2a4073f641378e9aa1333a2c1378fca8b7f1aec84c85bea4033cfc0bb8e22a3f71b9c35e85330e214756096853d23a947e62998514a3ab1b9c28a851707ea0e8c1ea51cd886e467625a84de8e2f1af48ce47158e2a1a2c38b454787ee0ff41d245458a8a151a8bcc17503023832865c659082611ca823cee1030238fa821c06b003e080a6face89208e11148214a299cb239240bd8df4941319642458670930b1af42a0870c92c319644acc4970ce1244e32c8611092219aa00cca33003123ce3f587f523991f8638c90ca8e631c644798731111e227c3f0833302ca282244ed07b1091006601c803b130a006242cc36906ca262a13cc59f0c9a1b7c90140198d3e22748fb803d237e47fc13c91ef003223dc4a2892d12b21904359824710b1006634f8279113a47fc00c485986d247ea00cd1ef23ee1c6401e91bf0032243c4d28a2923820da432891d90bca422c50d87e70b3e1b5c43788590b9a082c4bb40198d6a47bc8fb803700ca006401d80730c82258410b91e122f223f4491891304ca0d9c32482450e8145e68fb917906ca0dac4de517980ca01cc00c821723c247dc01b803b240125864b088f8912345e44484961a3de47dc8ea896106d2262a8eac6410d6a47bc8fb8037007647543288265048a1d048e9d1f712c1252e0eb839084f322748fb91ff0e3200f48df8065003201cc1b191f9042e47848e988f7128a24b44a5859d0c82091c14b832d04161b7c32687e704f221bc9028936a3a722748ff91d323f1481642c865923da17328e9c06500e6006410b91e106c647dc38c803d237e474c48789a51436422c2cf820b0dbe19343f391c110de179442c85cca3a70a4c35a836323ee1c6401b803b0c82481447e8265048a474a902c06500e6006410b91e106c647dc01b803b06f248068ea8265048a194432086b50e824802901c20b0b9948068a189aaa3ff00dc01d91fd868e09a28fdc6510e831c643a051f9a3ee47e227bc69109ee1c428fcc92906c61c6401e91bf0d6a25844bb88f92116190486551d5807a46fc8ea8a28a3ef00ec01b91f0a3eb1acc8f9c6410e571c6439551e18b4a47828f8c24d04c947be37191c2a3db179433651eb9f4a3b441599008a3d305ec6b751e7807200ec6ad8d85056636b28f2c6590cd9478e32c849308e91cb638c872ca117091c84551e18bfa1b944f851df9d6e38640bd8f2ca3bb19648edc4930ce147662fe91d78caa19b287fc4ab0a9d1d0639590ff0e813c964088448902b21bc40a4e139c16384c0bd8f249c1705d40c08e0aa3ab190435a8719137a248c123829523a70cb4865d0cb0fc1474615386a8a39f1c7c1238365065947364549140913b2274519c037007628961248264913b247c01c803b113a25544c2c31706ba0b6244ec89d0bfa28cc32685e5007a46fc512859d006e00ec1328269048a09341a389b90e3e0a544c286df04160d942e691a70659472e3198670913b227401d8d87113a00f48df8a251b9a16bc6f651c98cb2124c33551c38cae1d2a8e0c0370076284e336863304c922764c2889d0d16019400c8073238a247c10b89f114661b7c32689cb238229124f8c6550bb9276e2b6915c913b227452289cb8cae19b244ed1c313b6196433584790926284c4e586990d9a1b9451986490e7e227444f883d007200f426f851f0aed272e8e189db0cb219ac23c849309161c3429989f10a3e272c5098a050e36102c255854d105f20bc44f883d0aed471e37385370e19470e8e191c58cb619b28e1c64f123e261436d91c0a37f168c8df51c1806e00ec134834706ba2554132871b048a09344dc83690e8e0a54450908d0659215e42b8885102546fe35d86070b7d1a7e34f8037007618ec13251bd8a66144a426c86f109946ae3178670a33b14fc26f519b8aca16628ccc6490b95465e43e876300c5121e24388199032018a34fc62f0d3e19c26efc063232e07c26eac84b110a22526dac14d01052096412878991161e222a3c5470105365e8c0883490e7)) (q (ReplayFast.packedGroup 6 0x4c4e3688874a6231b141af9088a61f1874397530d8c3a1caa985c24904cd4c261248284a60f080417053058eae1caa981c40d0ca61132980d0bb0aa1106e20d863ea4a71b2492952ff8e52111c3a152fd869a059496752fb8a6e4bc2959c4130cbe4aca89cc6bb22714be6312854ca5ef1b8c3a652f5812200b294bc6bb252d20de0b28836a5e71b9497652af86de4aba978c6e725d94a1635a9284a5df1b8c976524f8c8a493a976c6bf062e1c42975c6b5210b421488f52e984021702973d12104f1460e36f820b04f2460c17a52e58b3e1b7c43a52e3853a0cfa970c8430e85096612c8340a12b1b1c84a52af84a64aba96fc34f25bb1ad439652db8ed2223a96cc34d21921cb442e888f0c52453c2a8516da2da071a96bc2fd23f54b568cb8774a5a71ab491d509b8d7e426a968c297065d4b3e864832ea59b08e410e52cb896a1372964c2010b894b1e30d8728a58b199c31f52c3a12e15e2960c4e102b20ff42a452bf849a0cf240cc29d0d5112161f782351032121295ed131114e1d0a955c6cf25554aee45087570e514ae632086b30e514ade12692aea56b07e413151398dca44e2959c3d108d94ac69538578a55f0d4c7c351998bf64662956c4ab0db24aae3568ed5a10a153430d86211daa1ca2954c3170e1d4a9e41f883d254b1d5c83d92a38e52185c39f52a1a0f61534310873ea53f1794386529d80460a9a89cc5fb22714a56898854ea273176c2f0866122724a5410b529b8a3e1bda94cc4470e554a5e37285fb0e1a1c3c28f831d09da0eec2ed85e121fa4a560f085c0a5270e741e95291a47611ec9048898a51f453c2a6455b8ab61cd2946c87510661532945c23b042d4a260829287858e048292fd25f11414a161a7872aa5070ea44008062a5031b0439a527f8d5e16c293ec85310fd49ee2f286f6a4f30c5c38a43b38766428293bc3470e5549d61298288a4e70bf416d5271a2622072937c6bd0a821c42936c757110149ae2049134892b12542cc526980520f52933c15b0a91499635785e70df1498e35e870ca4c30a1414382510435497e893854ca4bb13b440f8832a4b7054c090525984a60cf292bd24f0aa1495608281208f8f1d843e3828ca4a7080416d52518aae166a927d1010e5549363a98772a4971e243aa5249849218fa923c557076e12d429786c709b5491624484132487155c8a952418a7e1c5291fc6dd114a228c8c0881f10e213b42f2851f0e2948f61b09088a477191439452398dd6431a912c6c3244948de880872c910b11ec442523586ae1cda919c6ad246319148ea922fa2021ca2916d17b066148ae40a8834a453198c8ac52278a4641ba912c55d0e69482e27c8548a4131d6c2bb51d589564736205854ca26b1c64123834d226946e60e08390a1ef08c487b51b7881a15328d4c6c723330edc850517581c61d8a8b7c6452285452629186f6a20b091c19a50ff8dc643e63318748a18b204c40f84ec88df18c423750c1873a0f5a433c86710a942f62f386f6a14f47342af508b8e3646a2243c047090d155638f8554a0fb1c6486050798b46482283ac06923a920862cf88209c17128c8db49db8816431241bc71f106d227e0a890f88b7f168c2df488d8dba45d2230c04f08c1222e1b390bc910b192c83a4883885641e240bc59f102d21f638d920a89ef1a6427b487b8306382a43cc71f211521de02191b890e3167c8cc486f8e46276a436c71b21fd21ae38e916e90d30d94882485f8e364522198c71f066116c62ce85b0822b00c408a45cb8b3e172a0f9c03303e507d601981f483e300cc0f843ab806a0eaa1d4c03507510eb601a83ac815700bc05540a7805e029a054c02f015102b601780ac8253010c09441278086049a095c043025504960218124823300c408c40bb808202ea05ec0410179030602080c0817f010405f420f808a083a106c0450419046e018811a8423011410841178062045a42ec71f20f90f1602383c4878f011c1e343c3808e0f0a3a1c71b0e8517362cf85cc8ed3227c3b44853913e214a009c86d00251ff643687fc8f6b21b43da476f90da1dba422c86d10bd1f1643687c48eef21b43bb480590da20123b3c87d0ecd1fee43e885c8feb21f43fd47b390fa1eca3c6c87d0f191e0643e87808fab1fd43ea47cf8fea1f3a3d1c7f50f45208e4228822901f2114407486390de21a2425c88511051f2e44287ca8fe7221442544b38fe612ca400c7f3100121863f98862905b1fcc41648078fe6201a41dc83b10c11fc641d87f08f8f20ec3e347b790761eda3d7c83b0f5d1d4e44687528ff322343fc4797911a1e5a3d8c88b0f611a2643d8688903b21e4344481b90ee1a223b4c8710d1118ae435862a896720742594767903612ca031c76900c51d863b380628ebf1d8403147558ebe018a009c75500251d4e3a9801291270da4328871b02ca091c85347eb8fd61fd44548f769063228444988310aa5453638d914c865b1c7c19643358e3e0cd2197c71f065d0cce38f83328e531c64394472f8e321cba2a8c71d0aa1153638e854c8a9f1c742a745538e3a154a2d9c59d0b6516de2ce85b68b6b16742da45b98b3a16e2227c04f089d151e2d38546a3df1c8c8f751c38e46470a4f8c5a513e1432e24590ca8d3f1c8434f52238492463a8a5c72322954576391915ca2b31c8c8ac50fb846e) (ReplayFast.packedGroup 6 0x137c25a84b9026122de03f86cb008e3a3c6a88d4d01fe22dc73f82c7280522de0238e8f07ee020403f807b0d9622da8b3c23b22cd288637a85af144150463fe882a928f0acc2d78946a81f04c401481090bb20f5a45bc0451ce2011c7478d511a9a22dc10d802703d2500e2848130916f3a540228e71008e3a3c0258d511a9a17542ec94031d3a042437a8131116e0f2c04145098a121444354540d8a1a3a6aa05c7a90395435603f807d21a9502611c821aa80f03fc0a48130a80717542ec870c8baf011473880471d1e15d47488e9b07ea115428683d90baa175c33653ff8292053472582b31cfd4d662559358a7fb080c171823f0bb9095e151825706794fae0a88120a7c7178c94585da8fc7055486d45bf809601240df43578b7e4ef453087e306ae294a9eec4ab0aa54ef61b9914aa6374fac39550a58b3207640ed889d0c2219ca44ed0c30106184c38a47e3a7c629842df84b50fc62254447884b20f645dc52d889d279e45f498e93e714ba179428f86cf0ded1f8e9f18a61222a297c9e790a514ba1b3c39493dd0c2e1f8c43f50a5a22a297c9e7923b149e4f3498d8a58913b294432793bc902314cc97845bfa7fa294c45e88bf280629742df8a5927fa294ca018a5d0dce4ffc53093cf214a297c320940714b6169432a917d0bfa50142ed90e514a211e444e83bb080e193c1a3844910221caaa03d40314ba429452f864127fe29849e786490dae4fdc1a3889ca14b1ae485254058caa17f4335489d849a4ffc530889d0d261ae419e8a5f06c61904a0291d914b550169e79142913b09349fe8a530dce4ffc53093cf214a297c32085330e1a17942fe8a5b04c645dc0f6889c8b7f1b9c35d86072426170438785bf0a7a08f40418355049a099c0768672a807445452f940311421d5c451884b27fe29849eed3cf2476293c367931b14b24f749e586f8a8074ffc53086cf27fa294c39f864f0ad6294298fc5a50dda4c7aa00c4df086e13729ffd3fd14a64f8e375865727c54c7e25a931ea7fb0d5c530856706fe15bc52b8a5514a212ac8db8833103e12ac8f7918914ba296c1e0935886af4f3c1ab93fd14bd0d5e1ab93ff215e297a9ffd3cf27fb29549fdc6d909563b529fcc5532262229c910524fa49e47529fbd2990e7d44062559100a173093485c53f58c9e2942446c59f11194fce36c8ed4a7e3470c34d9314a7df1ae484451018e5244048db53ed8da6148c394926da4da1bda9f5c853111d4fa628f8516a7cf0f443768512a77b4ef439f41cda32e07329f2c6a9020a0a7492d50e18b4a43829f1c3730e954f861d385b0a7bf41ec8bb50938d8e424a9eec24d06aa099c1318a4b040229241808a5d0c0e46fc2198672a4fb1bdc93e85caa7b70d8439c53d99eee188c19653d78cae456240dc863103512560ea84948ed30a4c3b453d587fe0ee29e9c3c12442229440a8448a7a344c444c872ea79f4f449e78a5ea7a31aac91e53cf8d561ab435986b514ba2964524860725d14f361db91bea79717948d453c9875e0e92939c8a51146213442585b30df207b493953c78d360b6a9e2c20104c54f0e83d8f76a78309a413381f9049e00b29dfc34d0e5d4ef636d8a4a913b22742d953bb8d6a0d2c395485b882610e23eac2790416216c3ea82faa773184c00c8082a76f17f41ec47058e0a1bfc35453b584e608329d9c0d3038d4ec60a687090e06042e09881098216042435448078022002422280bd07861dee403877aa75f09449d6c2152757198414053a981ea04629d3c63108754e96217863e8f0b1f7c3c253a387be0e5c08b878707514e862e4820ea73f05349cec23906414e6e3c48124a73300bc06e8754a72f174423583d4a72b0364017804301ea1d7c3bf938ea72718f421e5391804e008c0b9538f8302045a9c6c0f702ea045a9c5c70b080a171430a538987f2175486f83d4a70f201c3c94475872e0ea2237c46f08e94e1632e8750a70715d4837538180fa15229bfc0770a914df6092800f04194dee345869909b92006318843c8f0f20043c3537982b21522216c42d0c7d13361168033008604e48b544c189821334354537788b2033219cc10d01260ce40b95375a302206a3c0c7810ee94dce08686a8a6e303d408b536f83ca080a11bc237042d029e08a8009014d4db62808130a6d71c2c190536981ee05ec08b5367812602d23b9c087017a02a48d18772a6cb19f434293639eee4d86847832ca6bf025407680b4a16f04bc85b535d826e4d2407c877526b71e340935171807a45c29acc6d30a4613b29abc6cb2236137a9aac6171eed4d4e3b4887ea6a31b8414b907ca69f37542d8534d8d020cb29a5c0f902493d7606a80d31eb94d2604580bca68f038406b8e5c9fdf0fb41f38fee897712ec28b4277848e09da860c3f3218107c60ef81f0a68b1b6c97f50978e8a425c2bd5343849a0d029a0c69306854cfe223872ea67b408c1c29008a6771dfc3c553398ca23dda89dc22f22d50df61be825322761a6c1a253378d5a1cb23b7c76f0f054cd62058426a65f45ac9975333a29e1e72998c6cf0e854cbe415852aa65b1b643a1532b8c8a1cba994c67f0c421532993c29305ed4c9645388990e8a1d0c30b93238cea1ca2990c6cf25fd4c7e36586a8a63b197c37683d10bb54c6e3208728a6330d2c43c531786ba0e3a98ac355257d))) (q (q (ReplayFast.packedGroup 6 0x80aa70c23529bf051c8cb54dd8c6618f423b54db8ed643baa6cc0ed086a4d9aa6bc09321ca05ca9dbc45509f24edc2a454d58f4e071aa69c63304c51f1614780a18f8a1eaa04fc0a1013e18fa2e8c5d108ae0f52a52c0ed2949534614f802c846f078411b54cf88ba533607484a6a1bf196486f44218c8a102c2105411a8220ea2a65c6eb238520663928818a9931024210455b8d72156aa63d28505264b6aa62c6910d321c4227bc5150dce13dc28954c387ea0f52a60c23d070e09a2a50d34901f252829bfc00902490a1e03d937e84ff0a1c319827ea97f17f438a54bd912e21342dc54bb86920cbaa5cc6ad27ed028e058824f0145222e123888aa85f03d4a175371826a4dc29b9c30d28860492087c10f26e552de0cf838aa96b097431f54b383be0832a58c42d016952be01a83e722d5503ea0780a8a95b15d40e554ab87ee020aa2fc08b28bd52a60bb802f01c251ee09b947a8e131c0c3848104a94f0fd422c83d2a377045c8dd852aa94b10cc05a542581da50929abc2a90615005e010801d002e009c9ab54a385520462a50d09f0249527e0ac9452a93b16f430a549b8b8e086aa08d4110a514dae0ad936aa933175410d5497a142080aa4ac0eb086e02d29cdd39b038d524e07580b4822b0454879d0f3038d524621984a6a91f02240544d6d826e35b4093548d8482020aa45c139046a0494a44c30f28871f7c3c8542f826a510ca175487810e034405e54858c0e19b2083c1070261520e04880e50169520607f8826a8ff10042c885488d7f1afc14e8f80a8fb005c00e80828f0b07941534015802a006c04142d585aa0b1435440a7a346029a08dc785023551ee021916ca8f3100407784a6873f0e7c1dc547790e621542e7547582421af40825473808e0e5c9415471858a080aa37c2410c2951b6168925aa71b04f49c6546b821e05caa34c2d121ad519e04a80970c7d51962de83b8a8c709cc05d54618f52071aa2fc4450179517613780baa85300c4a14545b806205041f69428a8b32a6c538834b15dd515e1cb85c90789515625a851ca8a700dc075808288bf114c22f863e8ea3198c3a854518ad248a2a27c4e7024d50b6113942ca35b07248d685288b7716ec171544d8ec21f7c185544b806604ec02183f12275512601280cca88f088c0ef81f4a88b12d429986bd09bd510e99d8116a88307248798116a87f0fcc2349292a87b00d41f4916a9bf3022c05d487b90f637e40bc8dfe8d8b1b143608202a8771a3c91e4d359a6a06140bc8d30a87318dc2d185a91b0602d403c94378406098a6b4c4e71ad14d76069935c9b0718dc1334d599aae360c6d682b71ab150d6351868f074e137aa19c2b1027e0452a18c135285f03d4092542d85d20c2aa14d16b0f06045a69acd7102ee34d22ecc6370d4a168c2d4868f04ce098c2ec9428a85745ac37a87dd0621351607180d51a8950a616e8202a84f04e43b14d8585d60bb46c64d5b833a0a226abcd851ab60abc6ab4d8585620acc6c25425886a02d26efc1df1bbd508ea11818302f2354aa11cd5b02ea35c2053c77f014d508600d80670169507e131941d85a65032a0dc68f2111506604880cc9b9f0fdc6e75417824e20964128528a82b03448b5452d829214b2a09c7710175503e3b581c8a7374e6c3d2540d8b4616a43b25403826e049a9ffc0df0ec54ec605a802102414db634b86a30b4a169c28c851708aa0f52974c33322cf18a42a950d58b4616a411f8202a0f305946ecc4ab0a9d375e037807901da41e26e7c5a50b4e13e41eb48c39186231c0414d519bba375c2ba8d809a9b0fec1dc4a21848219b22ecc0390bb123ce1b488f310f125460ad8083047a0992422c0ed094d1d9611e82028be7373c6ec84e71acd121e22284868bb30404049911c8a1320e48c2832e89b310342a844c18d821cea0a5c6c925d101561fc916680a3010c0288e5280a71d9429440519aa2353402380451d1e39c428485d50bb21304028870d0e1e14049d840519a9a35440228e71008e3a3c28485d90982042402888271d29014626c85ab00a20114738939f1cfe35346a880471d1e14242ec84c10212175474e85c700aa014c37a85f3108a20aca01814b0261136602880451ce24e7c73f8d4d1aa2011c74785090bb2130408485d51d3a0b8c73484d91d2a1bd44a893ff128f0acc45bc1211c9513660228e711a9a35440238e8f0a1217642608109104d13060238e8f008a39c428485d51d3a17640288d511a9a1a4c35e86c7273e0b8c73f8e6909b23a5426084d11d1a251c72545d7a1420b8a284c0451ce2011c7478d511a9a175c10d802703d222dc28490d5026122de0238e8f008a39c42eb821b004e209c74a90cf1cd2014435e86c7273e39fc26c8e9d07f2185226cc6c70d7a288437a8e8d12a213641598e4a904f053c9b645d7808a39c48678e69008e3a3c040807d0bae3a5428083d7005204c22ebc0451ce208e473f823b1d3a01f4028851f0dea1c544a882b31c9614b607f812080a3011c747940d008a39c40238e8f00a214b40a6814f21aa39fc74a85d50dea3a72028c2a9000a0144296811f0296392c413877f023114b645b86cb008a39c40238e8f1aa23534a07414b80a201540a5814f1cca3a542eb852ca807011c747805100aa138c280852b1d2922de45b80471d1e0fdc1f9807f0d96) (ReplayFast.packedGroup 6 0x53cc39595e32bc9581e1248282ac0b18c43365603a9060a0a2eec6ed0cc21772b00c07900ee0c82affc17f1c3157f63278b4cabf7075c1c955f9893a19ca2efc6550bbd57de94985dea6eb167c9ba8278abeb17948da8672abe717fc37686550796176aaf8c4350ce557be36a950516c25744451884b0df20bf41c955ed836e06e41ba9418abb30bf4aec55eb8f860a2a445c651111557a631d8284aa3f0dd4a8f55e7849a099a993c301264d5796a799298abc7223c31190bf220d578632a86ed0bf2176aaefc44725715776a7992990c4656c2ac8c6ed2b21576e8f686f8ab631f8419655a78caa569a40dc59d10354f0ead886190c3e4f0c39455d9840a0bd2aebc3cf0bc5575618a83130106128433852db8b3a4b6c95c55d3809601240da55d186d64ce2ae7d5830e7d546e425951aab9b08f4a698a20ab97082c3f287d105e957264518f76ab8b15ac06595c4ab8f01e40619260903b192c40e55c58cce0f44a6e8284ab8742343ab930d065957063df91a704f156fe8e295bd84fe08ec93055bb829a04c2adcc403094d569612395a4ab6f09249e255b58cb219c28b3d16706694be644a888f10ea453c97c55b384760872ad8c71910e621d4450889526a91d3e331856f0e9d56be32890bb90da42ec88c409f813e05caad6c093292556ae14a82c0ab530a54367936386d219441239362ab4f17e433655a58ca610244325557881a555aad1c0cb03795686482812aab3f18cc133444b88f2112a9aad3550e515676327873eab37179c40b55438b3e550a2e7c6490b9d56661b49338a45b48b43965597848e0ccaac0c34b2b0154661249518ab2b40cc81e86f5201144ce2cf864b22650b2616486a8ab2705d476553e982464fa2ac8c3d127c5563e3289298ab1b17e498e558b8416173aac4c659091619ba344c71b0d11561e06590caab071944ac153c3a786223aac2d0bb236d4d963f295848d134d943448875230a561645193d8a6cb189c9b255838c9e2d22ac0d4ff10f155fe32d91548157021c06880aaaafb196c924557b87f21452abcc6910a3955de7c78ee30302390a2aac1650aa955d62fc866eaae7122c98343a387460f4aab8c48b082610eaab7d24b024d1d462b78750aadb027ca9e4e09830e38223b4c6d50ed155ae32e85daaad350ec9245547aa8e049aab3c1e104c9559636a8bf6a627167c98955638bca19baab0c72d2abf1f3c44d555d8c4e1a14196555b8dca176aaacc40910c549ae322865324d5555e3298862aaab013402785e2aaa718f413247b5841a1ed43c7555181020862929c29d06b2494aaa7d1af0391503e04480d902ee503aaa6cc7f02962e52aa5cb2b165a4c7459a55398b3e54e28e8c02900564742aa4c88723022232aa3c0130f1d551632a866eaa87192c43255418aa618a4198553f812605ca974d14f217e4ba2a9ec10f02e54cce99981888fe31fc43c8553ba29e154aa92c5530c4a21d2a91c2492a4a548c87d8262aa731b7443a5511853e092ca885537807600dc1345307882610f2364c6c9260d27c637689f0aa6b10242135533849a0a741ac8342aa6310342a94ebf9d7e3cec0bd8e1eaa5f102c2a9552da8ce02d2a95c631087154a62f2952783da1702762cec51e8205ec71343cf809e0f3c016552584ce520c13f552384ce520c9845521809601240de481d8dc2167c1e09477103a0bcc41184f2aa3f159406581baaa3b094c1bd83448c57102c3158863230a20d44ed525fa23212ac92f47d385ea09d43de87d2a78f1a2c9e352b584964ad2a8dc2fd0df13e1e1298f86818b031423755198cb619b413195178bca07b4a8955158bca19caa89c6410d6616caa88c1f903d5540e14b82471142540c8468334aa1f0934131550d8dc61d2aa85c5e704f1495e2059256aa13092c1315299a5323dda8dac4a32369541e9dd917b263154160eb8375071d540e45288a310c61f4443a808f05ea03f42a5839b0412004c3cd816ca9c70c0436a86f8a8ef167ca3b53b98c224ee2845c59f21154ede2c293b6a8230fa4a085441827a51028ddc141237551ce1ef9472a6e704e49b954e187e2538235fc7250d7d35b607c8d6ca9731b3ca5c545d81165172403c0d7100d4e5609b9394a93b050c9d953d38c9e4f4a9c5c24127151f5636f87d4a6cb187c9b2545f81ae517aa2bc3eb28ad513e09d944ea71f04f49c7477381a21dca23ac3e308e9526609d93a8a74308a49d044958aca1252932c6d124c94e1637493848a07053c281547f847e5272a3cc23f29c517461fc85d0882f0564a3f40a3882e028a00bc11d002d51c611e9470a6d709049b5546587fe5192a09c23b29314e5e2c8947883e3088c0f8534787f24e5a446c64b11193d7606b8f5ca333038c9a348778d76466240bc6d7102d21c609a887690df1b5c43848698dd621ba3dfc71f10d10a3606a828d28261efa526c357149901460208050a8330394a0c52c98d924b22949c3f32525113e1fa844ea1f7078487d50f587e643d2a80c7eb220d534615094d0a9ff461444d872ca2bb1b8c8ae54fd82ca1542a7dd1310aa153e68c58332a9ef1544a7ad0bb1eed53ce30b861d26c54e162b693848a07140c09854f187ea11541ec549d87fe5272a77c6ed0bc153b6021813b232d53ae11485af03be07caa74c6bb0b81539e2b58514a9cb196433754e38b7a)) (q (ReplayFast.packedGroup 6 0x297c8558b608b671b1c451884b0fa2023c502857321460d9c36a829706021ac4a7182f50df617941148523235217040f9855f03da16cc568439b811e428c34483670daa0a5cadb839b0ecf2f1c8558a7687371a24124826303da099c0478a0521461b5414b83010736228c8c3439b8d6215cc3e5884b057e0aec37d81130692147c2918ad10d8e12d4853839a8b6712d41cdc7cb1096454415f42778caa55d20b3c6450c822ab2047c29706ce1b54356808f278612a49aa9613069a28142b990a30d12157c0b39095256a005c13b8651048e574444588a51146228445380fd0f7a20548c087d10eae1d6c9fa92b90e52238456b861b02d24fec2578acb2a8e0c1418194bb0dee09e42928aeb0caa564437693e3157a0eec224847f0ebe1d8c3a9820904e909deaed8a58802f4ad4a9b86cb0cb6092490a826304ce07f405980b1086e10d4217866f0bca1bdc28f801709be00b408f90d30749059e1a5834d06ce4bfc8c38641114a29c48c09093235217942fc8a73219e09e452483752c3d023e35683670daa590caec9613069a1ab434486d5011e0d9c97f91870c8222945569181029656dc2f285f9149e09e4557408fac260d3435686890daa42540b38ad70b3a19042d98a552ba2229442691812c7a542c2038ad90caa023c33784390bca4f82047d613069a2954445871f052e167435686d52ba2228c43a80fd0c822294b1e808f0736229c3ad884b0f7a194446c88db140a0d9c23c950302da0c143cc8767229217bc2f686f50afa465c9ff80d304ed16ce84a8ad711ba4ad4a9b865b0492098c13381ed03fa02cc058911b0b66212483d91868b671b2c2d985b90bca0e9c33788e389c2126cb1841678d1254dc84a86cb2c260d343568a0506ce1b5414b92e102d2059c9fd92ff230e3b5495393550c82229445184a9095e238c47088e523021f448268a592a8e52ec37b82790a3e2bac26e84db20e6180408e83af25a202cc9e054bb8dea15e42bb80e107de58ea826c3752976488c0ce904cabb7190497f55d9ac260d2c1a68a6714da584c1a5834d0d5a0d9c36a92ff1daa4d5432084a9253629c29aac88110fe1d5c83d9354aab311e42bb529b8d8e46a41db85e52536136a20dc659083552ee1ba961f2bb20e22a0bc13b282d4fd6022804305f54b4636584db09ba0ec4b18508382ca52ea502ca0521064fd436a83670d5a590cb09834b069a1a245378aab212a2b842ce864125a2295c124826303da196c1ba962124462aec05b9609081a22943a3884d08f2558c2d952d1852e1c7cae8888b114a4b4445153f5852e1b541b386ad2c86584c1a6868923ba1b540eb950507264fd417e88a30fa2212c17a86f90bca19b43398655093a2abc1058a4ea10728148419613069a2b52841c6892a0a420aa7bc6452ab1420eb09834b069a1ab434495372bf6573484153f59eee57449fa508385fa1b5446e8a6d14aa0c54ae891b5114619cc4259082940b428c50295db29ee2b9aaedca0521461a241b386d5052e4774a8295fb2bfa576c17e8f77114622843e8912705ea57bc445820b02ca58faaedd1dd21461a241b386d5052e57ecafe82fd1eee228c45087d11096449c17a95db2bdf297cb168b4cabb71b54445820b02ca2bd457786550d5e576a968c8750a9658f2502d0a31a021b541b390a3140a5904450908d0d122b749688349178e080610090952c2d281685186892c4e22848468d0515ba281450381d70d5e4b441a48393178e573418a95f52bdd589e85186890daa5744b1356419eee45043279640ac87191497f5641ab4e4774667563fab4e2bd2b1ec71f0ca2091c43153e78ad64f9a9b2c6b129c507ce451884b0fa21f2c1b386d5052e0c04358834926ca0af417a82f726c607cc15d55478daa0bd417b86fb041204ecaa3563b860a0c0c8b654f786ce1b5414b90ab82ca42aca7b5639a0f645329b2c3670daa0a5c18086b106921bec4259364ac6f0ff42705585ab0a5822b1ac2e32b4e433ab19c04b025a46d2a7bc3350c4618a4a7b5631823e020ab17c3a709c158b620694fcac570c548da5629a6025822968c36725a2441c0b282472c4f54145b0561784d2534cb0b56258492098ab0bc26326be19c2a8fc47b2a3d1a261a3961306c20d9c3449617230d1a261a38367052e1b54344936510961f443e5936306021ac4a7182bd05760bdc17a86fb045207ce29181f30f2221c2b10c0cb06ea199c98441f383be07cab08d0f50a31547eb0884248d130d841a386892c26547c1ae8bd0ac1f0fc48cb551fac420d1cb0986890daa0a5c9b183612c4a583c0af816514be075ca8f560f868e0a5c1b3960f065d58961ae8bc6ac430d1c36a96130d120d841a383672c42193c7bb961791424234968835d2c2d588e1ba894aac430d745d9561f8492456ab0ed18511521fa489884ab1eee18842a9561b893a457ab0cc3750501585e5e3816514ed585625a852f0a2a145c34586ed21ea137ab09c6d50d5a578a344c6b10d1158460bb857a83e71edc3d7820f24ca07caae2c3752b89454637d811322a11a261a386d506ce0a5c344936510961f443e5830129c60af437d82f701ea04d41f884e5282d54be0b2952eac1f46144549186ac1b1d6c843560b87a21472a92c1652a49540632882472a0158263278f76abfb1944afe55e586ea06e2af1c29706ce) (ReplayFast.packedGroup 6 0x185263bc65b0cdd31b63ee830a98c70dc495b4c55a9ea21b2623c5670e992fc629f86bd0e212e5632b9484966b0fdc1eb4a9d8c8a19fc33a922f239926be88993250e8644c433f91cc935b14fc977482f8806523212ac9a918ee20bc2b2825518d926ae205925e905f20bc4d4916118ed095612a840d18a909564d48c7704aa318c2b38565190e517462a49a9935a095463189ab18aa15bc64386d9135e26a24d6c9ab18aa26a412a8c63135a43fc64386d9135f31b48ea840b24be44c432888a7166a1d0c0658363244526b6636825518c626b46438c830da6148c4d58c551352475420588332262453c92f881f114e20f432884ef0e8615e459a812306c60704ad149ad9356315432c907e9357095463189a908f631b48ea914f107a15dc41a8815081244c44539221190e148c64186e3218e2cd4329844909ce147c406915d23de484c0d581b118fe2a7477686432a3d26a66239225105f32149558c7704aa318c4d4851f0a46320ca6389ad190a4aac63b882f190e095463186d9135626bca5d857b03822fc45ca8c7f0d66190495c92ff111e0d8c1b5907b166a488432d95c718aa0e4424890c2972b2fc430393cd0e2a311c8e283170c8a2cd45ca836b0d6a4bfaa63cc83190a531c44792b9299231fa4d6cc85298e223c95c94e318fd26a664292ab18ee20bc643825518c61b644d689a9297615dc2bc80e1298e21fc44792b918fe538c64186ad0dee1bec39685e507de08d40a1954d069e45b2a71c4792993181c33954c7905e321c12a8c630db2453c83d873f0c4221ac63654bb907a4a9c83d86ad0d661cfc6418c7f0c8e5212417cc85255631dc12a8c63293a320c29194bb0c36195c3388c6d08f220bc43554bba93a320c3568729111e453c1bc94bb0e9e3152a5dc25518c6473c63651c386f2470aa4ec37923dd4aae9558c870ace52748ae8c82a93b095463186ad293a311c9188c6ca93b4aac2ee8c86a7e7195c8bf52ab98da095463184ab255631fc35993f2a557095463185ab293a155c6368c47153a12ac32291d5255644c46418899250a181caa6549da93a31542b29070a93b31b412a8c6328e31034a2ec64f24bd48a6367873e84ab09548518c848d731ae491e425584aa48a46238869190e51746419471111e41ec39f86db17e151c695c93cd18fd51764348c8704aa1b3c39f88a10eae48a462386ad0e52190463f9095172a4b7c54e5229a45221a46435229a45244bc63653f58d8e1702914cc550ad64fd49148c86a7eb2fc436d825522d2428c6428757153a4ae496f8c7f172a484464186ad2476425462352118d8e1b9c2999210a7c3124c2cc53c382b2020c1fb840108dd456625a85330a2d09563238255166a1944643856d22b142de2a883632579095612a815f2472321c3278c550196191c3108249050a0d8c6368551224e228442f8bf084ab48e4643864f18aa191c4d589af0ad6032c1ba828504fe06fc0f38255216e53726efc2231bbd4df63c687b326f94f0604380baa70b1ae439a535582a2436a970c78302314b46209848b0871219e433827880ef01dc09052c58a464a423cdc0130f3605aa939c2532589473e25591b6a2cf544c6ea92b8a2a3196c124960304cd42e62f29364a157102c43150a78e4a55fa826c0d528b9201e1f08806a08f05e4a4e4d5b86ba56da682c6d92c11173e36b85ce955f1c84ab44aad86b642e20f2c1e528e1293e8698083009211ba502c6af24e5238e35a94c68bdb0c4c2f648db8bf246a23f6d0471f191ef614b95cb04e91ebe1c98671062658aa3ccc401094d1d9e374956a8e8f12743384627906620e443a91850c4e0cca344c48b08d917b611f82d88bbb12742dbc6570ce116ce893886a896707f413144af86ba08021cdc5f90b850e6623d94c886a320fc2bb430586ca2c42181c379270909d614b91ce83e7091c19641f18dda582a0b4c24b042d03f61ce83b881f7423489391668173067c6ad408f8bca471200bc08f140a428c1b386d5052e1c7c1cd8017230e1e642ee88a51146229c328824726c6222c2ce86af109a1ef48c087d1109621d43ad80fd2a164fd425480fb29c61be437b83050606147c2928523017242ac0bc8a031a1233849f38cc10af611fc03187630ec212cc13a87af073207c42db40b9895223bc56e8af506a22b442a587ed27ce465c56180b908fe1d1a07dc2970daa0d9c8518a05011e005c3cc839b0bba461c45291812a161c7c357859d114621d40b490ab01f634220b4c2970daa0d9c8518a05011e0e6c2ee8017230e228c3e893f50f3222948c0950b0e3e1abc2ce8875111603f4453875b109623bc56e8af502d212bc255865511b6551a07dc655140617bc2f685e50cde11e436a88a30fa24fd4453875b11b615ec2bb82f70386071429180fb2add005e8c382970daa0d9c851808f07361774357859d0d121c7c45181f310961d9c43a84a90b66092432d921504c607f413380b32a6e1b2c00b92d10a3e1bdc2f2866f0866238a46dc5e50dea2366aac866e8b671a242d945dd9a0a42ac57745b386ea548a0f9c6b106020e6c0478a0521460d9c36a829711461f4442582f529c61bec10282290bca148c0f98ad115de17749328af487370a5c36a83672146023c1cd87991116461c45291810b661d9c0a585e504f223640b285f91a1123662fc8af48f33)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc23c8471226a223c8a791d5133615a427d95d7137e45dc12a5135a5a64ae44da89a70c0e44d271dd1270eae473433c923a93534f7c12a492f8cb2013c024841322e52226444892f22ca268428f8533133638ec4d450bd88124f4a4d4c9a90aed38ee23d93cd132926a641f9127239e267a497c88922ca268428f89b5135226ec3569291132a46a41db85e51c761bdc4408757119e4b7c964892e9c771b3c36889bf0cba09524d4c06d08862684033801d00364a0491284cb132a129ca1088cf02e611ec71d8f4f02f63b72444c8891376110c036806722ca42f491284a69113269c359804f009a147c44489bf135248244da86cf261a228c42586f70bca179ca778254a413269c02691e1247209524d4d16500da269c4d08069009a15248f09239135122264d386410d6642f423c88890a66266c880899e9113197412a86b322ca268428f89b50da2179c37b9209111142f64d3851f246a26ec3599277136a4b6c44a888f109641ec98689bf0cba095436890bca61b193c91452dba572269a93bc9a7246a26ec02691e104aa48e4ae585e5297621544468533133548e6a7a89bea46b48d42db89bea46b193c8b289a10a3e48d44da86cf244a1cfc4ca960d114d48d639e844322ca14cc2b8465d8cba1ba4aaa5165a2ca15944cc51658ace158c4df899b28e2267a8b0c40d24bd44d632c84510cd544361fb840108d943c62fe955aa0fb0d3c96f955f0581112e9118671016e112a6cbc1fb2a11347e025804f0a3907ae34981ea9a3b139c7914d17858e4c7a689c04f2955320e14e8c8299ff08c48784ce9881a21ac6cb8428998b43d428a4ca38b52087c6c947418ca21d0239dc35b049a4d0439d4c79881a473c915844c866b0d3c8b240fb8956587407d83351142309e3118f76979f12aca984b69a282448440b4ae587ea0f5a181c30319fd10a636e8a0e879b1b7c3de4303860634741b083031a3a42046518ae508160f3463c816508510c0e1e68c7906062f3c1a586b5052a2b940b294ff079a31e4199862908511d46447872e8e9f1f8419944538d0619dc33e868520f910a6a7d8452860710a41818ca28853347c5728429212a344a214c3cd18f20d342ce86410d6610a43a78cc519d244d491c8b688607347c1e68c7928ba19141e68c790ea21cac447874f19d248e4a28830316d2331468b859f2afd1d3e255874e8ea30f3463c8453226219e4a978ae48e9f114c89883cd18f2473c662874f26a2309a214c6b306f20f3463c871f28a21d446748c270d9a12ac14b92da884710a430d8422a15316942d186149a3f2b941e68c792152191465186411a2642545e784532262347c5b48cff02ca1364b108cc49a3f0f3463c834b052a42a43208d130c8a328c68f93630dae236c68b50a9879a31e4a2e90a8a217553444750a99a3e0f3463c91611a3e0f3463c90a90c46309c8839185113622a484850a99a3e42a4447907b2bb23dda3a0c741221619ec9b0510b9eee19d43a050a995ca0f349df8c78955f1b6c9ec445391320f3463c923519fe114c689910d1a3a356c5e7829506961ad498687e9079a31e4885833288a748d432d8aaf0c7a457c8e2840324ee347498893db06c248f4854842b04c616ec4228453050549de91a8899109e1904a8c86b324ed2abe91a865b11320f3463c8aaf1a3a2b9432086b32b4548d65b48cff079a31e461387e922161efa3a7c3630e9d442e0b28ae4a16f10548534a0f8c96442a1e6c3cd1a26283c91a8d1c942319149424a0f95ca309c90f8d1f0db642dc5e7834f0d6a1cb4447907b2b3a451c662962116d10f361aa921f1a3e0f34651824d184e0dc467f83410816057c5078b692602451a507c3712a460f3685b8bcf0d6e093457290811a3a19041a7921f1a3e309c36d83cd067a448c1b1958f16d10f3690f8d1f184e1b6c57290b7179e420468e834f0c821c6435b859d049a284450786a7054646341528267016200b41d78cff074a1cac471888f095641ec67483cd2b3a331290fc37327e142de95b95e3053a1c94af7921f19fe328ca99815f2bb6102c85b92b6a57b4af42a855ef99fe195c68f86551a2e1b5c32c8cc5256e0d8ca99815f081a58a290fd2b7243e578e1b98d1ea43f576490f8d1d2876578a90fd2b706c6578c2d285a31a2e487c68955e3a56e54cc67f836302be093439290df21ca33142039628abb71b5c36c8d17263e33a2aecc6db184d1fae343867f06d21fac88255d18d9600ec01c82de8d13104c3444ddf808a377aae5c6570cd556de1a695b0aa272134a89527d8da60f04325927cab4b07b48b355a3869a1caa8a4c6d322914f8e32a93e2ab230fe41ea557f8e3e56929a7c641269e4ae289ac40d0ca644d2abac63d087155be7f885af1f3955ae6338017182955a600b8bfeaab3225c44a91811096566c1749264aaaf300400b8c50a4fb179c93e554da0f6451aaa3cc712a3f005c60f52a1a29e4a82a81cc59002e301aa7ad5df22ed538e32786511655531e00b8a8ca9771d5c95c50f98ca243e2a46c6d9159d51761a68ae496472c8c1b38b36a69b29748a38a8aa64b1d143a1862326994bbe12395568f5f0d743d752ab8c2a19ca917d4d30ce145861b38c26a1ff451c60950f986d21d1283fc56f21f1321e07b8115827a0452623c379188d321636d95e299070d4c19f4c7f8806) (ReplayFast.packedGroup 6 0x1a5c34783b90e1e184c388898b131e18b43388e0b185617942d28c3523f6481c60b93b90912258460447e18bca263c24584a118124ee4446853d182d17a634b868f07721c3c388898f21120e4c0ac862d0ce203bc9dc45b18c5a18dc2d8866d0ce241a42ecc23f04c516c66e48383010a30e431692090ce241a411085d9068e168c61886af0b4a30d42f38989131a0ee46d38db31b02377406f8143287630ec32091f5112e21342d883e90ec517661a385a5010a30d436885a318621abc2f3851f0dee22043ab91f5287630ea13dc27b009a18b431b837b232609ee3528d86810b02141ba808f0c5a18dc14081ad1b8d0216a1d8085068e34942d18b7116f61acc320835d06aa2c4459d8a610fc20a4c692908316c506b62d285a9029308ec10d40859a4a2dd42ec8db7010a1a9431b8343077236b46c9814923ce35820a4c3b902921a948918b1082931a9431b83431b5a364cae88d60810b0ee46d68d930c5a18dc35285a50d1e09ec6b281492ba20b6c16e90cf01fe068c0cb81ad223a35c46bd8d41010a050c069828301762cec5b1877102ca0bfe3d281c6829305241ba8b1084f705241dc8dad0d4a168c2d285a90d1e010c17681391b16086c10f827b219e088411d8d411b360b6c6de80d512ae2f5c2f487c6829316942d481491b160dd410f4149877236b417f82a90b4616a41768d651b7249ec03e81490406355a6dcc2a9077236b42d185a50b52169c07f8d5721aa080c6de80810b9236e409783d6a4f7068c0cb81ad1ae235ec6a080d31bf21dc43d281c70242508a6c9c04b009a49ea2ecc5d91a4a1a94a0d8d9322464a0691c8be317360d3453c5239a4720d3c1a48c8ca4732bf41a58aa29b272dec588834f14c1176669283b90d4a1a3c16d8d930b4a1a3c1dc86a505b6433c3168637287607f42ec83432c322dec59d834d14c1364e2d290cf0c5a18dc024828312492dd62d2941b1a5634945ba8d9306ea36da6c9c5a50d4a448c9a882549a4b34941b88d929a4b34942d285a904d6087c91c8d94a4f735941768d8a9b271a9498a4d25a4f60a5c2d285a31b260d1c0f987e7230a460444d82791a4a50ec9a04d938d1e0ee412382970b4a16a4135821f0b4642241c9838b033e364c1058d251a562bdc3599280a6a30d3457b5341a3ea34aa96dc21f1b294a0632095b6a4f71794904523984aa082c59d4ded862e503413143b9877248226ebd3411b2936366c68dec9b23190435994bd2571363e2d285a9281136366ca85c91ba5361e6b0951c8b5f37b46e685af1b0d35860b78171223935463518716947318dc1314305860a2e6a4fac1ab06850ee691c86111aa21c2c2d285a90482086c316867123ba44246c683b90b4a012c4c78a39124a4db410589f51b2235842738d8e877348e42d185a70c2235443168747077219c425282410d4643b438b4d8d9aa218b491c8671094a16942d48241043618dc347921505020c7c1c092da9aa349ec3168d510c6e16942d4824104360a026a8d2390e1616942d48241043649ec18b831f1b1a354420192811bae4d069a08dc89baf248c6eb534184da369a96dd08927714a062d285a90482086c6ca4d8d8d4a169468d8b6d1856082c6c68365262a31f293dd2390c6e0c5c1c090d504c5354691c831721aa1c2c31b8d5124ef0e1c1314dd7924a375c44e5239848241a48f44d559aaa354e0c081771aa548d61209068a3d318b43384219847608626aad1e91aa94826316866ca3f31a5c3478710a3231004352868f05ba05548c851e38462037c1475191807618dc13381fd01da020a8b9c4330771173636e85cca2cb0a541a582baa26b361c6d982b31abd44262d285a72b21421e004938e8897196c2255069880642a2831cafb15e2179c57b474d8c6619b22b0c5610e9926a606c813d0302071a4d3c401232126568bb91210b9d22260c9907090873e3c836857520d11bf642191768ad314cc3864489910a215c44643518c22184c041406586a2268488186fd0092013c0328351134215a4244866313311bf61a889a10b1601948384489891211ba2b4c9bb06a2268403286fd0ad226fa37ec9950092013c03283511342478c4cc912f133d198e8359067088a3a6a2b4c049009e478c4cc865d27ae0954884899a86a315cc0328351111226fa1a8c0650a3e15a44cd8351132a013c0258f2320ce13a44cf91cd229e20f4331435186a248944dd456980ca0d444dd85690e42006c024804b0dfa347c34886a32a7a06fc0db838321111bf6032804f009a012c28f86cd0dda1b9c12a89b512c645dc2ae88a320c63f5478f884b0b920bb437e4569932a0194025851f133e198c41f883d0ad2449c83d8999239a45dc25481f104a9198e02780490aee421c23c846f13310d464cf8351132a019402780490a3e269c4cc846f082611e423b85770cc6197c41e89a9137d269e1a889950ae60194027804b0a3e103444489bf0c9e497c8969129133619044d395e104aa45dc36b88a3109647e48d4927b13692226034806d22ba152437584b51a3d15a6206804f009620fc41e912720f646dc435909d0952266c4df86eb0a390d46032804f0092147c2b4846f133211ec1a845698a3e11e41a8ce3b06a1019644489990cb2147c8b289a11112266485189bb133e24bc4ca804f009a007400d8065003e01248898e3b107e)) (q (ReplayFast.packedGroup 6 0xde4838037007623dca9b8039137a091c14a90a30072291432086b7068e1cc201dca3311f100de47b86b70b5654dc1a390a3007228cc01b803b00e601d414988591246247c47e86412382099430a824523120d8cad8485991ee428c01c8907148a26f432088592a0d241e2d5807300ea470430a89038dd2470a47bd537068e428c51980370076255447b89290032253c8f8892d04ea46144a2889b23e5006685180189203082c214462b8e3a18aa2aac369048e155245ec17b1e7d1d0614a9362807300dc01d826900720d843a0801914791d0601c803700761d048f889b88e831b3c1a3874100724d8c14a835d12a91d0601c8a332146247a2e1c34b007b0da43a04039933a00dc01d91fd1206240432888bd0b86191494c86cf0db21b6c4b6897f007200f4a2249038d661ad44a24901917a170c51988f70d6a191401b803b23e247fc47e8265052a0914ad848bd8b8619145198037007624041b488f706964eec4478265229e42fc12288bd13b6241a480ca33006e00ec48091f111f924061b591d28b8728cc01b803b133a170c4808933126e0da448149379b3e27043208a33120200dc01d9507120747c44c945c3806e00f4ab885c31b3e24dc320890306d247dc4cb49039466240a49bca33006e00ec48783691281170e49b86170c82251401b8a330076367c4878745114242342e18941a3e2269249bc037007a55c44e38937225a25024e3c6b5138e4aec51749c78e4e1b3c4e349d78caa43c24e3c019138d26761ae95368e83091c3a04903920644b44834997932e44b44ce49c7806e00f44e3957113ad253e35686b5129d25166cf8944945f28cc01b803d26723ddc480864f2ae2240a2e1c36926310e6e01d803d0b860e6c2f28279145d0e6e01d803d073536761498d9c9db73ad476d85751dbd43a636592a8a1ab1acc92750b98dca421e2fe870c9d4f05dc0ba8e049bff17f48e24ddb8d6648ea6d0c30105260aea500d30d088e4b4a4ebd225147a00ec8498a1f13ae19048968a009b3f00ec01e86c70b8936762ce91b09b33191492b46a78d4e1382284c5090a9d362e6ff8eb102ee3a9a6c2c6ad27d90a2602680490c7a18c414440fd87e603f204ec0cd004a008c04d809d21d255441ea4d8182de0a94a8e4d7981d20fd422c944907a9351601780412829350e87e9309042d34fe06b94ae9a7304dc9cd4905920a071a4c4c4c309a21aa22c7d4c715f114762c78d3f13122a8c35e8a9f0d9e34e454a851d15261cfc8bb865104aa57145264d3f91421d5c3638d3da5722a6a69cc58f13122a8c3558b27a7f62a5a28ec51d13122a8c32786cf0e7e228436386c30eae2a6c95c8aa09313195c53d86cb14ca1b1c35e86c315362a7c55092b9112a212c85c866c8fc31b7c9ba458f8d862a8228ec6bd153d06b69b28a7a80bb35ac6c08d3d223a0172030c01d024101766bc8d811b1634f469c805d035a105c271858f024e1e2c3fc8061210e3512030cd3d1b0201846a086970d4614740ce856b0fc24e5c1cb841d0751163e0798b271a8906b66a083a71af21a3c35184e11b02362c0ac858f1a7a34e402e806100be1a9437885331312367c3f08397035a03cc09082a906ba0b6c8c89421083a0ea43ff87df0622366406a8d3e835b1f84378858f0d2e1a3c0d6870e8fc3367406a8d42835b163c0d68d8102b234f402e806100be350431686350c6e0e5c3f0819f070611dc131939721aa107415483a90ffe1f7c1888db08fc3163c69c805d00c2033c6a0838b06ba048401080b5083a0ea43fb8789024a36143f04d9f9b16360406781591a7200dc02491729b1735e46a083a70d461a3c26d4d79a87634f46b88d389a8f0d74090458f9a7a360469c943b1a8e163c6b8c4350abd351e6c08d39006e18dc1c38263283a362c6a2cda101aa351a69ecd811ae2351469e80d71b3d2c9e01b85a90b4e2c9a69ccd3901b6034469e8ddb1af206746d15193a86a3502876c6970d4643b428c51738c5a0d443364d819bb6360288ec58f1bc543b61fa936ca13f0ca453d508788b2421a07dc6db052e03ea843c5a50b4e530a841c39707851ed63da81249bb7037c6d34dbda3461dfc6de476f81b24e343b78dae9ba30f848b54dcd87ca45aa6e3d09f286136f684380a89b731d7c8d18daf82ee523a3b5c17501ee50a2056c76b01593626aa78df89ad3376c6b48dd08fc336243f08dae9b6f2a0400b8a949b5b03e4a0b4d9b848243b26c9c2d721a9362e2d485a70092024401686a30d4a06540c781109b0f51fc1324d71833a37a26a0cd4123d13596531801714c9358e46788ed002e232a6a0cdcd1a8218b431b8d830cda17a41324d599ab2231a146c0870519355e1f194de8cd718b43354d418b46169c1fd91729a4b1acc9a74bfd8d2e1a8c5bac04b009e146247dc2f311f52c9e02492f495cb0e1c8fc498d84e20a324c5c4010a9126262d285a715c90a1631686370b4a16a40c8818f050a087a2f4c35d21a916c6a768774841b089c176820c891318b424443b98d2e1a3c6c781ad0e1d02161dc8db30bd2021417485a50b5216c496d47e185e6358a2f4c08506c616942d485b1043e375c59345b1810a0d8c3168637050212260d6866c810b50ec04285b10bd20d1c1dc86970d1e1c4438785a5186a168c618862d18761904359867109122ff498d87e08913) (ReplayFast.packedGroup 6 0x27bc52185e50c9216d4424885120f6214c3e785cd04f20bbc48e45b98a7e190c01a80330b7221443e788e71092214c83d87150bca09e448e90cd14861924177881691cf00cc01882fd062e25244a9487d8132428c47389171392586c43e42ef9eee00cc01882ef06ce0ba44db92af12a61adc15f487d923a274c2b38a430dae158c2b289ef13b221f44be8a0e90fb4444451887c93a7274c4f3c0371485274e45c89d313de14dc24e90a493a7247443e88a52302274c4c1820b04f245542f2958913b121f643e89d386d6260a4bec20b1305252614982be922f00cc01a8d9091cf271404c90a31476190492b884910a6586c48b897d04f21794afc47a1806600c41a595aa813327ec04c88e686bf00cc01a86b70b71026604c8a3106be1e8488a82548f4302645188349262225221afc02f00620d7c30e861b0f4209540b281890f3a453c85f855313871a1c19947a18132445451844278cf619e4017803102ca0624974879c86bf1e8433c802f006a0d7c4e1840b084e2446947880886bf026451890810aba244450c86b706be2522488c02f006a274a3d0c099146200bc0198035006224440c487a1109a20342dc93351432270c840855d13a70edc84982611c6924460af8165116b42cc12a4359849a0d649e245618c8247d46ea92568133239c04c82550ac200cc01a80311b2228646ad89490cef1ad414a907c8133158445a803300620d54957836f24b2455c4a4891f04ae0a441528099031e1ad4016838905fa0afc3e5889524763f1c4e14561a22e274c0178033006a24448fe89c30c8a15845058d91084a2864404880d112e48ec96986770d6a28b4abf8949062e494c12a4561a3fa270c9168a3706f200dc2b08a2d13ce1ab491889faa45b47f44e19117245a274a8fed11713a647f451b865710d20de4336917f13ce27eca8685e5141610344358a2d10661ab44259148a3fb445c4e98033006a49cc516930d11421d5c4738d9125be47f450c5273806600d46c893cd143148b689789faa3ff00bc01a95349c17140430381ff0ce6382c8da831f0e29445e017803523fe28244e18645222e27ea8ffc9fb005e00d48ff89c30c8a102c2138809229e48b44735257806600d491bc6b30b7148b61a7834d12920954a99922b82be15428ffc659006a3504473834d227a09528fed0951291445e205872f222e109a8fbc0090006035c96a80bca3e704e417590f1288643628f8c0f902d545ce10e821f010200ac1ea50c58dba0f04325840d095643142244019803245ca4d3c019134d09ee00c827a9ac300646b0435180320d42689c0191a25479e00c93c28f5f00643d74a4f8032293a20dc0190835474e00c9632a3830064aea43cf80320f3a8dac019236946f600c94d0a14b0064852489d803222724a8c01912a112ee00c84ba8a8b00642a24e0b8032382a8c6c0192319449600c9124a237006488d50dd80324372871c01921c5434e00c90d2805b006401640838032020a8d8c65118a9469e105915497e704e46cf4b2396460dac1b48bf2a3231a8cb178d408ed34d943b4887ea2cb190435792b92ab2450a8aac4292242341289dc21d259a08ec38a511da46e153a885c6c5211143c609c81249b13011c6c449c7938e08da4dcc2f3137136f606c8dbc9a7303e469c4d57808e355a6efc0331bbd430e357927c98ab1b6462a50b78e3a4bba841c72524e534fe0208d3ea07f1ad48b24ca38b4a328a3f5c6510fd50f361b283cc937b03dc4de501387be420a039c3f700e5088e11194b28dd7034c6fc45618dd615827e3c5a7216d3b7e06893c090331b2c40c42db8d960b6a170c6cb05c10b7636582dc945712d45154e7780863c8a736c3552a1d28163658a0491c71c644714dd18e3a4be26dcc71929ed36d635a95808ed31ac43b44daf88064eda6cfc03528e516ee36585ba9b1303846e84c47883e24da522c34d24590cb63ab908d052a4eec30e832c8983442c91d435b86b6130251ec019076e12e488d9125016210fa519c8f111a64b4c4764a2f8dda55524a0c4b50a662502515c04f009614cc3738518943f05140a186fa943747549158884938f37fc86749c181be09b44dc95ea937b05f4a1949b984da08949be42df8d960b7a4d9c60123ad26960489492933b0064861482f803220ba4cbc02f1b710f0e0698d88801b1ddc40280bd001a0f0a4c9c13f05660c2a4bfc39707be0eb24bbc153250d1fc609287f106d925b625a86e723792556392829d263d253e1e0935890af172c42b8448928b032c333837b24e9250635e84dc926f03646d74933861e24b6a21812a925309c41378fc6924739dc736826d1d0d15a637386bd0ad1247e984827f21f6534a48cc0190d4246348aa490f9da206047164907804a00a40b948fd81d24dda47cc3e9075123de09d81392025216612780b104c91ef60c194328e6300cc89d403b82ee00ea150c6cb05420b822d5c13b024d080e134826703c7078c10145018c0e53a21cdc019009636d203ac0d7088a02fa039c501104e00a41eb407185d650c2037d0451c5e107c81f403b805e0364a3d4019933a006201cc3652a0d00de3718c4680330064a9b8355006e23dca9b8347007600e451989191366287c13a91a7073500e601c8a3300e201bc039807506021b546cf890f134a0d943de8a1b120628aa01dcd9f12ed))) (q (q (ReplayFast.packedGroup 6 0x531426f49c38db61b5c36c8c10930b0a544c249b9839e0572197c367065d26de17694a093633da480b8575202126b671f8f5302f63b824d1c533096a1b9c296947522b214642b59108932316fc0df81b901ce020a4c2c29317d9260e026823b010525f677281751f212596065926092bf22444509176865f05941a494fb065d254e08786a9253a05ca4a6c187030a3ad24a4d38320d5250e7ab903b02fe391249fc36b149924c67158ecf03023dc2495cadf152e0d9c541492786ce298a48ec6e722b1245e0b985be9223300c1b38cc8921b30941b38d1a91df1b9cabd870c91d700d4019802f1c35239e4738c7d18560d945b648e791ce2cc41b58bec91cf0da41b38b1c91c3059485d42f58db60bd2468c01528fa05ca466c1b72bca033245dc90912e20f344fe48b38c9e3ddc68291410db63042458c61b0aa122b611a813901aa0f943b14891a11a449c0b294fd0a9e18a44e1487d893a4942432c8a70eb642d242fc6b5069632122c8c3490e81076e0e781d306a107660ed81d910be0d442c8867290bf076c0ec889d06a2128c339485d894a128c42bc99d072121561058ce88663091c1b4833090a715ec448872e89b70f94a13433f8d52136c1d38d4082df0a940b7833e90a31934ac5484f86021b5437d4849933a47ea40bc64527a24752407c36322811376b1b84dc901711542b848098a6614bc1814305860a0d9c1b58b008fe709240b447cd847a09a23dac2db053e085a3d0c9b928c11e7e076825d0e8b519ca5846c3805e036c8b5432d86960cb2242c0e10df61bdc50f84848c3f188430f928c8cff18c42179467292505b607c816c8b734a542dc46758cea19fc88e400b8b721d0c3a2913126510026112937d0eea02ec004800b0f691a06175812a8cef1b6c373853323f612d42b482fd0bca0bdc091908a8c071b942fd86bb0e1d11661fa84592999174e27c8570865f059419745098dca180c4c2432f914e1fa419786870a1116e685185b88b831a1c19745b9914e4cc42dc88990e861d1442f86750c2e1ca461b45b9914e22642e085d30cee45343a187450cea185c39485b88cef229c99645d3914e217a2e0c8a710be229c3a288a71132185c2e093230e8517064539141186516e660a917d180d142628483310d02309a2dac1651489140639086550c7d125636184de8847174c8674373a3aa0594a7c435f83a6073c04143278e3a42aa160c2ed1a710afe01780351c6e389437a8e32857300bc019803500623aec6fe84371d7106261b991ee813300041aa86b9068e00cc01882bf06ba0d7c0c488cd12561ad404c9285112a1f2c15c82c0813302640178641064e268a0c4c6b906ba0d7c1a3818911821ad4ab082ee83131ae41ae835f068e00cc018818902ca108c49f84278d6a41f2193ca09299246fc3038431064d108e14a8297124d0626017803103121e7c3ce87a30f9642fc44d82ef261e2174493435f868e00bc019803111de26dc4a9829506be06243cf87cb0582109c501435f82ca280a15fc35d0d72157c15f42ef8d6a1e8215fc6b905de0afa193c6bb2142170487a90cf04c238e470e85c91c810bbe1a38099005e0c9c17791bf0a02181ca4290cf04c2196470e8e4121ea172471c4327805e00d43218327109e1fcc4078895084647fc8fa84792b6a2762177c8e105de268a193c1d50c860d7c4a942ef9446250c35a8a112abe1e8215fc0330062272446889310cee264215cc29312bd075601980350c8248da0e8c6070295016e2b08a1c80b307440ea808280af223489092208003428c19382bf13ce0c9c29f83270132428c15f82ef1446181c38a89830b6a27bc32488b90572123c4ec83c10b9a000402b805b00b2280c63c80bb0eea1fec2fb448f83ae159424a85b90b310ae60eb860713061c542da89ef05721f344ec8565091e16623e6c5cd238a247215cc8b905fa0c5c4ce895313060a4c0198031092a276444685cd10aa24743e482b9068e541215fc32705de0afc01b8a271176382a2dcc48f13390afe1778327057e16e43e688b11c151f3619382ef057e16e42e5c607239116e64e8853f0926075c8cd42bf864e0bbc04c85b913f220244ba87190b96250c35a82be8b9725d418b92fb13c61734b11890c857f0a4c15f89e309564b9440e88a31a090afe32486d7006600c48fd856905fa179415f87cd0b9520261dd83c113c6158c4b645b98132192436b8327005e00d42dc83c12442229440691810b96179440491a912ca1914a9a480981320c9c2dc85cd064e02641e086490dae488445291810b9617948e288ad1c151f3e35a924e8b9b0dac8d345b98b6a22cc70545b58a6e1b9c909432785de026450e85b513d621a452089eb214628ec2cf8649248e271432285b91012203483d8897228227fc1b1914f0c8a1c64205923b10ca1cbc33c86b5064e154c4a689b102be320a2dac2ef143a02648518a3b0b9a275492289c513fe191420584ab122216d22e6c6dd0c960f042e689c50aae46a44ff85e50956103442b882108f2147c0eb859a8b9b428c51d85cd101620348888897111a17944758a11029625322e6c64523fd0bbe851887d0c860bbc51d9257109e203c2dcc5b513fd0bbe43e8099122e0bba2dac02f006a4cd2177d0a305de1b7c4c142ef8c86428c0198035130616e435b8953062e4bec29f89ad0e2a) (ReplayFast.packedGroup 6 0x11b6aa982650c6611b2050c0a103953bd67b38f7b1dea2fcc7c15247827a045a0ffc1ff27e9140e28181b69ea72a0c00b8a969e07050c09b8f029dc33d4c77081751f1938fe71f8f5302ee3e32922cdbb02f235ca91bc237043e0a7c16d522d8db21d02914c1ff29d1320e0b78c830241391e7238df302f6395a905c1e704c547fe7c78e4302ee3d528fec093020205ca8e8c317072547261059476a32331ec1a48bd0a2f3035c0718e7a9e333c648bc4f93874a07dc73940dd81b603747fa490f921e3dca753d1df1d4e46447564c27845a089c7c9443d887a309a702c18503063812808c3eb07ca416a7e7cf551dc605ec72144418802110278ccf191f9e0bb480851ad83560e3a8d3c355071d3d6e06980d91bed3cce0c08e2280133d8c7328f331dee00247ad4f339ed23bdc1768f5a8ccb46243324ee99dd20bcc799518b82ea060c7a54f0584be18fa09fc135027e3c126f7d18b20010b661ae82d8887b037c6f7443b882610f4263843aa33305ec0be8e2ca3230604707518b9f6a17247f94e738496099272fce731cbd1fce3f9823704c945e67fa8fcf20223c648aa8e90a2b33e4c75e8fcb1f763bf41598dfaa2af0354004515581aa04e40045153a112157a88ecf8f206e05e47aa508b89a245327efc06d00d215227d7c54902b60e427a7d56f20013b767c48edd02ea3d3a755cfa11ec533266648f8e92533b8c7c781751ea91dae3b58ec2924724a44918eab1fd13e8676181751e7d3e6e20991529f2b04e47044e15827e367a1d7ce15075e38a40bb8f48875f05e488e43a5a24a0ebc1d2425984ae05bc12c4eab84e63eba752d1bd05b9304636986d50da23042728c25700590b6616e82d90d4a52d2704c2ed001138060218e509b173e6c7d08f95045e3f7a664d1791d5605dc700487b90f633246c58e091d49355684583d29aa70d241a78bf49a6302049c04d2f9aaa34cc6a98d2f02ea34c28a6c9890596400a88ec1851c1938567b78e1502fe3ca2056c0ad21dd3d165378ae706962a625b3caf9153e0d2c53a49299252248a501cdcf140510fe209843e96a72d245a98b67218a2d6a764c43901693a8676481751e8939767508e5ca0fb0fdc1ec425b84b618fa801c15524a93ede049946a9e033c0480182f31f6d0e96016911b0749041e0a781069e2b04fca14476b827a1daa757d49726de41f2728c0471ca13a7e1f083e71e29397672e8e9f02723aba114c221043a08a27cdcfa11f35445e0ad823d064144461fb920aa213104c23850f38d1e4642353c6930d4d42ae84583d4a14b022c17f508b8b4e474277cc03500663be2727c0431c9d1066237841907ad39ce06f8e728ccb19949304e5f9cbe39ca750c13d1d41420e09b95a1038d397e0718e5e9f4308cc11582310bae3e827cdc5d71f3541f62d486a88baf175c1144f9b845a08d47cd411b84620ac408d4e4f808a01047274e4d80863932289c5130a3139360208e4c9fb704fc0a090168e2708d43894f5d81c23d7272ec13f027a04d47774da79b56369c3544c479e7e388c6238ff09c670134041420d83be0832708c0f91c6537c60fe831305b10c36176830c984f37c472e80d11c2126de61389b69d43050c09b8ea09f8f012407280829ebb034c7484e739eba46647394df181b2034c6f84fb9880a15222fdc9c31eed0ffe1ff839d01fa17ec1ea4fb38462046e09f811b0621397e06a8e5e9f5b10cca324f9f809e0fcc0414f97827a071a767c04d1d9d1e8609b87a09ca301047284def81aa036c6f74ed981ea04a20a6c14d020d3b3e8de802d03c20b8217fc0bd0ee20bfa6e6c0471b991c4e1f8942a82631c4c2a1853302613b1e07c91f2801f003c10643a98d764282003c13d271a1dac3c180070ffa0ea275dc13d02ea43cc9c64eb98a92138c75ac87126764dc2751c14f0a91390601a92829c73139c4f44e37aaae32fa71ac313071528661d88a189c670bac9b94b1b86ce0da458d477b888a517c3bd90129c5703743aa91970ee21db4a43847b01510b3636582cd0d5138967128fdb04563e7a712c22d04623e5a114ce25045208cc1128fb8845338947d682291fbd3896113823504623eca70dcfbb044a3f82709c1c7235e02ea4bfc78712fd163e2c78aa08a2706942894dfd97222ef41b48b069bf704d4175807128860c2a12cc259005921ee664818510f536b637685189b374c049144d918602082c17a4d8b82fa05fc6fd4cc99c26362a004c26f00111d263a4819f0e9531e673d84451fe5309e72584451db12c9e11682311f3926de7638e4b1d5a3a8c75e8139136d22f645e8e22875f0ebc0164aaf943a0952522c12d1371290e3568b26871b0c5c1c64a41895649748e74a378a6e44da432c865261928c613d9082945b44948724a2782ae03bc41749198d4a2462511d0bf20f60a5c1b38aae85931b2c1644a1da5ce451a50cc4b50a62137a4d3c049134d283e1f68dac941718bc31c8470940718d4316847093ff1114a2f877b078927f602783f91b3527ee21980ed07f60544a529421010600940ff8d4c93f303b41fd949093df05148d645bd8b7a079425a86a88f6b08dc11d87b493d715dc242857892cb199c4b2486d82ca0ccc8c5886c93cf07a410d49e394fa2ad41b38a9093ab0d9454749d382ea3b924e8cf2305d6407a1b9c24706e527260138120938b)) (q (ReplayFast.packedGroup 6 0x1bc8c8819d0c6a181422090488c0b422c39288e71b8911c68288f2120363ff47638f5480df4644037857088cf28344f08973142e273c2e6890a80df064c3029191033a06640e9846700de3b4c220c6ff0ce501be0ac863126f244447dc844108e2176c31e806e8c6305643188487a4de260c90e44678c66119c32f880100de1a6c7698345090d01be42d830326f20ff4353834511ce01bc777485b8c62087411d921c8c63248c7e78a568c0b46440ce815901d615c431a91af099e18c450586050d2a216a318c0eb0c623b240108d469da71a6434592c0890f1bfc473822901323c3c7438ed3208241147f48135090d282e0ce85710c6a03ac0ac937922220ff4505885b90b654b2302c63501d6056430280b51bca519a302c41308e2344c90e86052182216a8d7c193033203da8c8d49d20934a3c9bc502f878229027e0c22704623ed27bacf5b01a2399219fc68f0d4a1a8c19f41ff81fa07fc7cf4949978a148c5db460b92923e42304c60b0c12020a39cc08b1319106620c873929c911ce318866e8833196423994e50bfa10620f1d59f290a078a7b7cfe51d0609bc7e04f5984da08943e34f499bd64e92766c7070e021aa2643c2eb21e10a0e141907090170e7c9ba473987f211ba141c73905050f0e0b28f48850746b440590b3050615c40d7962111ce3d62141d1ad10160a0c0d883c3055215c4b10940711ce44747438f751e9a3b4c0698c86878714b47a2911d1d9a3d248178f6f1d0240845748a9902820da41e14283a35a202c2b8844305063d248178f6f1d02051406981cb235e4d22141c571235a06d41b1880b209246441a68c5f18fa31ac9568282a32303ec69050499eca0a0e14183029ecb2b9c5748ac9255a2b527a2cf4523223d7e7a2834d069e2e4a7acc45d036611a48228f4d20923c3c82084e7141d03ee6808ceb18f630a40b280fa9de3005c60c42838cb20a0c3384eef9886329400b8bf89ceb4aec18141478276051c7774e619cea3d7c7308f651de23e547ac480ba0e2202c0d8838ea3bf005c525480ba0e24ddc40581b50ae21174421480b908615c440581b308864ddc8ef906d1e42139c8324d3981c234e29bbd1ad20e1441620693f8815b036405647cd86d244120f1c26904ce1f340f1537581fa11da9b9cf8f03063b8a9b7cdb7159d4db61a48c589aa748e45cd834d17c52df66a98b7ca6c303b49b3535d93861cfa73ad35d01be034c73a535d9ebe035473042ff81a60bfa389c1470e254d46129836f231d4d3e976869b2135124691c8a788507125c248899d0725085610a8282a64308e40b452e795424b9c57c4b6f8d5a4c8258fcb71163e2ccc00b8b6e9a9b4f546a6866ea683212c4278c3a9b0750e40498d829e071b6436d8c0c91ef19049fb431b9e0623dc779431986360c6299ac4a10936020a852c0d3214944a689493fa906320c4b04532daa6606ac95b5287a50e31ea994c6450b854c8e31886708a3718dc3528d610a3546965bd91a519194c7e42c83a4a5874b0c986531b8abe131cab8530f9d820604710530184be10b442252f99eae39140bd8ee4a5eb02c41d24f539ea62b6a8f1c2e32bc2433a050d1e301be0282977ced31e9a05ec71752e99a2a31d400b8c22a5cf531c57e528d98fa2f4c6158d1b251a2db27b3c37524fa0dd47b35287a50e348296dc0b3094249ca966c6ed27c54aee57492ab950a005c54c4ebd9c9609bc75e4e738caa0b2694792aa854f0a9c1648e72a553196cadf4f678492471432d8f669f27028c7c9529d880a10043374efd9ca609bc77e44778cb211da80ec2330462407294acd0d2a8e3442947c405080219ca220c3fd08814a3618083cca50f005c6145285934e19c2884c65922114a0e8be8254a4fb196c0619308a4f7191401e5275ab862282939d3a70ce149768fa8641216e225a18cc3190105496602581b6a25744a4895872c851b09c414652579246242a479c8f316d5494e30e9284a4a349447c851df9d323c847aa935d1f1d274e4e991dea4a33b940c08e44a46f0acc7ce5099a13209b41388e709c2b3f847fa8ec31fe63fc48bc8e149e870f840064dfb9fc23bfc7618dfb1fd927fe1f089fe917b22f47614f39802e2c721e7c3cf28a93cce5628ac11526005c53f49d393a63d5a776c39707be0f1a3c2c3e122d90b2616487849c133ccc76149b7936e05d47768f431cb6382479c400d90e200343c752298f4e26a28f9c2611f39455e09b81c6a29b03e4482812697a303e4a0148f39a4231ec5e888f31a313b66966923681331bc404c49598cb62562340c1370d0125de0818976932708b44c94dbd830236f2501c135275118d650186349be304d476c467f86ba37c231cc6390cfd14062d285008d131964344460f8c1e48a24cbc0d9132d13462688de51bc6453207bc26101ed3eae0ce90709f531a2cabc4f6793060a023bccee51ece407a145c90707a902fe06a80bf0ef20a2a7c1cfed1dfe0bac7f04d8b8baa45ca31ac6350c5a11ca2ebc5d71b153df600194029ef721c43c487a51f2d02ae8d180aa9ed33d8c73280d5001105b6045816c97e73da47b18ef71f0a3df41188bf29ecf0acc7d540f79dc6406c7fe8f2120a23d547d480f7056647ca61ccf231dca407c74d90531ffe3f6409a82eb22ad2c8e5918f6719160d9461c4f6796462de26b1cd6311e9) (q (ReplayFast.packedGroup 6 0x324c1e08994963b190430b8ce511c233ea30ec3030d5a0d34aee8a0d052a18742da8bbe9617076c38a4a0dabba4a6414a8649179900f61a68f0311ce27845058303002e2c7401e86450c823bbc84a92e894170d345058b1d190a1acc0e88b6494170d3401e93630c8a190414b8bf9279a308a4f0c9e1052a27de14b8b8493c34d8caee86b51615274e3599304938f179450e49b78d6a321207dcc2906ce03ea4bed1f5112a203e43a84ab1a0510ee35a86b3179502868c4914b15c615bc8178aba80333c149809322802b02841bc8019002a10ea050c0a10032203c18191152575203e05080191eca0c0a37fc45324d5119e356843fa4da4cda21dd28f1f5d028600c801508760d840508019002a10fc947854902aa24a221fc0a100320054265928f0a92053c2af8a090ae257b44e943399ce619c2050c0a100320054947854902b60e440d58338814300642af801514124a3c2b885491f223ffc099815b0142407a21dd28f24ce0e4a0a6c43b002e4a1c0a68c188877317c63d92ad18d50ebe7788d02829b4ab46064019a93a0ebc0a6801921662a6200cc3af15d22b2436c80190a3e15c456a8a090cb212ac55591d5106644c440f88a709da56641dd8a5713ae032c984880f15c50ebe35c814d216610ec2338ced029a006400a897d1992133c1d7843f0ae10ebe0a6843b002a119c676897d1992348463e834d010a32941d78d030c62493c6b986b50d66422c5e98d150dfe052a4bec5410a8634844be80a51a4231f41a68ca51252044c681863126664752246ca090ae110ee0a690b308ce348400c89b70abe31f41a685410a8633b450b85710c62340c21d84ab091a153c04191310c1e22648fa8d14936f119c69085410a8633b42af897d98fa0d3450b80b30c62340c04184ab0c1e153c68a86a7a26222648fa446788ce0534859460592c2196435393b90cd9119e00c8571002a150c23389610cb25884336860506a125367688f7302ea3d2a498c6d90dae339a004c9b70011242e9008f6282171a6c085460593c21b6430247cd91421d743ab87cc8427084c9d5414d803215c432c81ab002a053433647ed8c6e55b23e6d1f519f51f16acc908f0f9900668ae80188e0b35fc6ae81811a6d1a9e49794208d1325f47ab45e18bc224c2198d339211e0cc219cc3391f1a050c80c44779c123d8a0e5d373206d006600a801906e2119c1ba836303962ba452b8a99150a1b6ca8044678d720d1c8e88f448397150c0e5801906ea1ae400a846708ee19644b0866d0c260d44942925888ef3b8471f94072bd9119e8ec854309961a9c2af8a0908ce0d44af889d286733fec80c80a11f19072e00a81cb03c70d748e841cb8a8600640d38375002a072c1c9870b2c0a19cc18e928f03c647640768688839700641b886b902be0dd48ec81cb15d22b9c52b8a9914de2a14571871b0db61efc4c286b50b3e1f943f58874839700641b891d90fc6068c00a83811cba150c0d3928f06ea0ce49c8890711a2087c59a82210c26090c339960504c211dc21e84a7083a1fb42638ef503961f14987433980320dc435c83810fc6069c0d1869f06ea005420c86a70fda0ce47db80ed0e0a19ca353c4c725b6157a344c0831a2611dc23345e1929a385c0c18e0289673dcc8c58ed108b7132c81b4441846e3e92114c4cb20e1006600a8019029b1c2c1c84019802a00640ad831d029a269c339414d837605340de4019872200560ac822902b2074c00a831d1a260e1438587030a8243744ce85e10092283413f8def2132242a00ac01906e2005220ccdb11a92368c6b38883194500560ac80150453105c7dc8672802b00640cb819f033605640e9838306ea0de494784190452184c2fe81db1a260054233868929ba02d413342298d3e1ae40ac874d243a581434b86e5045245149cb422988f24a3c28f848b08ce41f45a98083045212cc7a242299c0208a474190071e163f9481c8f6f204e04e406a89c707ca3e8c019876288330de41ba819f03361064220401993ee116c20b86a7031a063c00c92f71415293e7188fed01b61142505d1d927224aa410f88e7139d1a9e22d841700324bdc07781590b7e0d44336865b0d4d27de1aa838a939f3a248068feb1e223f24441c0d51f29216e13882731f6105ee79e8e2102f63b0222dc01902b2074c8a5845b0ce63ee42028613149d116e0e9801902b2116c42d818f26a219cc7dc85fd08ce0d4242dc1590b7e19cc0ed8fb888b7412400c885b031e19cc0ed804f12e6285c4e7845b1341216e0e9801902b216fc1a886728d4f239c82946358d960b7434d870e88b70d9c6fa401980320e2a228cfed1e263a2c8078f951f95026635993fa80df0d9c41b4019832606740cc815900de105c07784010c6a527400c857108a20264243921d24ae0d4204cc45508861a6c37286ff045238043a68099068a239c717904f1e9a3fa47878e872016410406d83e5011202f409c92d488a301bc0c98417293a15c4228845b02b2100431a90b111ce37244738dcb1e090066037841701de100444180190d72199e98d8570803303bc0ac9425086a4d7c00d93970d3e00648a2463581de067413f8983238901be8c8806f209215c435c8a090abd18c6681816518f918164fb8a171216224c4d044418ce617f423381da80df01bc8c885710cce19c2037d1910ae2) (ReplayFast.packedGroup 6 0x2c82312cb1b16822d74682864513a62282223c34d088e25f441b913106ce226457f8a111629111e58d8b09168234142238a1080df0d3459e86450c4a24c45828b4700de2c5a582c34d048e0da441b8c0119760a5c35995b08c4b2f2c5a38b050c4a2c5a5e5c34d06d2541c41b8baa967b1b64648889316792efe592801716ed2dae9868b65888e4cda5adc6cf267119ee4d9808283e70d3436c83691a0a1d04450908d04ea07ccaae86870cf649ac5fd8b7f07820c5c91f4b538d661bfa5a4cb4f1696005c58b46ff869a1bfa564c34d159225f258ecc1d239e3012585ccdd225632c2570d1cf159344c444c9336955b45846384a158b9a2d823e2c34719820594a828b4d180e0a5c3e249b799be005c60546f38db61bca471cc8517fd22c6a8f8d0c90ab540c6694751852e1b841a6888f0ea242fc13a8b628f372f1c2c88b608ea3223c8a788950e3212aca9246f3852e0d341b386a7944653cc3a846258dc212ac0b286248c532f7c2c88b768c4f0dacac246178b3a4972276cc21181230c41bec6a7239d02861a7834d171d00f65d58cc318a20d3c4db4015807a112c00a8919029a2aec564803d15321c7c3148ae30dba0de48f78303150a2b5414b84ab239e028441a883323024c4c379888c8513488cb0f957d2906433caa9414da14600f4314814d1a320a243cd8c29007a33ac66393bd09da0df45b544ed90aa3402144c14d142a18a401e80150512185c4714289829a31ec3148d19007a34040b28c29052e5274181844b19d6340425586dd198e0a241e088351066189c8c0881f111a1bcc276414d8c5200f4458869b0dc605341a388e306fe4afa471c3470cae3d141bc8e350cda12bc63f86708f3715bc9de414d829a005448c437da6a206a41be414d807a0534225c56f08230de48a5414d807a22c437183030d5a18a43968897111e46048a7814d18be153c66c414da29e05342088c6b239e314a208c54f0822203c67e414da17e112c0a6879b17d9112e8a790bf0a9e112a458d1c300791e6e12a8901166118a6481803c8b8342fc8a7844b02ca16862e095408a9f0594458854e829b0534629454f8e56223c8a781650aa2153c31486870e9d12b62d084ad10e9112e5ad82751831104683c8cb8807b00f488a844a881f1044207879a807b00f422586b91ce9112e01e8ad50896238c5748ac9255e54cc52b815f2b5d28c68d48ae091c700f4225801511be0d7407d8e748e1b0dd448f433186d20cc2225c70d2166112a409c69b0e21112e01e8ae915922b9c5378a99052a3d7c35a86d90e362b543a084ab14ae0dd4b108abb0c9e103473a8ac923b2112c571953910250ee61dc961e8e1b00f456488e315aa12ac46f8d610e4a1c340af8ae9049a437c8828aba91c700f45748ac915ce29bc54c82951ebe057c35a86d911c6295cb108abb15aa12ac20685538c4e154a471cae9245a2b22386c03d15ce29bc35a8ac9155648c456a403d807a4454386803d11c6318c5e948e38e1a348467686b51a0612ac61586e10526374496f46258d6a0d3c39588e3111e1894a9d4283849a42cc1aa828304cd282e35a8d9892330dc495b8e6d06aa4c541c7838b0d36073cae681e524260c82386c70d18c600f2144cceb1a022f3c663427b84f636041bd90a704ae0a24892470d807a0dc4556803d06e21c9400a824d262a42cc1aa86a502be3c0c133828321be15c448c95cf0e1a22846758cd9224e447a48cc65b242a2462386d583207642ec50542838abe5084ad68282829305243864a0d882628c2505cd01069e2efa4f0c1ed21251b2696484d50d9100f6851803c90db059443686232175264614a86b10c4f1c7c313497d82ca2f3a47bc4ab2a5d215e06592a8901f023c446433f8d2e0cfa30ec1db10ad05365a48275180500f6407803d18f6268462f8015029a3d1430b96211ab60c0c6298c750d5a19048808c6a829b203c01e88f718fa00541ba814d25e6187247bc03d18fa0534407803d18f62e4c35a865b18fa317c36c801516a6521412a8c750c9223da407c03d1662268463e8015101e25f430b814c92fb31f45f6914711421d5c63d91f518ea0534498c60724f1203e01e8b3118fa317c36c8c7b1726239c99c88a10eae4b7a30bc3471e8a03ee18b8b0b23a100f601e80fb1a4110ee32d9484807b00f46158ced069a185c181880f12623454363843b112a1f2c425897d1ab62f4a4bec30126ca54a481f49318d5a1b8414b834d0e3e16744be480f8d5a2db447382470b6a340a30bc03d18560d3430b888f217e09d45b6865b290a30ac30b889519da1b8414b871f1a2a1674359880e8c2f47d468a93cd2656329221dd337060500f621d803d029a24c430b83751415185e1b1834d06ea278221dc01516a6053201ec617087600f400a814d0c3b196c18b87150722184430995bd039e06540ce818f1321185e21d801525e605360a68302887700f45e58f030cb610eca4283030c3a005c356890d181a2e1430b8b6488773c0c1a6843b163a32145068c0d170a2d9614a8b6497973c0c01e834d002a2d4c18180170d5a30345c282952bba2d943228b1d11b63bba5b2c34d0e56223c83d92211222032c8c782450e9e059460c4b538bfa1b9493146178c8a185c1a68b1d16a65884656912b19b12d4e4708b5323521794b10805719712d4eb0f9621040a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c89e4283ac4219643df8573050613b43f584470dfe1b3c19a83490b2205945ab8a0b167d0cd65968c670ca20cd2276c6d909da0cc433a861f178e185c587461fa55a0d345cf927b16110cc65cb833102ca2f12276c6d90e3613b4358843f0c1a274c25586510c3e0a5459c44ed8db218a427686b50ca24fec5af4283a1660d546c182828dff319467a8c9b26522d5233ac6d917322c04356865108a61cfa312cbbf1671114e29188a3114e212c3ad88d8887f1ac429186d925be4a9c44a8577109611e4ab19148850f428c04280bf0f7e15ccb1082831aa60a1cac485e5087e33e45de8c6916b2338c22992de887f354c21f8be317c24cdc36985230d5a49b221fcd53087e0a5431286d30a461ac437b88810eae1cb44488d108c4b343c69686ff0956059439686751ba110fe6458c8d0da6148c358843e850f1efc2b980850506354cb10828719f22ef464f8c6916b222c43228295048e1d3c0b28ce2850f1efc2b980850506354cb108625050e2f2440b8ba6850f1efc312865925be1ad444a889910961d6c143852311b345242f288d886e7520c6644287994e0dcc64542838cb21c94126913d05060d5413382872a591fae5db8b91160e37f40b287eb0b71111e62e8b51088e337a276c6d909da16444708b5e89db13b46374331972e2f7c586834d066118a63148c8886e70a541a48d0f06e62de2312cc8d1a5a189468840bf941202fa489cfdd1f320acc76040bf8d721efc2b9855f0cb2110cb1086710cda244c8ec8613043a41c47fe8fd7299e089474c826f017d274e36c860d13562384625486d852a21b23cdcfff1fb2407c74d88831e4518363cd8c7087671aec30683b2936f48dc7f043b59e92099a1d4c60d076a0ea24c7ce811e1240144becfe311063efa498d0c922620ccc44c92528d071a0c39f48f799ea0c0460a43d780560f5a341c6d90d0522c635686b51771224e6ce8d26906f26ac64a4831a9060b8caa947e9a45642ca3f3c65106d60a4c97295c8865f0f0419747c584163f123dfc06f002a075c3a8c371234d1bfe5f086b51a591a16abb87e323fd01be00a910300dd1a0e36786db182509467b98e2d02ee3d2a10ac2510429154e36585528cfb390c81b81871dc518ae8d091a48c4f3434a8f8d108c4b059467c8ca917c61b4c25588f72472264230bc16506d21944367859118aa2eea2dac36902ca46c22aac6ad0ded01be037865923b600522a9c3190e2113b64d58c4888a7223c14a8165217e565a223c6cf0b2101be00a93f3002a01bc1c6d5052c360dd41c64429aad232ca1c6c35d01f507ee32094b881f7196c124961f2612520cb1a826480df01bc07d8c8d18e2319c25586d9167231643138bf481f701bc07d8b7b19f2335c688897d02ca20e48c287bf187503ee00a80fb02ca07ec1c68cb516ae33d420683690fd61b3c41841fb82ca0e3465a8b57081a1fac2aa8347069207ec5dd438d8db20e344be9131114e3414acc836716490e365a687c5112503ee00a8ce116c21b643cd88b101f60d1c0fdc1d723a103ee36c9599114242341239107183d01be00a806f01f607ec59d8c7318d2316c4df8c8b239e20d48c08ae1069e075c5cd8bf70f5e12bc32a8c812a1609520fdc1fb071a313c6328b6b225a44bc1a78641187e2e4484a8c60871b538c956916118ad0cbe2148273260507eea718c5d18a22cbc63786d90d5a1cfc45087572476310424e86710caa0cba07dc34d01f607ec0b2838d16b232dc67b840d0d5a185c678845324d6111c64f44538d0619f43428552888f12749919242871b05941a6838d2192111c5648b792b2e12bc14a8be0888f0d348e79131113247d40b290c916e21efc276438d895605941a68cd50da61ab41c691f50e56333430d84af27ba26445da438d8ea230220fdc0fb1a1e338c356834d266e1d4461040fb869a03ec89581fb19662d14356824706d216d20fdc34d0db24ab44498b4a83e7424c94d81fb147903ee71b89b7069a03ec5b58b5e81f71b641a695991142449c846827516d62c72037c01500de03ec6398c6918b6473c898889903ae07cc1a3834f23a22e6a0f9c9bf23ea382c64040fb80de07cc6278b2d1336075c5f486db06d6582445087570a7e382c43e8c61187e47d4508834701f62e420f9c06f03e50cbe12a85cd17d507ce36c81d703e60cbc25591cf2b0a44c41b18899071a111c59991f5068e0e3a223c8ff1c150e361b1836b088e0d1c1c68b7c888f258c8fa8e0b17dd0cbe5f58b2f0b9a476412a41f38db2538c6288b2b17ce0dac7bb88a51142460489391d5187a12748ec82552a2a09e2037c34d00de07cc5ac8cb70ca6091c0eb8c1704ea0d943f384531b7214fc43e8c9e83e707cc1a6832f02ca25f48649131113247d42238275124a382c5b84447931e382c276432f869a30845b182750d7a14fc3f390b92302240468541f399862d3c255816503e61efc60441f3869a1fa48c29131113654bc8fa8c97279a3332037c1d7069a1af429f90b910fa270c03781f3065e24c42238b511632059414b8367259d111e1a68369112632645a98cda865f111c5a88b19160e10341974447869a0da44498c99176e1ad437f41f3869a2d146558c8f048e0da432884530c8a18aa037c6bd0a7e42e41a6806f03e6111c18b89310e2a1794312897d106e20d41b39181111a) (ReplayFast.packedGroup 6 0xf403192df112e225444788992302212c8a7875b239e527448191c30d9a058c29185550aee06262f284792b95058e6838c1d101e24045af4063807a02fc0318cc10956058c62c8295069205946ec8839230a565c5a690cd19a61b4c4c841638f7e3304255871d06f2062466986d30d62148c8c48c07199e0a4c427859f26a5018e01e80bf069e1ad43df92df112a223c425914f00c652740b1854f18ae148c4278be6838b17941dd876704a9018e3df92df112a223c8a7884b0d6a06240318163997e148c4278c0080c7458c6ec403d817e00f40318ba917762ef40b18b91069a44ac5db4163807a02fc0318ba9177a193c49e90b309da2edc0af81d51771018e01e8063017e2ecc5f192211142449c8e78bc680c700f405f87bf00c6058c0e291292442228c450884b0eae4ae40f78bc517821ab49e5914883df48844508757257244a49e68bc0838b02fc3df803d00c6058c4ad8957038a2f8436986ad0a4607bc6a98b9b266e22544478899109642fc3ad91490df615dc2bc828307de08d423f81c3162209d4a2641ef97c21ab4369871906e207bc39493150c322f2414884ab24e2473a0f7c88f229e473c5e441c58f7e058c0e28d53279a2f5c1be8bc8838b25742764163883a2ed449a89390db2058c5d886ad0a464a9c2bb8579090a2204952887e82c707145c780a103de4ae49e68bac80c702fc3df803d05de0b941839221114a2284453880d0eae1d6c0318ba516d60d340b18b8c860f2e9c5f086ad25890b9638c8bb5126a24e45ce8bb10db2191496986ad0a462dbc44a888f254e15dc2bc881f109641ec24184810386452437d9177046a51343aa82e505d6200c25683c509e10bbe3df82ef060e488445288a1114e20343ab875b2572018c5d091bf0c0e4a4c5bf91c513ae2c0c2e68ba280c719140314307974e1914177840912ba021438c869f09da111c6a98b9b16224764397824722662f72177cbb5173a19140e28b8f01424efc0f7c88f14462e020e2c93b09d9018e212932b030a42d201ec0bf007a018c0e28cf919ea07bcab542838aee1bdc23c85e518ed07be65a8cf919ea193c8598ce102be07562068d9a838b02fc01e8063038a075496f888f20f607bc2148c4e83ab4b7c447914f18d232dcb168ce2838b4b7c447907b038a058c0ea81ef8c9e1a0a0ead17706e227346598cb10a361b3c39f8651168a429c1298d81275a44920e2d2df19ee22543e5834f0d6a305c1498301057607b4736416186ea0e440e78f6680c702fc0b08063007a071442a92211142449c8e79294838b02fc3df816100c600f40e292211142449c8e78d0d0d624884451884b0a46213c4509127239e307a0e2c7bf0db2334c4ee89d90d62148c0b1841d198212ac950828282c70dc42294161807a018c69680bf0f7e335c29186b11a22473c9a0883280c700f405f87bf0e321ad41a783350db24fec95392df112a223c3e5884b20f642fc91091770e7e1d0c311865103aa0db429191490df6213c2bc8577060e0c240e283ef17ce0a541778333095a05840b18175084e25a4031875f10c21d4c0f785f086db315c6428c0483ab1ad496f88951096225c4268323197e148c8a486fb109e15e42bb830706120db40e283ef0fde1fec2f881d512d2465a19ac0bf0f7e00f419a86b525be2254447884b229e473c6878523109e308219ac6b525be22544258cd50a46213c604403d880e0cd401e83a318ce4764902859116ae196c1ba89f32b8e185c33643a3807a0cd420380bf25be223c83d83a30c9e47649ae43a3869e1ad44718c4e807b0cd420380bf0db200f421f869f0b6a0d242c883a3077218341ba91c522be128430b861d8092013413f46178c221872306cb6112be2dca1d1c69f0746275a2dac64f155910fe62c8cc1069221b21dcc7bf0db2164401e843f07722d0a21fc3b916e6221440a88a50c5645021dcc3750772111a01ec6b525be4fec447907b244200f46004335880e02fc6a9833519f231a465b829519c60594498962c874714241d1843e888f0dd432d92232c3e55f4a428830887f1af437289d70a123552203c0bf087e101c22389f309d9111e05f843f080e0d3c96f888f20f645dc8ec8b0a880f111c8ec8407244222944509181224e473c6848c1f101e2852229c24d06aa469c9a195ad04cd101e8ec84470db21c6c4ef8cc1199e146c255864908a64f346658c070d6e1f9c6ce8b4d1066429c203886a89db0dc41268355234e2464133838b039e4a3c18e945288a720dc66044478d6a4fec96f888f20f645dc91091d9197910fe05f833519f232dc671840d25be223c8a787e8866b476405f87bf066a34ac66b86dd241e344425591cf143620cc65493cd112630ea19ad2df112e22544479181229e0cd48e78c211a1624044078b62866b1ad438c8cd118120a4c97284ab19850cc62558dd0817f112c05f42878d62213a141c83d10fe27aa05fc659017e1c84a1d923d06c219c4360866d1412585c3cf823f040502fe1438659017e1efcb108283125e56242f284ed06621fac223843f0d9e0cd42c8816525d62d5a21fcc6519ea2d5414a836925f90cc636c843f0662114c5e38b990b6a2c3a229c6d9255a1ab422986752b322c2221fc6d90c2e1ac48a4888110fe449c83d873f0c4210fc435860c8c2f1b6431486b527f631bc2c88b5e89db)) (q (ReplayFast.packedGroup 6 0x51e4d9821e820b389418d86ff020a0144836905f1ffa0fa49ff41059ec239347798f8b1ef2398c79480f90b560fa406a924a80b7000c1c881b3036200267908fd720363ff44418e98800700f42b5856307220dd41c9886923f6000c27d85d309ea0024244823700b61c8439986a903d24f8c10f405ba51e158c2af8535098e4b6c4c186730e9a35c4132400987260d8401e91fb0006132c753803d0ac6157c1c891fb000621a40d981b10ad6174c26584350011000e00183610725000e1728ea7007a21a41c8836306e20dd41c983470ac602ac2af82e50362044c26a84d724e610ac876849b00b619a42aa800281570c0c2f8888f20f617049988c7c800700f425a839307220dc40d981b1028e000c08280ab1ed104162858505020a0a9a055cd7702ee34ea001c391036206cc0a3841d072600f425a84e31b5a146434a825b212618541108e4f087a3da400182bf07c60fa482d400391d6000c3af8e7b0156388a02dd27309360e4c1c88371007a12d42b58563068e0dd4434866d0e9a46a42eb862f0caa09940f68237051e016c28590aa80b70e440d881b307260d1c01e84e3028e393c21e8f6900b60afe7a881771c79016e15f805b265e40441f183e920b1016e02d8a3a857f0afc25e85250ec50b961c9836105c9002672f8e5d1d56002476e42e5807a0b945228391036606c42b1839306ea157c6b884b50166098421b86710ce6500415c86550d1656cc28c90d30442393c72e8eab1dba3da49ff83ed07ce4172172c39306c20e440d8803d0ad6158c1ba83710726157c6b884b509aa135c130841d0ce219cc2e2862f0c8e1954ad9843f05ca146221fc39307220dc40d981b1007a158c1a3837506c621a427186cd0a1610fc181928d250e1f347bb443f9362051c3a28f7f0a9e10fc7fc8e951f9a220c78b47459362393c72f8f1917e6309c2ba80031ff10bbe25a82ee8e8739440b942e99e020bac1748efa8e371af4a0046ff806a00cc7d346f983ce559a10cc5d504311bd674b8ffb1e3e220c7ea46dda00a3f8c7408e2904620a32360c4ad25951ade9459545043d1a0e11c8d428c4b18945bd467581da1d12314c52d123912862508f408c474bbc75f8e4704621ce44c680871c19187e8028f4102fe389a30dc6092351186611287388c1f0bac37a948a8c1b14b426593eb24d214522f8c303266e4a1a213c8e7084e15ea2dac6d1186916ce2c884ad09bd16462638cc489e313c499b8b22884f20f428d8b2320f61ab427843a3a326137c346946681433d146a980a10af24b0c41e8b232c710a3e1d1842711e507be0f7903083874a2c11b920a80070a3c3b187c300064d6c77c4147828e070c730455584761fca213c985084d12ee02084ba8a9f15d41f383e120ad14f614787630f860f841f38e9f0f1a21c476b451b907e20f43ab907b0e5a13c68cf862b234a451c59c44bb84e21f1a242c52d10f50a0e09c8484814302849b68282895b1a2c34885168873449421c44a19dd6395c79d88831e6d114e124845304c9121617589328903010c3d287a90f123df48cb43b9837a06ec097953e86130c241dc4453a61243ec13f444780f203321e7c82928150ed61da8f6c828f05140a342858dda0f3a07ed391050a087c3768952815f0e7407e94210c1e365c7cf80af005910a60498428887f0f8c1f4905488534e4425d812f02e5109629e853b01050f165c48b8122562e0a0a0c3c51d6205047b64407808a010473543c5828a04f476543b99d423daa1dad5931e8d0e8e1818bd3170a005c5c9437d9a6a35ea1b6c06b00d20c821a4c1e124150cd611c90fc866715d45074309861205e40c18ea886133c9c0be8eb2860f3a044be8f0885df14b4265851680a70fb402942e587f242aa15dc25727210a0e0508bb282c73d2c8cc8ed0817f196c12483b4811f15c481d4063811e015a01ed0a3017e00f4031816317522eec1bc8bb7293a2ee48e1869b05064cdc1a6931517210a0e447914f09b258b40af90b31721058e031803d017e1efc0b18bb312062f6c36e83c1178e473c52088350a3e148c8c08bdf0d7a2234371929e82c7018c01e87bf02c6240c14191cf106a20cc8989181103e212c44c949d0576253c35692b9246645245d193cb17a90aee5ec8b87101e24045864283920652745e28bc312921ab4861929117822e7c8d485e52a9245220f7d02b0aea3dc20b1c0bf0f7e018c01e8903175e2eaca4e8bb10d5a48cc5ce816303ab45246c288810c3616ca0b1c5e50bce46a45d64063807a018c0b18ce1293a33d43588379120633cc36891c30d36305447b931518ce0d2444883cd11022d5c04786f882c700f405f806302c607540f7834f0d6a4b7c44a888f0f96212c8a784d9236e58b40af868712060a0c8e1868b116a42cc5f4830126ca499415d85e52a4e3182141d0b318c907be1a786b506f2337c99b91c3112a46243458c0b0f96212c66e829306024d9493282bb0bca549c66d41d5a93a00f20b1ccb506f21ad41a7949d19664cdc44a87cb1096470c8c4868b17fe32c4149830126ca499415d85e52a4e32ba031c03d00c6058c3df949d03aa527490f87bf120631c46868d0906921ac42918c1f109e0c0444383cd2302203c5b041d5a39e20d44199181103e212c48181d50d62148c4a7884f186507566948c37101e24045bb41638f7e) (ReplayFast.packedGroup 6 0x8f4494855f263e3e4ca00824b03d503362b18ea7125212d435e85332802157a03fc6e7096a5114299961080ab01fc0da95d3007a15ac2b180030636033402a86e7063a0c7c34f933522be47a433891cb0ce650649d382650e0e16f202ac03d0ac601fc0da80030ad60c6c06695d32c0201549b58531238a1d34a0c895080ab12d41d180550a3103362af837280ab087c06691c500aa587a066c0cd05d2008c42c865527f90e8e25a868b0dda4dec26f855f07620edc218946f0ce50c6e92d81530636008404080791ece033203fc003070200f42b195cd063621ec88e855f1ae212d421b86710ce6511432a936b0642087c03f946e8637054c19085690d3e268a182c6d50b690ba66bc867305d20fe430a8025088d0bbe01e91ff05de3a9a172c2e52bfe3cb2172c179030a383a00cc2e907ea0b9400c42e98ce619c41fc82e58caa0f52164c0e1295d0afe4fa833c8573536414642a785d23c0478382ed1f790a3e8c5817d1e590a364878e051c32061c75b428b9dca060c81d424382f23ab210fc3b70d8e137a0fbc26125f107a625a84ad280103f67718f5502fa40da02dc05b1fe9025e10e821f00fa272203bcf891d6e3e147328ef70cc63d0a001c00300ee025c0c68390812f428c04b40a1809e074c0e790d306be0fd43394097800601dc1c880a101fa0e2c4a5804f07ee0d7c04b95ad0442063c2af8ffd1d32390c1469050812f013c1fb835f13660d5404b416396922caa07ec07707160d5403b80030722063c01e81630142515437692a90d2a12d47d487e301fa30e20c5d0991fda3ed41398e7a8143058c03b8003007a062c4dc839103a6063c05041478dea4062050c515009e12b425a92cb09be145c1f986ed0142090c0a3880a83174d541c8416380ee000c0c9839082c31b9ca628518828f18248f240f78a5e4f84b0a407786ea000c1b880772722026a050c4b50b661b0204bca09051501de00181a7034606ac3cd4003a146000a02dcff31cf63fc43bd8f3e8007000c03b819d00b641c203bc07707160d1c01e800303a6073c43480970142051c91180f72166098404d8023016a282415341478006073c03b80970142016c0a340a1814247148af840302c1051e3118ec4820b020425340f78006073c03b8097244602840cc838b00b603da050c121004e026e0a38216812f01dc02d803d0006026c2b590cb2b6a06fc2968fcf03a602d49af80971bca378c8a2409b80ee016c050809b037e14b44d640a1807a01dc1c58869013606fc29690b3068e098413f82a68137000c02d8199001101de1ba80030706016c03b9617046e026a03bc07706ea000c1c1805b03a6073c24d809b009a08dc33d920b043d026e0cb819b001101de1ba80030706065c0cd805b0ce6070c004405ba166016c1c5834700ee16fc00181d7007a157c504886901364a3c265816106be02840df80a3025e209c1d281f7054d0286265855f1412506497c405b80ee000c0eb803d0abe28248fd81c110d2066c0cb838306ea090c28f84cb00b635c4050816280b7147c50481c100b602848048e851e1a02767e188831fcd01de00181d7039e07040ce819f033204149478161013a01dc23c8d71007a21a48fd838b068e07a203bc03d0006067c1c58105251e05840e7819903ae157c0ce91fb098e282443485d3013a0d1c05584cb083a07042718671274e1954052826121260ae416482211c023c6470a807722f2062c09f853c813700f400181d723f604141478197032a14b42af809b1ae24be204dca090716488c1a3803d10d219c4319865501360984153d0530ef20c141e28b8a851f157c121c4b50a2e1bb425685151412164426f860d09360fe433941058006075c01e855f033a067c1c580a324460d1c0cc91fb039e0704434809d020a11e46b881e9884e293a082c03d10d20e2c911834703ae02ac2af84b503a6073c0e086710ce618cc32a85e50136029413094952126041426f82b90d16146486982210226393c78c9159213201dc8bc8625163e062c2288d251fb60f9c7ac41139bf626dc76141058382044c03b818a8157239c05540778f46211c44d879d20f615ec278917908a100a60db95ed1412520a001c029000641c2014c39106ea0e4c01e807700520d8404e805b03d214e46b8402987220dd403b8003072600f4014812d06c20276026805b03d235c4a1280ed0946008c33d821e80b719c433986552b6500a61ba81b70a2a016c390802923ba1664252809c813719cc6c3927280ef01dc26580030d1101de1c98361020900a60db85150052116447e8d790856026c28040298a2a06dc33886732b6a19549a384b521ea0094014849500ee2332082c03d23f600f41c880030726016c296812d009604142cc84a5093a474c25a8ea704c2509412180250cd218246a683a2820b0e4401e800307260dc402d852d06ea0d8c753803d068e21a46b8860b0155016e1ba81b70a2a016c2cc91dd11fa35e4a0c8023049e1bb4ad3865527fa099202dc515096a145c3768d790ce21964a0c90f5274e157a001c393007a000c08284fb00b612246f2908b125104160018391036200f42b5837500b60a3c08294bf22750a3e39a868b0d2214646c591d722e504161c8837500b608dc00181b3036200f42b5856307260d1c1b8836310d2138c0558843020a27e40f4c6f90fe6))) (q (q (ReplayFast.packedGroup 6 0x1c3a1d1c68f0d2e1c44167c05d0c6e37b202ec3c50de21a5c35186a50d1e101c0ac853323d203bc16783a321e60e0c24394071b2a01746b58db31b4e375c09c82ed19fd0e8e167840723d210041e2815901de020c34b868f0e1e08fc26583a2880f2b941e2406180d201821e2c3b707260ee618b83b7281a28e21dbcde30d2e1a3c167870f0bd20d148f4858b080218dc35c854304ca18140b443a384961bc434b86a30d4a1a3c6d38d5f1b6644d47d942cf8b4a169c1a28533166a1c2c167824b1a820e9c2d18d8f1b1a16bc5754345a3f2378c8c991e9068a507431b8264868b5094010831724b50b3e6a083a70d2e1a8c34e85a30d1e08f41678eae84970d14125815900060e8c18b86970c5a18dc347870f03b6184c942804b242a0e2c0cf841887470d141db824b0746000a125c24b076e0d12125d0f307721c1435c83b91a5e06ac1a2824b0a661a5c316874b0ccd0ee61a2824b23d210040b4943b0a8618121dbc4cb1bc50ec61688002874b139c3bd437da33e18ac8d943458d2e4bb4001424b9bd20d142bf824a868b1a5c347871106fa054c1a292ed21b50df66a083a71aa10d1631b82c50d4a0d0c34786970e220e041a2433f9a6a0df4699817f1add0b162b9856300dd092e34e853f067d05060a08237278e176a0f4c1e90b6e092a0f4c24b0e46195c1d8824f03d20f5488e41e98006093c32b82c503d216da162c6570e4647f4a9f82a10f3e19c2125c3a50762092c12783c50e42157c21a91aa84970ec4203824f077210d4001841b076e10dc33886730caa092c169922e84971b2c125919d058a4e2a20dc48d080f0ee412780030d96454a1c4c2d307110ffe127911c87ab03b421a952c878b49146be43b9849e0e9488e43b7849e0e4a1dad28f0a910ec6127803d074b093c8d643a38c5a1a941c382df0bd219b20dec62d03790e6e036806b21510dce316866d072248d4338431f855211c218dcf511e3a412c80b8ec71ff10bbe3c08a0285d352643c3847485cb19145b7428fa676280a145cd31042d042e365810a84df143ca034259a66a472a0dec4fd0379094649690d8849f0d74001424b9f024672121c6a1021a027a10fcfc11c35080e1378fba83d31c949b0824d0859079626b9254837b4a7475141b98046006c010824f0835069e4a6828f04863ada0d0c693214207920b4c4351089050611d8168819b01e403e93b080a74bd42af40198032157a01ec2e504a100a636e9020803355c426a9572800700f400c802900a6074c001831d015f24742b4896d07f20e6a055d28f0142145203bc25902e200b2029c0030052055c19094c100a600648384053a14600a40eb800302ae0c8412095f10abd00a6014803d0a66014a014c0cd007a00a4097852d00321a24a9f81a3234d00a602980af0d0a01dc01480ab015e069c001805302b60c84110823920a23b8c7908f8f1ffa3f5c09a80f185e62702014c0190052000a057c0af019b000c029815b26d60c8411e8a12815f014c26580ab29b2000c029936b0ce502ae00c868880ef000c00c81b7037a435c1c081cb0006014c0ad8019037a0c8411e838106e206dc264807704c6534c31d87ec80ef000c00c81b721ae0a34029803d09fe000c00c81b721ae138ca6c8e5f051601da02ad44507fe25b2029c0030032014c02a90d724a10156029803d0032015437382ee80ab014c753805300aa00f400c80030a5a496c0a981b90a2a00841908375048223f433940558032000c0dd81b707021212029c019000600f402985990b2e03b4a6c84352842520c0dd81b7070204b44178569007a00640db812d019a000a029c0ab003200f4029948300aa06840f4405580a6520c01e80ab00aa014ca4180ab015e10d449440af80a6520c01e80ab003207a4001803d025a0c84120867280a71d440298019000600f437380ab015e24740258428815f0c7c0dd81b7070204bca228055015e25b2029c03d003202ac001836d00a603c4859835529b2072a078c0f1214635c2029c03d00060064055836d00a603c41aa81ca81e34dec1dc842907024472029c919000600f400c80f110d20ee41c08e5f214600f400c8003077212d418180ab09c6157c7a2928703d2087c0a0812d03464e7c974832106120ed420385610442014a078d0710c1653646b881b706c204b406640ab8032000c2968029a1ae00a202ac4b50e35006600c80550352064c00190d7007a158c18e831f0d7228ac078401980aa064c00190d7003202ac1b0828c8157006402a81a90356064c00190d702be00f42b5856d051a0d1c1aa845327221a0c23b87b921322c8c31281630d5a1cb45b5888f16c6453c26c401984060d1c001960100aa4d9c912803d0ac60d542b681a903564e44341827f015612d400c851f26d613ec3368673241218bc23c94d912a615dc82886ab0a35006610180032c0201549b3803d0ac60d5486b8907096a15ac8c994010d161a3400c8512840701540d58193071d07ae39b820280ab00f42b5800300aa06640e9824b03d601fe515807f0a1226720f5c00303d60152125c003007a074c0cc84b504961b9c299856913fa1462125c00303d70e1c0ab80cdab9a0c8202ad0a3007a015429680cd03d503c62b48941288a157c218843701e245c20f5c03d00aa143427e8507035e14b4096812f0096158c001939f0642) (ReplayFast.packedGroup 6 0x212448c858e81ef094c6c096230cb60a0492d939f01ed02b62498ac30c9e101a046c48700021604046841d086a3e448378e45028a02b2046c4870002160448c808d00aa03ec2498f330c9e0444229811f002e44bc53e411f890a0f145458b6714ea3ddc14b86b524e904468978a9081f7114c55a8645151e2a8c53c803914c20dd407d4055a5e20152046c919090e1c740008111092606e404683b90891023624984a3094a1af41b990b9133a0d8c38a84770726181c450834702ce1d5c046847109aa1132088c479156a2b4c25284a30836475441a880d08420e9c23a889d133a047c088442b8b3e091c4334055a3f615a4314848f00a906e621f912f0855014e02981b887ab014c1ea455180a619d2121c0530485079602981e48217014c08541e980a607a205fc053017d0b3602982cc8a9f014c845453d80a63c1212dc05304b514ee02990028a73014c516409f80a6027a28dc0530c71146602990a68a27014c4c4450980a654b2282c0532af9140602990de89fb014ca6b44fb80a6206227ac0530d7d117e029845e821f014c08742d580a60b52279c0530e110426029810889e3014c92444df80a64e22216c05308591366029889e89a7014c28244ad80a6439224ac0530c7d124602986a889131b9c2a9415d86321c540ae8350890f00042b987bf0006114e21491b50626486a214c12d023e0c544dc432f865e0f1e189831523690cbe1a983928003155c0004289872e0f1a000c429226e000205dca7d002e2ac2000c0011232114c2cc8475065e163a000d1371232000426a8453091202ec5598add15a22a8425591cd2262229c2cc8a8d0db20d9cb048565158502ee2cc800108a61354269891909121a7c85c844d13861594144847711421d5c24880bb090d12465548a9714da19141a58e0b08e10a261b18289091a298c53d8a4b06961d02144c053051102ee20584771142449c2a691d50cf21a1c54a80bb2b8512361b3893e8913113420d4487954e51c455244858d9e1b6c545432b8eae449c19592d3087d11d65698afd156a2b7c9198afa88a315cc2b187be889b0d749a740018b6e16642b18453000211345598add08162b7456884ab0a9a44c44538afd15f215949868ac2889b114c0008919065f1594197844d0d5a10ac98688a10eae48ec21fc43f155111361dc8adb08932b3c56084ab078a5612215cab9156e48cc552432f95f62ad456f923315a50cae5588adb23aa2b3a000c6bd0d3e000425a86e7288a47ec21585688003000435e90b9237e0cac57e8d2315662b745778ad1154212ac20586430a9a20d4b1e915f14bd0cae00085650d7a42e48df920f011a0d1c8e8841b28b219c4b0b86470ce611440f685e52a26229205dca95069629aa046d1bf02ce1af485c8475011a11c4447914f20f611dc4f1892b23aa102c2a88ab7159a2a541959542811b1af485c831712960d8c99f84768003014c34f86bd000212d4373944527ca47ea000c6f10d7a42e400091bf241e121457e92051a462acc56e8aef15ea2b4420586430c9212ac2a68835106644c440a918110c6207c45391410aca2b0c1e0844d111a0cbc520844909e6035c04680bb0bd60fc42d84485a37e12141a38371071d12162b281670d7a42e423a872f111e41ec8bb8acd15b251c455f44779166450455f4475956a2b7c57890d515a511c68fa872b0d6a29c2229c573226e1efa03bc25700ed11461c783630bf5057608f815c888f318c001443f956a4ab4553417186e254cc1a981710e8510f62b9800325f61efa215c05302a64a2476644298ace1662213cecf2a21106e57e8ab515a62b7c24887cf14f110662b987be880f2b7455989ab15a10f1654f836715150ee6367948c876f1a4c40940af815e47ea1d1c3230c550e6e903848684cb0a4c132437383b22172078c22501e10d160bb8772867f02947ba41bd827206f2042c53b01090c3606f87a0860b1b3c18242158cc20852167c0411c550afe1b88c8284cb0dac6c8424b81a6384a098c6bd0261001600291f6837b089c18641118d7a2712042c4ad11dd0176154871280a7378ca1d8053010a1a8c34b82650b1a017403693791a3e064c0de824f0006067ca998dbf1b9201941948d74810b50ec02980850222092a132c05317fa01741cd804f009a012c2d28ddd1ad6363471c8dd2849701741cd804f00961a5c35185a30b4a347c7ef85f313da27944f485e71bcd04460de805300360444a12824a837b014c02e85a30b4a23c447688e511d206f435692b90da2179c28f926c8497014c034806700d601b431b86a5049e0cfc15f88d0837b2ff402e839b009e012c2d185a511ae23b447288e90bce35a2088c05d00a60e6c33540539bd2044402981bd0c6e067ca0f838a837b04440298637283e0e4a088c05300ba18b490486711b2641a431b835d04ca10d40664053a876092c8c98dcf010a017431686a30d4a4a740de81930222482402e90a9047e014a125d20900ba464c20290a9047e1a9404281bd1b9e1a8c1b981ab0222014e04286370b52014c1324085a3d216046f4405d878a0edc167938500ba092c34b862d0b46169447288e9077223c435986410e92232c04286df07160d8c97f42cf876e0d1402e84cb04961a942d183b92136410c6ac405da3d20f141d18159059e03bc200808300ba1a5c31b868f0bb2)) (q (ReplayFast.packedGroup 6 0x37ec260942e80bb127c77f8043099e4d5402e8ff8814b029424f8eff0aaa3fb41c18fe702fe15847fe455581f2057c3078c871ff21e2c267877f1d8622f49b8454585fa0884040849f1dfe3fc4157900107d6155400182a90ade3cfc2a2817f1fce0e0c7f68e111ffa132c25e456f805e127c77f813905fa010c0c781911cf63e0c068944c8aab0fac017849f1dfe04e417e822100863ff42b08f3f031e064473d8f830aaa0344a17944d01e63b0c15493ea8ac3127c77f80f90aaa156e0cf8ffe8aab0bf477f8fed1f06183ca1785539ff2132c76142af80fa020407789831f6a127c77f82af01f203d479f8ec3031e06449aa8e7b1fda0aa400742af893e3bfc03e808101de260c7da82ed047e3e740ef802f0272088402181250f221e2c3db87df0446264c185826b1d860aa4157935502423f9c79f8021070602247f6875304e60e5c73d88fd1fe515162448dab117a14de0298ffc89830aa4001449f83323ffa247c403130512267fe84c109123bfc025851f091e0152244cffd09123fd42c08ffe8913127c7fc83ed0a6e39ec2448ffd0ae601540278ff309ce201ca0b449f893e3ff229bc4891ffa012424f805489833fe424fc57f1ffd0e8601283a11d911266040822107a60e54720448f8b063ffa244cfff0b063ff2243d4831cf511de22a929288eb1e9c3bf937088e30fac800445387da0f841f38ff91fe63fc423484f92525014ea12805302d1113607a84cd05664b8207bc10101264adc0b940b98482434a02cc5370dce01648e3869116ea1c5433984a3094a267202cc5631456184430985fd0a6e016407b859920ea46d2000c49d2bf2184c30880010a6e28dc2b183c500b10006a4e80b92bf2184430985e5093a50142ad84190002282422680b30a89000624e8a09089a0164000444d91d2235447a805711ad02e6a4e849d0aae14fc2c9939310024c1c43e9405089a013451584190172232c47488d511ea047c2e688d6889b14fc0ec887c88932a3457e8ad11586173457a40018002166a1e7c3cf0a510b3e07c82f302490736043804101b200bc16781cc849709c4125443f85e6371ca314421880a17b4041441b9ce20bb4729440980aa165a203c28f10e10f16025920c878715b400a43b990d20052148c29109221c944c289f717250e8e2b1856d07460f0c98883b887870e8c057856306464aaa1dcc00315d10e8e1d185630ada0ee45748c2b1a063484191863125b10ee600b856b0ac6300c00b856306464c346148c1925560d343ae43a38ac615b419186ad250e1ac42b19311000629ba1b9c3730ae61efc553439f80aa16521b9caa70006428c64e855f06e630fc1a6835d005240d21b9c447154d0d5e1278028865f1b9c35e84b509210cae00b8a6285cb0f042918a4082bb44c43ad88231bb215e42bb8d3909dd047e526811114c2047c0a0ca550222298452693cf27f6294c0a0834b1492292c00b881114b905060888a61279e29346428a4a823f297c35c8140822329540888a5710d2294ca4e8a5d0a46292c3708379082246242b78a5b205e2942088c11f0222294a0a0d1df14b9047e08f93f314c1047e36c8a4d0e3e0d5c9e78a4b02ba0a5c00b8a5d023e159452a8a5109565824451881f10ea54e42ce8a5b252e296208fc1d7149a292c00b8a5d117e047c29f85968223293445f856310d229840eb8a4b002e297429b811f0b2d003e1758139285a09cc3eb87890f62003c8784105853e0442014c319033e000c0c9819d08a24c440e992b505ca050408286590abe36ec197850900510416a9181051e96408c7428fe70c323f0a172c6570ade16dcadc866c8283000c18c819f2a460504988834d07460cac0c984510abe189c0b28f4c8283000c18c819f2a464ad4988832b03264b8c0ce81c108a205043128c7b191a0df4328909708f21adc2af89228283000c18c819f2a460cac0c992e308a205041b9830311ce310c1728c7c8283000c18c819f065606740c984510ad64c442af952325c60cbc0a08923166e2cb459d92ad165d050632c92b51a861adc76c907708aa05021b9c003256a0c640e99311033e548c195819325c606740e084510abe0dcc082892286e7058c59b8b2910ca2cea197d61705a603f2082cd43020a1ada12dc319033e000c0c992e3033a1144988804d04fe157c491890911fe096c49040298abe00a2195c0030632067c18b838a863311440f442b987722b4c3698afa84b70d341e141f98afe01520dcc15d14c22754551415d891a29ec1b48a4a823f14fc02a411183f20b6a07dc1230bca1f5207bc493233502ee05d8a90815f4c4400140558ab20152046c2b9034d01560008581082202340578add015e023400085730f7e000c02a849f0932122407b40558ae61efc057808d0002160402a80f7888e4a52057c0fb0002023424380af0b02129424e80ad15522b6c54186ad002e130454b8a5506e20cbc07b40af890e02ba07dc0fb00021274249808d0ae61efc5638adf15721b64327832b22d103ee000849d0926023423c86bd217203ec0888419158e2aa455c90bd15b1044656f8ce319862f246508d0b0812284432583c11e4903ee25184a50d3e12740ae85530632501c34d86990e2a0b7c16e87170cd2181c1cf825a815f023456f40ad8ad247ec12080ae811b121c0468afd0002155c25284a3015a) (q (ReplayFast.packedGroup 6 0x11c7b1890b0286536c49b4047814a388c044802f004a107400280450442014473d80d1008e3d8c24f8eff027203e402e8d45232e1e3c3b68c8701523fb40bf807280bb127c77f813901a201f403c808100ba3fd41f783e707da40047f88ff913063ed417694a108864a4c27c8ffe80bb01747f884311ff901761578470808f39ec0288e23004a10740028045044201f40a18345281e265c221847d1fea26cc87a8ff107d60fa48008ff91b5e3ffa012c005008a01e40408489008e014473d8095004a129c22a8ffe804b3d8c069814302be088403c80811fea0174066802508864d243ba9197006200d47fe8ec3034713547f840cd9ec6388c48581cc804b3d8c05a802507a6138c06680dd9dfe14347ff40cd81a6050c07c940309021e3c82384cd23e63f9a04ac0471cf601440028045044201f403c8081091236ac24f8eff027203e40668e23016a009404a80dd1fea45e402e81a307a6138c093878f295e13347f88f9d047e07fa0d1cff522f2011424f8eff027239ec17e844329420bb47c18fb5070641da06ec84508ae1422066c045019a003c7fa40cd81a200bc022849f1dfe04e4110805d0eaa1e241f2405d87ce0172023c005008a0884244948308b2388c7fa802f01ba011c7b1849f03363bfc7f68043027203e4643878f295e45ac02ecff107da3ff42638ff8808f001424484591fea520c71182211ffe06bc77f8453295100160408ff300ba068c79f80051ec6011424f8eff01f210cc3c78777008e388c7fe84891b5626940298e7b28be3fd2023cffd03463cfc01780451fe600147b1849f1dfe03e4219878f0272017403c80810912011c06e80d1094e39ec22e8ffe808f011c110916b07c60332219c49f1dfe0f96643855b1fd900160d18ff3008e01141108143000a388c900802f01b20f943c28ff487cb020403c8221008a3fcc02e81a31e7e001471192011ffa0f9473d8489299e3ffa1f2c0d9005e050c21983e51fe910ce1f081cc87cb011c24484a708864d243ba91971aae03361ef8ff9098e3fc2002cffd008a050c0e0805d1fe6088404084891b56014ca41855f1fea39ec06683e118f20012066c05d1fe6011c0228221010212246d5805329064c447fa8e5f000603341f08f151d85068e7fe81a300ba3fcc03c936707ca0eac7b143e59c463bfc02282fd01b23ffc0d58f8307ca139c7fc84cb1d863824a1743e5808a3bfc09c82fd04423fb47c1868121061e4400187df26ad068e24f804505fa068c8dc8f6282d310cc7f8405d80ba3ff2039c3831fcd01767f98047008a08840398e23005e05a47b1849f1dfe04e402e8ff501ba0f848b5875507561e3c3b88f3f28be03e473d8c8703363fb202ec04502d23d8c24f8eff027201cc711841d1fe610c47f8805d01a2029473d43ab83263ffa0b4c0731c4610747f980450442050c06c81691fea10c46cf8ff082d33fcc02383e1132e4e6479f877102d2521c0efc2bf1cf505a615f8c7880e710747f98045086a10dc7fa8ff102d201cc7b141699fe6011424f8eff027201740529178827b31e4052c19d1ffd01ce0a180e100bb08846cf404580fa01e40408fe121ba08f41208fb51f3a40040ef805d1ec601cc05281691fea0f947f98045083a3ff421b8ff11e9e0e5c1d587ff0fee1edc40193a128ae09ac221941918f101167fa8241014a08f47ce8079010201f486e8fb51ffa088403c93671e7e01140a2813d0aa501160708033008a1d543b8945f090d0f967f0805d1ec605a47fa80e1048201cc052823d1f3a00cc03c808100fa43747da804504420f943af87ad1ffa15549b38f3f0ac213543b54561a0023e74a758ff08aab3f8411e824100e63ff48008555086e55ba2aacfe1048201cc052823d1f3a00cc03c808100fa43747da804500ba3d8c0b48ff501c208841f2875f0f5a511c154800322d90f9609b8145027a3bfc7fc94811d8505a6039808109120f940b48ffc87cb3f8432c8a20814b400424483ef07d63fd47f891e513f101ce7f0805d1ec608f47ce803300f2020403e90dd1f6a011412090011c4601cc0528fff036206ac0d98eff1e7e39ec2aa83ef07e20fac1f28ff51ff23fc47f984f908ed155606c822100f2020424487552952265c3b88ff5083a521c22184a6841f388c7b18e0912160614a348fe6814b3d8c0a2813d014a3fe2039c05d1ec6388c11e8f9d006601e4040807d21ba3ed40ef824104423fb40398e7b041e3bfc2a2c1af1ffd02960528ec2841f088403c808100fa4374120823d1f3a3ed40ef803300ba3d8c7118fed00e639ec06c9001026e083c7fc944b0f1e0b3c29bcf3f057f06a47ff420f826e388c06c8241200201e4040807d21ba3ed411e8221041e3b0c7048475038d083e7ce8033008a133c7f883eb0ebe1eb4a7540a589963ff2039c0d91f6a0114800808704e6518c3ba87b3276a083c17985c71bde3bfc0398ff9028a583a02ec49f1dfe08f47ce8079010201f486e8fb5070e43441898fe705e6000c53182b71d86435c79f82bf213d003e6d584890102003c29b8e22801f151424f8eff0272088403e808101de0174800823f13063e747da82ed001e3cfc07c81250f221f7c4c98ec309aa3ff2007c2fd093e3bfc0c781911cf63fb4089800f05524d5202ec02f05fa088424f8eff014a3cfc0c781911cf63e0c068805d1d86) (ReplayFast.packedGroup 6 0x1c7fc84cb1d86060c054400780263cfc0128f631ffa001c7f0820f29b23fd409b80d3091215d41f6814d09c60f3a003c0251ec604dc00182a91ffa004c79f80d300821224003803309963fe40228ff529b2388c0c28fe705ae2c9c636943d0345011609b857507da05342718825025500ce0098f3f000e000c1548ec3051e50c2003c2fd0246001c7c14013804a3d8c00981790151004e03e8eff004a3d8c09b80d300261e5ca6a4013804a01f477f8f63026e034c0e3807300fa3bfc07c808b02d6091c0b680dd055200947b1813701820d8c04480d300821e943d387a90f561dc43c487ad0fb602f45e880450ca61b84255829701fe1b843298fe10fa60b4c00980331f3903fe0128f63026e09ac0028da91b4a0b047da910f042e08dc3dd81dd1f3a2c9c43a81f50d5e0c4206ec02500fa057c05b81b70182122406e80ff08860de42b840ff804a3d8c03e8eff000604dc85240dd8006009403e8eff1ec604dc06980cd89c6453203ec07d01830224039826b02be02dc01280051b563fb40da82731f6a033406040d185961242066c0ff12ee56ec10e8d17065e4e7a060c025072102260af80251ec6034c7618eab011202963bf87a71f2d02267618025271a3d8a009c4e30886081c104916b00260f741de839507a63fca039c15f004a3d8c06986eb0ee21e9403980251ec61bac3b887a5014a3f848238fe7049e00947b186eb0ee21e940448eff026e4eca052c0251ec61bac0448eff026e1dc43d280d3038e00947b1800302f20b447f3408980fa02240128f630dd61dc43d2815f01a602dc0dd80a51fc2050c82381c70153093c7f340a584de03fc6d589772b76141c24884d71ff902260128f630dd61dc43d2815f01a601ca03ec1b11ffd01ce7618eab1f2d017e8ab8efe80b7057c0128f6300063e840bc82d71fcd011609b934a804b127c77f8fff032606740cf8f3f1cf63fb407c80451f6a09fc13982f3004a1dd43c687b3190e50c41118fe11d863e7416980478006047a012c49f1dfe3ffc0ce81931e7e067c7f68025008a3ed40238ff902b239ec139827f09c6022c00284891bf23b7c06080cf22f2388c6898ff51fe610044c583c1293e478448a404785e639ec13984e30276139c1678ff30f221e3c3db87771bf2017c8bc82111fea171ca784045804a138c24f8eff1ffe064c79f80f9033e067473d8043000a0134022805b0056077410a81e112ca3e741ed80331fe6139c7fc804706bd016e026800506be01141358025093e3bfc7ff81931e7e067473d819f0086016c7fc84e71fe60fd41fc83f31fea40047f89179006a37e43ba94e11fc20cd4984405b9ffe067400281931e7e39ec20083fd07ee3fd47f88ff3072e526c4ff4047811610041fe8ff51fe2517c1cb924c808b01147fc8159009a3ffc0ce8e7b03263cfc002821d0b8e074c1af8d1308020ff47f98ff51fe20e5c4ff40459ffe064c79f849f1dfe03e40cf8fed008a1e3c6438fe1264208dc93b4045804a138c24f8eff09ce3fcc02290011ffe0674002805b07ea3fd48bc804680b701341af404587f208642ea83d6804b3ffc0c98f3f033a39ec045849f1dfe03e40cf8fed004a3fe42d5878f0eee01147fa917928be518c6fc80bd1fe63ed413584431b163ffc0c98f3f093e3bfc07c80251ff216ac3c78777033a39ec0228ff522f2067c7f6808b28c63ed46fc826b2002011ea2582371f39011624f8eff1ffe064c79f80f9004a3fe42d5878f100a067473d808b0086001402283dd08060fec1fa8ff11fe600d41cb82890026171c6f781dd043501167ff80ef093e3bfc0c98f3f01f200947fc813b033e3fb40ce8e7b000a073c1af8e331f6a09fc13982f3121222fc0b287f0804b127c77f8fff0326067c7f6819d1cf600140ac8045008e03bc01240479ffe064c0ce8045000a011c027835e808f3ffc0ce8ff522f2127c77f81931cf63fcc02d813d07c200342678ec2808b10041fe83f700b5009671980831f6a09fc13988fa801f0784a094005800a3cfc003804505fa0e4400283ab1e7d001e0d58ffe800b00940228489008e001c7b1849f1dfe04e407c8073002a138c0938793105a00147fc8a0f0a523fd41f48168800b001c7b1849f1dfe03e40228139091201cc00a84e3024e1e2c3bf8047004a00140358dab09fe01f41c18fe7137a3b0c28986930206003c26784cb09b20a7c21c4073800e3d8c24f8eff01f202240398ffe80fb011417e82211b560e2c130854f022501ce24f8eff008a04e427181270f221edc00282fd044201f403c8081033a067c27c8e7b1fda01cc25e823f13063e747da8273041902260038f63093e3bfc07c804505fa08840448ff91ffe067c1c58f8300e6148c1278a80812b3ff421a8ff48113001c7b1849f1dfe03e42448045044202049bc86f10ab601ce77f813905fa3fb47c19489190d001e0238025000e017621a8ffc800f01cc73d80d3008e00947fa805d1fea107411085751ffa3fe421b8ff107ce132c0038ec280bb01cc73d8051008a050c023802502be00141108489002a138c0448ffd1f4210dc02e84cb10563fe47f785288113138c0698d6d01b901ce02281c1008e009400282fd1b560224039941908d614f41c94089885e3ff2039c04505fa36ac278827d0721017621a84371fea0b247f84047804a10740af80451c46))))) (q (q (q (ReplayFast.packedGroup 6 0x29c47a815f0dfa2372060c0a711ea02dc024804b036e54840af837106ea233c0a0888b119502de05b85630aca235c46a88dd0956029c47a864f0db21c64027804d1196030447485df13ae19542f185e50bf223b434d88e50d5a4c342ce86410ed24fdc46383471409030646580a711ea173445f912f2c36234a05bc0b71456030405385708183029c47a80a911d245dc450892f11a638ec46e40b78e4e029c47a80a911d245dc4508757146624bc46a88ed11461f44034806700d601b46b188cb11ba44ac89683470c8209ec47290950282099446140a9814e23d402789d70caa23b451786ad11ae4fec46e40a786f2197447488cb012a0504105865723de532c8bf88d711da01a4026806d11be15242918fd2812b195c32e804900d60ddc93040918dbe2142044d31d080a44fc11d86ed0cbe555425a81f1029e020c06284b503e2053c98e86ed0cbe5554202913f0476125c041407d9db20a9a039c6cb237a1242030c58303f1017e0018a7480bb09e49b28a72808b20d4452909c80831934215403392fe045a009c0131cfe012c7298067003a006c01980b500ba011474280611cca04dc0c18e4b1d32496c02f804080c3004c73f804d1ce2012c7298385000a3a2c13f909911f5011602e80131cfe0e1c0228e6480bb004c73f80611d0a0e1c02e8e6480c301a403580131cfe013c747804d1ce2012c729801d003e0d1c0308121118e392c15b82ad1cd2410c88588f10696233c1b688cb22720bcc4748e8b0b92460c1b7811e80c3004c73f804d1ce2012c72982a911960bcc7458385000a399406f81370082392c07a811480830aa40098e7f009e3a3c0268e7105a601046ef8e6880bf10d47ae4045809a39c40098e7f0096394c00e946d1c9604d4034806d00d6019c00280f102ea3a2c72d833711a100ce0198e651bee01a400e80450242392c0c088c700ba3a1415b8e6920861cdc478834b2bce233a02ec0131cfe0134738804b1ca60e04745830d000901166fb8033067e39940098e7f0096394c154804505a2392c07a8181022901160098e7f0552012c72980331cca04dc6fb833f009a39c47428185000a089413482d31c96029c3e040339bee004c73f801d0066392c92d82d305a209a2019c0131cfe01341c383851d0a001413f8187213222fa009c01300660134025841b1ce2089c7298139125a0c2a020c3df07c63a342678e94802701a400e82a9002639a402082611d0a0ac445b40418552007c0098e6900660134025841b1ce2089c7298139009e3a3c0288df7005e01147258df10f1e001406d86c31b9a0f7c74e94791d19004e1548012806701a400e8033055222dc03484e30082012c729804f1d1e139c74a8e9b0b0a262c378804d083625cc23c88af00660aa427484eb02720bf46a58d4f00a20acc15882b5055639a474288752086210430182610afa25ec0028f5b077e43da020c0410f06013c7478e9107c200cc0258e531d36013473882270272017472582b3056239a474282611bee4e549b48e650326396a02ec033008b0aa403040338096394c0278e8f1d36139c74a84e3009a39c4034806d006601043ee81bd0de215242bf8e988083013c7478e9107c20134025841b115e394c74d84e71d2a39c4113813900a236248b58e650b0e25cc23f848312d644244b34033809a012c729804f1d1e3a6c2738e9509c639c4034858513161bc40de87d90efe280c72584cb1d31004e034801d128d001e23a8f96800b001c73d8537000e39ec0228ff5004a3d8c0198e2301b201048d180051ff2004c77f8137091203e40bb8937083a11647f9805b920a513a022c0330082468c0028ff900263bfc0038e7b004a3d8c0228f3f188e0ccc27184e71ffe50fc7f94033800a3fe40128f6300b63fd42ba803280b7001c73d805b000a3fe40098eff09ce3fcc244805d08b100ce244803300b7001c73d9483000a3fe40128f6300263bfc0228f3f06660252022c00703bd01060038e7b008202443d380051ff200947b180131dfe04dc7fe94251fea0384a5640418f4e00947b180071cf6388c06c8041057e242a020c0251ec6004c02f4005804a3d8c0098eff026e001c73d8fff035201143d380051c46242c8774005800e39ec0128f6300823fd47ff81b300263bfc0d48f3f01f204dc022878b024a3e0c0ad8fed059e3ed43d3845301c2010c00280e51f8e438c1fe90011fe200d43af822f1f3a016c0e340459ffa132c3bf80071cf600947b18fff03523cfc9c68ec2808300947b180131dfe001c73d8005134e05540ad8ec31fc203d40208fed1f0601c43c8878b0f121f7c3bf87a513261ef44d48f9d1fce09847114041800e39ec0d98ffe8027001c2a28e7a800f004c79f8041004a3d8c7fe84cb1d86001c069804509c63ffc0d28f7b1dfd011602080131e7e01140838efe808b01040128f631ffa132c76180f5000e034c05292468083004c79f8fff035600941c7804109c6004c79f8fff034a3bfc0d580251ec63fe40a2800701a6071c84187a51f061e24a3488711d8501060098f3f004a3d8c7fe80411fea536471180871ff2051400382ff00263cfc7ff81ab1fda001c05b80050912110c2b8866502224624139821d1f6901060128f631ff2001c06984890aea0fb44f7803389c60052003c0131e7e001c77f81a51ffd001e0128f631ffa) (ReplayFast.packedGroup 6 0x540ec83030dce1a7c35e84b5101225b42b480ad21724bc430889612155076620892ba83ab081410591e115c50746124826704c602cc0fe8048839b28c455541c78ace0f0a0ded0a3158506eeae28a8882db428c573415d8d5a06ec8a485e503661b4c29186fb15be1ca444a88990662207c0b6815c83771ab444091270eae2b7c963886a836719143208ab523522bc20d1c16f0346005436986570cda17942918466834705bc0d186b50d66017c2578aec83471cb454582970dc20cc456d416f952a05bc56990a315a2068c0dd8acf1502195c33685e5036629ac9b2830111021d5c3e492d323ea40fc1b989e1159506ce32b866d0bca19c45678a810daa1ab41ae84af159606cc8fa83932a3622520ddc16f15a6195c1a3866d0ce206cc1bc838e8367040c1bc838a834705bca4e8ad282df068c54a8ad103664dbc50491d9156e2b3432786d70e7e22843ab81bb02de29aa0ddcad103a24ae456541b395a20dcc0dd811f036619149b782490cb62b2c359915f23b21a7c56685510dae19241338a25068e0d74171929906c6587a0ddc1b315961acc54a83691b6e2b3c8ec916f159906ce3228a950366181c9b741b3836606d68e2811e8367170c0a58a6a82df217c540407782de01da0d1cdb70d722b3a0c3c6b900bd05de95b800282eb25640364047808e047a0b6c2e709dd011e023816d26222ce20b6c17702ea2cc40b686ad02e22cb42918579038207a42088b3b27f62cba0bbc175166205b4356804702e22cb4420883f10961d5c8a492b90bca052c59941758ae605c4037811e82e305c48518b3882e305c44348b3a82e305dc5808187166605c4450875702e9061e0bb8b0102da2cbc2718641257244b444a888f109641ec8bb954b0bca4d94589417782da1b3c3568b2f1daa12a40bb8b330c824ae4896888f165641ec2b59177030309540bcc08927cd05de597817122264254594417182da4c348bb8b2b2b1a09520b6cb2f166e05c45968181167205e4447907b229e05b459d909d02ed060639093ef065e47ec08f82c3000505e60b88b2d166e4ae49088b3282ef45dc9418b2a82e32cdc0b8811f00062cdc0b68b3b0db205dc447914f20f61cfc310886b165d05de95c81d1166505d696f811e82db1b8c0b6907f165505c635c8b3882db2cbc8ae8b951666428c59c86410d6615b48808b2c82d7097c9c94169881e15320aac66d080619c20a7c65923d9050e28e923d154102261e8808880e71ab40ea4013802601ca030c01300c105060098420827b004c0fc412b80261022093c01303e50456009839e8227004c1e340558026015203bc01300ed04460098170820f004c12c41038026289a078c0130c350396009842481b7004c1af40c5802613b2060c0130c2d029e009867a812b004c99a408f80263a92046c0130a71020e00981d880fb004c0ed406d80260d42035c01323cd019e00987ae80cb004c8e0404f802646f2026c0132319012e009911a805b004c01640498026020a01fc0131339009617682f32019007e0b2888f229e42fc2d0401d811a072a00dc5870b1a41c2009c01303ae019a009c095014e000c0098a1712e6006c181801718c6268200dc0a7002628ac3df4013814e019c001801d0036007c009838306a6245a009c01f007e019c04a804d0092013c009838504fe00942df909902be249448d86ad0d9e42144844013807e013c00f80a700ce0134024804b07160d8c1b88013004a01941a680e5267a3c348aa8fc280cb01944da83c5244e266a027c0a700ce000c18b804f00d306441c5404f814e000c18b804f13ae007c04a803f2a6616fc1ba806b0e2a1794034834d137e23fc557896280d3029c001831700d101ae05380032a660c5c01f8065069a01a60348a2b012a00fc393855f125e023a034c04d0092012c4c7401f814e019c04a8193033e01a412d892f0ae2029c30e8003003e013c9669533012a00fc035834d00fa3d2c0b2897080d701344df810701823f2a034c24f014d019e06d80a7018a019c034806b00da23441b881e92a41036e06280a700d2019c035806d08a254841b888d0818b029c0258049063206da05bc34722550256a4e93f30822197401f80a703d2093c001856d0326025422580c506f202dc03e80c104aa266c4cc8ce9133d01f6053804d00960d3414b807d05fa22ec0b28ee925f900fe01f8447014d03169de80a7000654cc2b3819303d100fe06286b91376029c01f8165140d00fe07880c50d72248402789d7146a26ec45c80a7009a00fc024804b00060d7418b81e3071606444c380db2b823cd47738e551e5e22b479840c5822203c449089bb0226261c0818365148e112c06289de82270de40818a4682234c4400d801f00d648f49ed83610d8a48bca1281ea820f23fc1b589628207261c4dd8017147d03fe8378d1d20cd03c6124865b242902de32e844b016d0396026804b1e1a3f0c176900881b7036c49040dd85e64dfca3140db946a082c4c340c58c3a2484027804d0cba532c51a89f3130e0f043e240c184aa258c10588fe816f2604608896f12d625ec4b982e512e102a6320927e814f029c85188f0814f029c47a88ab009a00fc024804b016e02a447486d70c92030406285bf06c60e141ba8f77043e00140a088cb0026229477e8a1d041603548c085cf09b63eea062c0a911d2)) (q (ReplayFast.packedGroup 6 0x45ac00187832945014e07080d7019a3dca00ac401002a00f40288f0d00223b440298f7302b23ae402d80792045014e00a8f4b0802370c81b80531c5a0044768876f083a42bc2af405b8de210040778159009200fc11080511e1a00447688135201201c41759488807b3d2c0088ed11b86076407e40158802004400a801d02b203bc02481911c6a000a00ac01509c600ee0088ed100a23ad47864015802200f400a803b08021ae49bc403d880200749bc80ef007e01a201dc0511e1a004476880f5026a3dcc0ed802e802b40ec0c98f73002a40da003c0511e1a00440038ed0805f029408b401580223b44a6c855f1c5a10746de92288023004400a805b1e9500560288f0d01f2004400a902d01de00f4017803b082e100401f838b00f3067c81d403b8022005481680ef007a05440288f0d2066513c81d902907ea029ca78402f8f221f7c01790330022005481680ef02a21004024822100a23c34099803d082e1af43788dc3007e4024187831105da0bac1548fc3204614ec1ba86e5012d00be00880d9005e00d606a8fe6805f1e3c7f380511e1a04ec3bb8011002a40b40778151008641347e1848f207a0fc4119944b287a35147d2902513f638b200ac03d010e3d2c00a80cf002200140738e8501d638b4017845b20660fb401a844300f6111481483d3005601e401d8df9209a09ac04ec2171f8500ee008801501d638b401e80871e96033c00280e71d0a00bc22d903307da00d4221844520524a4c812841f00f60f4c1ca87750fea23e201ac0511e1a03e49a487750f1a53b4a278233044a40a481e90eb1f85005622d803b002240dc81983ed00a23c3409d80871e9603e401e80431b821354812803501da3a1404580d7074a34fc3aa876120521e3c3b8883b0b56049405e903b09ca027400a903d033e148c81185f70bea0bc42d6881c813b00440a880511e1a0fe44fe8983013a4022076c01101bf067481d403ba06e40cc0438f4b002205440288f0d04421354812803b207a434c81483a501b340ec066c19d1d0900560308014810f016c008403d802200f402dc193207500f681d801100b600f481490370a1600440a88dc303ca1b2c26982c7296d00f67a5803d204a0e5c0288f0d01f2116c81983e90276138c00885ab282e03ec3c5878f0f261fe4402882d11f20eb4809852b083a179c221847b207a40b407795b880b7160c81b40118022116c81940118022409401ec4d5206d00ee1198fe680233f9c7b980df002208c401d90088023147c00881df00a23c347b981370086370ca1e878f007a486481b94d91e96014c07c83f5289e40a201ec0511e1a3dcc09b8043287a20ac3d583e901d900ee119822b044a3e947e182d301e6496a008d03b00a23c347b981371c5a036481b84cb09aa40cc81283e9002248640438f4b007a03e4066803b00b640a201dc00529e200ec1198225207a17547e1403b80a200ec78640cd9c5a021c7a58f7300a23c3401e80d9026e0332043ce2d207601447868f73026e06a4742808703c206ac0e6902283c340ec0ef81e88023077c81d8011083a00a40564011a06e132c81984d5204a0fa40ef80511e1a3dcc09b80ad029a138c008941083bf40ec09e903683bb11dc81240118022505a0edc0df1fcd0146028903a83b3014c8cc40d38b1a40da028c1991ee601440699033034a06c47a59023035e05140ec40d3834a3d2c7b980d3206e3aec2658ed083b33a1404581cd84963f9a069c0d3035e3a12028cf731b86073429681a5036206bc25986cb25c600f40288e8520660b140698145206e13540ec84c5204a00d40ee81db0a1e20ac166849122d63e94163822d20110776a0381cd834a069a099c13302720124804823d0399076e81b84e3206601540ec8529243210d48a941d99b860f741f680532059075680482311fcd073611c8fc3000a0e141898003204609b4b12811e82130f8c1f49029073a4092079d03d084607842dd823b1b8603cc0848f0d039a12e424889e726d6504c2e3903301f640a20e6cdc3084612e416a41c99fa23a4c78d8ff7110640520b6d4b7072503eea27938709ce3bb2076c5290392138c0a640c781da0122061c39d0ba2504c2ea81e7089e1252056c015015a0f0c57480c30dce031c54c84b50d7a14cc9768a8505220d9c07d40c7802a030c37380ad018e13d497640c794de005454280c706f6094c32d872501861b9c35e8533065e0a8c0968149050103ee05683c315d200542b58abb0c9e1b6c7bb88a30fa2030c096867715c5031e14980ad07862ba436d80c3002a15ac55d864f023e12340ea8f7711461f4496b82f481872b5400a80ad0ad62aec1e18ae909c605b438c83030d9e0e8c98691131532228c4508aab0fa2212c3ab8a85018629bc9b282870bca0fc40e691f51b3a0d1c258827b282e123499340c386060e8c9968a98815b00540568a8508222ba425a80c3023e12340638ae30416076437386bd123a13ec2b4829101f507660b683030d5a2d6c5b488a10bca179c3ab923b0399031e00a80ad150a104457480c3091a12d436d86ed12aa29bc06388a30fa2212c0968303264e4fa4143412d8bfa15a2063c015150a1044574848d023e1b6c5ad9609060645f455d40c3815a0dc400a865b26a2094c6c080c701860a040ec95f3275e0a14109812d1c6507668678e6c815b) (ReplayFast.packedGroup 6 0x4c2067c09d14f2298c067801712da017a067c09d14f229b48bb88a1224e228c3e88a63024623044628a650eb21b6c08f848d04160bec343829b053205a42dc4089818602b404e8a79011229cc8bb80cf114e29943ad8a6301220eeca73851f0aee11e423780cb023e28742f294e4812345dc4529181132a02441028945023d02261e8808929cd033e04e8a7914c6005c48e805e8187030c53580870a5e03360eb80548187021c066805f0d72030c53b40cd94da027453c92ad0ab229da061ca6d013a29e495693fb00be1acc2e58a70817b445453b40b9813a29e435c80a78656017a043cde5014e29dc043848b0a0205ac8404087813a29e40538a77270a017c043835b1ac9021e5368a670816027453c80a714ee4e1402f86cf010e4af40af873b1ac9021e04e8a7906c6021c28282492446456c22f846508c6520c171846c814f027453c8a6d014e299c4d79113153a0d8c8bb873f14e6194408f85050492488c8ad845f08ca118ca41846d04ee0b8a053c65909164b441d3866f0bca34947cd8a70814b02746b28a78813b21a45358a630dc2025c2258a69013a047c86386e30dd2017c53982e514d902764348a6b089629a4531890314e6082c6748a6c812f195c8bf80ac811f023c39286bd012e29ac19786e70a660a8c5318149128a123204bca6d14e619249fd89ab0d66299c9e68a70811f249c5324087891a298a02ec05d14c501fe1ae831707160e4c0cb86cb04d601f40cf819b0e2a1c3c31a86e509963b640a3407b86fa469203cc6b11b4101d629a842880e310549e440698d42042a02dc07f23f5014e20d8e7e80a315042a18048808729ec531834b151900b61e4802c807b05c41a68624807712d429883cb1b5900d64e890528067066482940318d9e0da45b29338805f093c7d5911c802b0e24b12400f801e381a008c4051305003e0bf8f08801b001c00681db1ee5003600380df006a3a12003c0511e1a004476880f5026a00bc0288f0d008600447688031026a001c819800d205a0fb43c1916b001e001c81980511e1a004476880f5006600543be403380a23c340088ed1026a03d4017c1170982046200ac7890b55003681d80511e1a004476880f5026a00347b9801d005d003600a8573001a00cc81483f5000e40cc0288f0d00223b4409a804301de129c20e803b09c6148494983d3204a0e5424c80751c8100ee0288f0d00223b4475a80150ae600cc81483f5032600f2019c00d002a15cc003903300a23c340088ed101ea04d402183e309ce40ec02d806901de014c81280330052107426082e88067001c81980511e1a139c1f180111da203d409a91bb274600cc20e85ef2b7240f2006c03b00a2001c8198f0d00e240a427384431d0a0044768800d000e40cc1f1902900e3115481d403b807640ea029c3fb00f100ee00a800700a640a4038803a80f3088403ac1d502ae0122038c0072066014478684e7033a01a60088ed100a23c3400e8eb480a700540088ed100a23c340298eb500a611a42b980072066014478680111da203d409a84e3287e409408b87830ffa00ec07483f5294e129c1ca841d11f1014e00380710077067490c40158022005401d903b00a601a40ce81a9034d01c6008801d035216241fa803c80a7001c81980511e1a139c814903b09c60fb41f4805280d3004476880511e1a04d401d8e85002a138c003903b00e201a4804844d1f4a40cc27390290062010c6e1814d00c2162407e867d01d656b412e800508c243841188883252646547e183a12a56137caca40718022072c09e814c80d3001c81980511e1a00ec27390292076138c00a80111da204d40188157029a018433e80eb070a02e4811903d000a08cc25d403b802a001c81980511e1a004476880f5282e001c81980511e1a004476880f5026a0fb41f483f107c604248169025207a40a400e8103201200ec094878b0efe01a48f58a0280d351947d684310cf900ee0288f0d1b860bb40618fc2802b00ec003903300a23c340088ed101ea04d402184e32076139c81481170f060054a2d943d00a70774816401580a23c340039033001f139c0079028800f014478680111da203d40038573002a3dcc0ed9441000e005400881cb00c240ea007c005044a08cc1158fc3207a003c7d2401581a6001e81d8053032600548168f7301c2014c0348011000e072c0d484c71d0a40940288f0d00223b4409a80430356000c81182bb0552280c3be87830ee21e24a5780dd04420272003c015205a3dcc070800680a7005481680111da23d2c0298f7301c23aea029cf4b00d2005481680511e1a004476881350086056403880fd233203ac2638053204a06740cf800307ce3a1481182a90282022c21f8a03207a3f0c3c18731088101c67a580511e1a004476880f5026a045ca17877d0ee21e540ce819f1d0a408c045807506ca47c2034c0690326014478680111da203d409a8071022e1df43b8806904d600548168f4b019a01d606b8df880e301a41358015205a004476880511e1a01c47a58053033a000c74282a905de37e2038c19300d309ac00a902d00a23c340088ed101ea04d46e18f7301c23aec7a580691d0a00bc48781cb012613240d5800305523e1c5018173120e1df4087808f0ee2056c3818075222240a2034c0111da23dcc0708ebb03523d2a02dc0312852))) (q (q (ReplayFast.packedGroup 6 0x31a07ec40502b60122045cf21000e41b48388f8f034a06c40d781451eaa414474c808b07fe3e3c125800481f7500405140278046009c2134043a146010a07cd0a3089103de85192e681eb428c9404019a146006203dd0a300f503ce851928681df428c60a40eda14632d2074d0a315f103868518cf481bb428c63340d7a1462b7206ad0a3151903468518af48187428c55940bda1462bf205dd0a319f102ae8518c4a8147428c2af401182b20042047c65b22be10b4985408da19e4542042cac515ee0f0456940138dde004a03cc0cf071501be191807f0e4e4a02034c59f0c920c9a02dc3971c81014e42587cb26ca54a403c403d8d96034201dc1ef0612035c0c1817d1e5500d6016806e80670434061402d806600ec1c5837500a600b411b87b529a619b2016c007006600ec1c5819b0012001c0028869006600ec1c58371001a075c01a819f215e0dd402d803d03363bf402995110322138c25a80911d7a132c08e85150a2e4f1c2af81fd014600b406d405b806600ec1c58375033e066c002811f00b6480a029c007006600d401d838b215e0dd41b8819b001a0014001809d023e016c5b380430602080c029405b806600ec1c58375046e534c0e1866c807700d401981cf070a00ec02d8003273a02da02dc00d10d24adc988891f00b6062c01e80b680b70d24341403b833a00cc01d808100d100ee0e781d32b9a012201ac033000e074c01a819b033a0e2c042803e806b00d41c291fa806b00cc00381d307160c5c01f8003010a02dc2b5803f063a0c5c02d803b21ce0232019c38723f600d40ce824f0706001c0e781d3011e036c01980b700760872047c035033a15ac12783832996074c0e783830102075c0568347038202dc10289830ce611e4253866d1366191c91280f10156023c5608ac303f62af2055cafd0366214a047c08f22562b6c0fd8ad6811f2be45778af5261a4484acd4069800e02ac06d403586c20e1c003824f03ae02b41c194cb000a138c0e08e771e46414c80f8035011e08c40348a8f11922a3435880ba80d30bac09c8250806709fc07091c4800f001c0ca819701ba09fc019818d033202f408f80030d9654cc034838b062e532c844803d001901a60c6819501ba06640198387000a087c74d87391ead001e0ca819701ba09fc0198199039e001c05e811f000601a4a0382e1070e0b7a003c195032e037413f8033031a0664a0380bd023e000ca99804701d2001c0bd8f3d04c20ca47f24007823e501c0fb8047000e0ca47ab400781aa001a074ce5914520ca41308e8281bb03741ae819901ba0e1c04e852d01d2433c3bc40e9832a065c0cc803301ba0e1c29680e90cc24c22074c09d000608dc08f80e904e2244a074ce7d1c920acc73340e1891e457a06fc62f2bd1037606e81970692085c11c838a81bb06540cb891e81b3011c79c8b6c8067065c01940af950e03640578c2e81b3036461880e9185a1b3c3568c1b150e42140018c1b02be0594a998bee81b302944348c0e814b036461780dd01be30c454386d912ea25e40748c2d0d5a148c05292a70aee4ac44258a1f01c21bdc37d83ef046a000c154944c81d303646178a87018a2fbc073c34d049e003206fc0d9185e0374a4e8c2d139617940398c1a81b34c4406c40dd89c61efc54340d980062a1a06bc4791db5034e0c28f90819f0c54189804881870404150823d05b902f642d8e6f04da39e205dc6cf254e15e42bd85250a4e45d205cc2d304d102de13f818b023d029e0368672814b225445192a2813b000c0224091880e130475a408f84620a0a046d25b0752009ca1b4089abce0934044808d011e03ac13195ad06e2095c95b838b0eca0ecc01f408f86820d0c1c283b6811b0934131808f02ae0e1411e92b7064102261268089011e0e1495b911704c5022612680892bce03ac126808d0e1600fc1fe81a104c5023604895e721660a7415182a5049a0cecad6818f04c6023448f90fb0006248c08f40918d26579c392829d0d36136415286f1049a146c1b890b30006063c0c6826309fa247c87d811f1ede273c42d8e491cf2046c73e408f86e20e2a044c3710679018603081e8810f02ec55a408381ee4d5202fc0030d96138425c84b7000604441ae867d2a7e03f202ec08300aa1294251803e80ab01542cd404d86ce0a5c36d86a6808b01340c38045014901360228a65013a29e4536808714d229dc897912d14ce190453893cd014d011602e8045023e021c5348a6d013a29e488a8a770a32013405b912280bb021c5338a6914da027453c912f017901160438a6914da027453c911514ee01148978a66808b29b40438a69013a29e488a8a77008a44b48c0864114e24f3402f930d114646a446d884b0bca0172043c08f14ca022408f80bd011e299406180870e4e28342af4089813a29e4536808914d612ac04386d92542223c328925f2232102c4528a672302157453b92ad2572017c5388877235229cc2f2827914c5023e04e8a7914da022453584ab0db24a84447809114ce02e453b92ad2572017c5388877235229cc04785e52c422da408f820b14c50246536809d14f2022453584ab239a44c4453918714c502262b58089012229cc25a81788123027453c8a630db604bc0919177114a228c8c087d1019e0eec288886f012217945328017052e0d9c02f82f705fa) (ReplayFast.packedGroup 6 0x470c208917f2312071c05181a3068e0d2c1c5804505fa0c540298ac115b62bcc50d8ab080a71b34271871f0d5a148c37d809920a2378483688811e420c94888887309d2419201fc657006e00e4271800106f245fc0d1834706960e2c022815500c900e622581bd06f2462406883c10c9602ac056803701d2035c29184ab218a062441040378dc6002a010c275230a226c45491f5228e2bc49e6932b1569002e005802106ea471493e80c08043527405e80d50db6000408f80212b3222948c091d901a203e40a782788043527405e80d506ce1b6c14b9599114604b43e8867701a1002ea4e80010016047c0dc807f1b6a0112005c00b02de00dc01090e8806f196c34f91c50c22184c2fe915f0a0a01cc90b844f23c600fc072960709ee06bc0b0402180fa078a005d49d004200dc5788641151e1a7c0008039023e002c18b90e9257252742fe8af70bca225c8c0888d240e05d4562400b8c82000402293bb1baa002a01cc07f0072011201bd49d151e000435d843b0c0e569c08f870f21d22bdc17e80f507990086a4e8001004200dc450908d0eae4ae4052843b0c0e047c0dc90e92632011201bd22121f229fc05b811e8043217c022807f062e4bb408f928f240e3d9a005c0732a2e4712000c00b015a0004010803715450086000800b015a014c010870300b9008602c816f0002014c372825500422a4c00580ad00ae17949204053801602b400080530a7e017202cc00b015a016400040538002002c5f880ac8043002c05680010a7e002c056802103ae0152010c00b092602b2000c00b015a0004249800b015a075c000856500422a8c0a18a9f022a14bc521816e8003008455180011522050c549912f152d008600580968003002c056810900022a8a005c0210016112c551402180422a7c549800b1546050c5ca915d153615b454b86410d6644040b7402195262a5c0058aa302860084434816e8017050c0548a9f0d9e002c549810b14022a42005c0a9153e050c0298a9125a6223c83d800a8153050c0868a9101522a4c32c810f152e223c889840b229e45dc435825522fa05ba054c143021a2a4432280a90c9e1cfc45288a1101a1d5c1cc8ddb074e46fc54d410f828604345488ddb290a2a6a086c0a900a6042a054c51d0d9a1b6436b816f04aa14cc8434053952e050c0548a9b0d664ae49fd888f02de41ec8bb825522fa014a085c1431526193c39f88a10eae4ae454d80a9a79a014e54f810b021a011445087571146212c02980a8821b22843ab8143212a34f2085d30d1526002e39e8a9701c2002a054ca9b235217940d64053a572050a000c001153e1b3c8ee8a932b3a2294451884b109a155c0a18001153e1ab424e867100a654ac3398a9b074e179405441098bba02b2070d6210371037e19688a106964c948bd909081734d3457d4077959e037c03b800301c231941a6810916aa02e444790bf04ea304a084ccdf01be112c65980e118ca0d34001962d2262356c44c91f519dd037e0708cf701be31941a6804d1825037e00180e101be22843ab92b906b233ba06fccf721fe4abc5aa40b981c20d3495c932b19de42541b940ab8ace452a04cc6990d16501c9bd84dd1d4501de1bf817680e7196c124915f0aa22892029c557024d00465f28c4100a60dcc03b8c4d0156004404c8c4480a7014c6248011188a01cc03b8c4d015615ac62086b30db63b548b284a90301014e0398077189a014c8a38047016f0dd46ff885680a7004462295df015500460088c4900e61964a4240118022052c03b8c4d021217e412a4011971a1b1c0088053114602da008cb8d002202aa05bc07300ee31348a39621008d01ce54880b704aa30f403b8c4d015602e41a78b8d01be22843ab80730213356c0a589c7008d037e03b8c4d0db6567205bca91016e01dc6268c3d0c9e1b6c05580b9068e0d3c5c695231ab60d8c6228f77114a2134a8c40b980ee313461e80b90155033e3638052817344ac62040b780ee3134023836b0db630f432780ab1eee22843ab80b70bf201ca05bc077189a011c1b586db187a193c0558f7711421d5c03986550d8e42849fa823713e257da03bcc41015621a41b984ab089630f42088567188646dc8988899004231245ca8073a5723112010c4ab236e20cc40f807326b2253c0e24011869e2a42007c1d303ae00440108151001e01dc20b80a680ef1c8c05c400f801e008403b80cf0e4a37ac265819d01be06e46e24077816e003c2618011004205442a48fb9057202b428f81c108e6151c03b816f0af220f483d81030e7e191c94e4103817a057457d40cf802200840a880b987160c5c2798120816f00440108417080200fc1c540118042003c1c38229099606740c980b70022001474c905120e63d5480d82350e7100860cf8228801f075c00180070996003c1c28375033602e2007c1090716042400184cf001e0b4c0678401099655d4131400f8996040c00795ad0212520c0038021005206fa010c007001e02d401084cb02a20484a41838506ea02e60858008801f042405c80030f7e066c0c881970ae6132c1c283750c3e042c18384a1001e05fc70f8e1d110637ca085c23702124f1c16d829f07360a2a053c0a7076902e6084800301720e2a084c4cb11120ec40038383063e000a081c4190ac641c2063d4d304d248bcae6866d0806)) (q (ReplayFast.packedGroup 6 0x69a007c019001e18f431984ad03c6008200cc0070c7a18cc2568016801f18f4319863b000e003c02a8021002e019c88e887b03d200441ea82d9014600ec33780b300a5005e010867f0c6600560aa80da800f00bc00380cd000e00bc2c6800b887a010c00140078006001c0a982d105a6031a003c007002e008c4a14007805e008c265802b02a2005c01280032a66010400d802d03a6001c20882a9068e0e0c829831b0a4600d403d801516d600640054035805e054401180030cb637ac33680490dde131401e4025800654cc020802d03a6001c2088077004a0e0c0df905301fe2c8c05080cb01020f64024874d04250096001826704d207f408380a2802f000ca99802f0046132c0158041000e1044051843500aa005c05f810516461adc829819b0f35005e011802f0056132c0a8800d000654cc00d802d000e104401280350a4603bc06e8017017500d60518435000602fc082807b0d6e414c0cd81c8804b028c0019533003600b40e9800708221ab41a68059006a10d40e08003017e041435b81c925623f4478d819b004a2fda01ac34d0d5a148c6348be901e202fc63080470c820dac9a24023805e01840168022805f00bc01b802d20e2008e01180350ae1008e50483568013001c0759483016a06fc02a870d00460e1404d8008806f075c017c02f08a204ac0178573007d00be0f4802f036e048c001811d0116140c01b404b805a15c201ac24f0cae000c01a8670808301f438a40379252134488e403180aa099a015c0550725009e05180fb0162012a00fc02b004d004e00e8843034e0a347db80fa80230c0c1dc80f30022039c63e4011860600441a69337111e42fc8a78031002e0ee40098eef01b2007c1d7803706ea276c48882450196463a008c3030d5a004c008923b112e19140a684b5077231ac8978c5300a209548a180690cb20d8c12290ad11cd004e1dc830301e6010463e8c6b009a05345f680210026314c895912d068e190410092e88027561cac4848b256603642f28a1d0025013600d81e8803f0c0c079834d075e007c99b40418606039c0794037ac5a306201ac1d306ae067c24d8078802703cc009834d04a9004e0098c25052e095200acc69182e0d945ac400b989e03b45ff86f3196d0006007803710d2000400780408003017401a873d00be003c010800b00021b2c016807500ae0dd40318367009a26bc1a3808703a2005450c406380be003c01a800b00ae121439e80632b3a45dc0dd8f3280c7002c01a873d004222848898757010e4ae484a80ae80af002c01a80010042047c87c80571141017e007803500163d4a01ac03500be21a401b405fa43e00d601a8af70caa2b7cad38af10b3a190495c8897109a003c00080550cda54642f2811f22ce42dc0f68ac51412585a01ac055001e0084100805f001e00042e38afb0d5a2b7c38c8af120c61904ad280552c4a047c54780352b820a5c2a587e080bf0314005405d801e00da02dc0210486027c08082dc809318042ff804880b31b3cab2400f80aa0dc4007838e80ab0d741aa802080870d7425783932b9a044c19c80548083002c07b40218006027401b804110d20d1c021811f2c420dd400080210016587c07b8f33040a016444a888f0f961f4483d805b151e4c34545405b8d6a0a546428afb0daa0c0417c80910579016600592dd01ed010e00580f7000209ac0dc8879230a22a444d87e5017247d4ad4804315e1002e005803680830034001809d00020d2c01b886901ee002e373800a806b1c7c020401b806a006a007c355001d014e12080fc802b0d7400a40518ad605e201fc52f0f7d00e60698e44803700b401b401381e61ab412a83051a362434aee400f86e202240c990b0800b00fc00d805326f20fdc01c800f00060ff402f84bf00e20f740ac8fb9131634c420e81d3000e014400280590826004c127816c802701ac6f5910d0192197c00940598ae23b9409f906b20c2419c73b901d01c6016a028c00306f20142029c003001e074c0298039000601461ae838a807f074c0ac8051007e01b48f240458cc60112029c03902b20e0c0a08634807f006c9bc83fd001e00fa028c1590036074c3cc80a68073075c0168039209101160c58162807f028c02f403983a60c74028403782de008601b8039017a008457d86ad09c60ae4000803f23ba2b14022811f15be12ac2068a8f158a194c12380bd0e3e0a5c02986552b4e1d1c57881671035014e562865315ee02148e44045871a00fe0108039006e00fa021c0cf151d008600080370072010c00580210e0206d2021c021023e47141ba807d0721008654780bd00de008201cc001008603541b38053006e00e406891411142449c0228a090186475406b404581a2138c07c81bd00c6047a021c0530db200dc000806500b2011402182950d6a4d8caee811f01c229fc32793f70c8210ec052405980a6017402c805280cb014c000885f008a0164029800110be011402ec35d0d3e01fc08f8249011d01661ae807f0072585c046811e80a70004029811f06d21b643288f77114200dc07b832d008a015e1ae875704024ae4057801715d9014e01b80f70002014c06f804506ba1c341ba9317033a414a029d62100a600041b3803714fe44a44954053806e03da01fc103015900e6372800a806f00fc32b8037089600e4271800106f2) (q (ReplayFast.packedGroup 3 0x6ac00280070bc2000c0028007120e00848e8800b00221b2c049953f009e00cc0e58013003a1b2419c4007800a000c8fe8006800b000c0c78193001a432c010802d000a00240c8914b039e488c02a92b5001e020c33f8217012a0284022400f80aa000c018959f0c76005c080809e801b008400195ad00aa09a4133959f0c76005c169805a80130c5c0204007801607a401c800c8007001c00180090086075c0034009887a001e00c800f00aa099c00180070052028c0044007800e19fc00c81cf012a16dc0168055000a003c00a8267003e1b2c2808027009641c200ac725004218bc00c80070cfe005200cc00700aa) (ReplayFast.packedGroup 0 0x1088e0154002838f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31437 : (runProg 6 (evenMask 217) (s31437,get4 s31437 0) p31437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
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
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h86 h91 h96 h106 h109 h120 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u88 := (R u120 (R u96 (R u86 Z1223 86) 96) 120)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31437 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u1 Z4 1)⟩,⟨(R u86 Z908 86),(R Z4638 u109 109),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u68 Z1862 68),(R (R Z5456 u91 91) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2699 120),(R Z6744 u46 46),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z173 68),Z3859,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1177 u88 88),(R (R Z4804 u78 78) u91 91),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2041,Z5576,Z2041,Z2041⟩,⟨(R u57 Z2922 57),(R Z6997 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4206,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,Z5194,Z1398,Z1398⟩,⟨Z2224,(R Z5821 u109 109),Z2224,Z2224⟩,⟨Z3087,Z7238,Z3087,Z3087⟩⟩,⟨⟨Z663,(R Z4360 u91 91),Z663,Z663⟩,⟨(R u96 Z1633 96),(R Z5316 u91 91),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2482,(R (R Z6346 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3415,Z7469,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3721,(R Z7737 u46 46),(R u65 Z28 65)⟩,⟨Z970,Z4683,Z970,Z970⟩,⟨(R Z1945 u46 46),(R (R Z5487 u91 91) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),(R (R Z6826 u47 47) u88 88),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3882,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1271 121),(R Z4824 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u120 Z2072 120),(R Z5686 u109 109),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2941 121),Z7042,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4248,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1444 u91 91),(R Z5217 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2247,Z5852,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),Z4396,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u65 Z1698 65),Z5357,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6478 u46 46) u88 88),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3455,Z7520,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3760,(R Z7778 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z4725,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1976 u118 118),(R Z5524 u109 109),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u53 Z2758 53),(R Z6879 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z307 u15 15),(R Z3985 u78 78),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1313,(R Z4856 u78 78),Z1313,Z1313⟩,⟨(R u106 Z2164 106),(R Z5730 u109 109),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2977 121),(R (R Z7115 u47 47) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4282 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,(R Z5250 u109 109),Z1497,Z1497⟩,⟨(R u106 Z2282 106),Z6062,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3233 u64 64),(R Z7349 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z758,Z4490,Z758,Z758⟩,⟨Z1782,(R Z5391 u109 109),Z1782,Z1782⟩,⟨(R Z2608 u118 118),(R (R Z6567 u64 64) u128 128),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3546,(R Z7594 u47 47),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3799,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u86 Z1119 86),(R Z4783 u78 78),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2014,Z5553,Z2014,Z2014⟩,⟨(R u117 Z2845 117),Z6941,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4025 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1339,(R Z4883 u78 78),Z1339,Z1339⟩,⟨(R u106 Z2187 106),(R Z5794 u109 109),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u57 Z3015 57),(R (R Z7167 u46 46) u47 47),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z605,(R Z4314 u91 91),Z605,Z605⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5290 u109 109),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2433,Z6182,Z2433,Z2433⟩,⟨Z3352,(R (R Z7430 u46 46) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z840 65),Z4596,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1825 4),Z5416,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2663,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2663,Z2663⟩,⟨Z3589,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R (R Z7696 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z928,(R Z4646 u109 109),Z928,Z928⟩,⟨(R u53 Z1874 53),(R Z5463 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 Z2704 120),Z6764,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u1 Z180 1),Z3863,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1181,(R (R Z4808 u78 78) u91 91),Z1181,Z1181⟩,⟨Z2058,Z5584,Z2058,Z2058⟩,⟨(R u57 Z2929 57),(R Z7006 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4224 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1410,(R Z5200 u109 109),Z1410,Z1410⟩,⟨Z2230,(R Z5830 u109 109),Z2230,Z2230⟩,⟨Z3094,(R Z7253 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R Z677 u46 46),(R Z4365 u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u96 (R Z1653 u88 88) 96),(R Z5325 u91 91),(R u96 (R Z1653 u88 88) 96),(R u96 (R Z1653 u88 88) 96)⟩,⟨Z2489,Z6406,Z2489,Z2489⟩,⟨Z3422,(R (R Z7478 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R (R Z7753 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u4 Z980 4),Z4690,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1950 u46 46),(R Z5492 u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),(R Z6844 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z250,Z3886,Z250,Z250⟩,⟨Z1288,(R (R Z4841 u78 78) u109 109),Z1288,Z1288⟩,⟨Z2083,Z5707,Z2083,Z2083⟩,⟨(R u121 Z2945 121),Z7062,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z517,(R Z4254 u91 91),Z517,Z517⟩,⟨Z1450,Z5223,Z1450,Z1450⟩,⟨(R Z2264 u42 42),Z5866,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7303 u46 46),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z746 79),Z4401,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1734 u42 42),Z5364,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6491 u64 64) u88 88) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3471,(R (R (R Z7563 u46 46) u64 64) u128 128),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3775,(R Z7787 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z4768 u78 78),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R Z1998 u47 47),Z5529,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2817 53),(R Z6898 u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z3989 u78 78) u91 91),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1319,(R Z4869 u78 78),Z1319,Z1319⟩,⟨(R u106 Z2174 106),Z5737,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2981 121),Z7131,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4293,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1506,Z5261,Z1506,Z1506⟩,⟨Z2293,(R Z6090 u47 47),Z2293,Z2293⟩,⟨(R Z3258 u128 128),(R Z7358 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z780 u15 15),Z4505,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1793,(R Z5396 u109 109),Z1793,Z1793⟩,⟨Z2623,(R (R Z6598 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3564,(R Z7602 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3806,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z161 68)⟩,⟨(R (R (R u86 Z1128 86) u88 88) u118 118),(R Z4788 u78 78),(R (R (R u86 Z1128 86) u88 88) u118 118),(R (R (R u86 Z1128 86) u88 88) u118 118)⟩,⟨Z2021,Z5558,Z2021,Z2021⟩,⟨(R u120 Z2891 120),(R (R Z6958 u64 64) u128 128),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4032 u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,(R Z4888 u78 78),Z1346,Z1346⟩,⟨Z2204,Z5799,Z2204,Z2204⟩,⟨(R u121 Z3036 121),Z7178,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z619,(R Z4327 u91 91),Z619,Z619⟩,⟨Z1568,Z5295,Z1568,Z1568⟩,⟨Z2444,Z6226,Z2444,Z2444⟩,⟨Z3359,(R (R Z7443 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z851 65),Z4604,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1833 4),(R Z5422 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2669,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2669,Z2669⟩,⟨Z3595,(R (R Z7656 u46 46) u88 88),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3680,(R (R Z7722 u64 64) u128 128),(R u1 Z16 1)⟩,⟨Z942,Z4664,Z942,Z942⟩,⟨(R u53 Z1891 53),(R Z5476 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 Z2709 120),(R Z6781 u88 88),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3874,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R Z4814 u78 78),Z1235,Z1235⟩,⟨(R u120 Z2062 120),(R Z5655 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2933 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z436,Z4233,Z436,Z436⟩,⟨(R Z1420 u32 32),Z5207,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2235,(R Z5837 u109 109),Z2235,Z2235⟩,⟨(R Z3101 u128 128),(R Z7262 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u79 Z734 79),Z4373,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u96 (R Z1657 u88 88) 96) u128 128),Z5331,(R (R u96 (R Z1657 u88 88) 96) u128 128),(R (R u96 (R Z1657 u88 88) 96) u128 128)⟩,⟨Z2498,Z6430,Z2498,Z2498⟩,⟨Z3428,(R (R (R Z7487 u47 47) u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,(R Z7760 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z987 4),Z4701,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1961,(R Z5498 u91 91),Z1961,Z1961⟩,⟨(R u117 Z2744 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u86 Z264 86),Z3930,(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1300,(R Z4846 u78 78),Z1300,Z1300⟩,⟨(R u57 Z2102 57),Z5720,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2950 57),Z7072,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4265,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1471,Z5228,Z1471,Z1471⟩,⟨(R u106 Z2270 106),Z5966,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3183 u46 46),Z7321,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u79 Z750 79),Z4409,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 Z1749 106),Z5370,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2581,(R Z6522 u47 47),Z2581,Z2581⟩,⟨Z3498,(R (R Z7575 u47 47) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3783,(R (R (R Z7793 u46 46) u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R Z4773 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2005,(R Z5534 u109 109),Z2005,Z2005⟩,⟨(R u53 Z2821 53),Z6910,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4001 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1326,(R Z4874 u78 78),Z1326,Z1326⟩,⟨(R u106 Z2178 106),Z5746,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z3001 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4303,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1526 u22 22) u32 32),(R Z5277 u109 109),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6100 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3263,(R (R Z7391 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z791 79),Z4529,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1808,Z5401,Z1808,Z1808⟩,⟨Z2645,Z6646,Z2645,Z2645⟩,⟨Z3575,(R Z7624 u47 47),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3833,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1137,(R Z4793 u78 78),Z1137,Z1137⟩,⟨Z2026,(R Z5564 u109 109),Z2026,Z2026⟩,⟨(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R (R Z6970 u64 64) u128 128),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R Z384 u88 88),(R Z4044 u78 78),(R Z384 u88 88),(R Z384 u88 88)⟩,⟨Z1353,(R Z4893 u78 78),Z1353,Z1353⟩,⟨(R Z2214 u47 47),Z5806,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3052,Z7197,Z3052,Z3052⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4340 u91 91) u109 109),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u96 (R u79 Z1582 79) 96),Z5302,(R u96 (R u79 Z1582 79) 96),(R u96 (R u79 Z1582 79) 96)⟩,⟨(R Z2448 u109 109),Z6254,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3382,(R Z7450 u47 47),Z3382,Z3382⟩⟩,⟨⟨(R Z885 u22 22),Z4614,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u4 Z1838 4),(R Z5426 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2689 u56 56),(R Z6719 u88 88),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3611,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R (R Z7727 u46 46) u47 47),(R u65 Z22 65)⟩,⟨Z966,Z4673,Z966,Z966⟩,⟨(R u117 Z1909 117),(R (R Z5481 u91 91) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2722 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3878,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1250 57),(R Z4819 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2067,(R Z5672 u109 109),Z2067,Z2067⟩,⟨(R u121 Z2937 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4242,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1435,(R Z5213 u91 91),Z1435,Z1435⟩,⟨Z2239,Z5845,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7282 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z738 79),Z4380,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u1 Z1668 1),Z5338,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2505 u128 128),(R Z6450 u88 88),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3445,(R (R Z7509 u47 47) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3741,(R Z7766 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1004 68),Z4708,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1971 u118 118),(R Z5507 u91 91),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u117 Z2749 117),(R Z6865 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z291,Z3966,Z291,Z291⟩,⟨Z1309,(R (R Z4851 u78 78) u109 109),Z1309,Z1309⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5725 u109 109),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2973 121),Z7087,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4271,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1479,Z5233,Z1479,Z1479⟩,⟨Z2275,(R (R Z6026 u64 64) u128 128),Z2275,Z2275⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7331 u64 64) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z754 79),Z4414,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1761,Z5387,Z1761,Z1761⟩,⟨Z2585,Z6542,Z2585,Z2585⟩,⟨Z3538,Z7586,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3789,Z7801,(R u4 Z150 4)⟩,⟨(R u117 Z1069 117),(R Z4778 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2010,Z5540,Z2010,Z2010⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6929 u47 47),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4017 u78 78) u109 109),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1335,(R (R Z4878 u78 78) u109 109),Z1335,Z1335⟩,⟨(R u106 Z2182 106),(R Z5789 u109 109),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z3011 57),(R (R Z7157 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4310,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u86 Z1531 86),Z5284,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u106 Z2386 106),Z6126,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3335,Z7418,Z3335,Z3335⟩⟩,⟨⟨(R u96 Z803 96),Z4545,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1816,Z5409,Z1816,Z1816⟩,⟨Z2659,(R Z6678 u47 47),Z2659,Z2659⟩,⟨Z3582,(R (R (R Z7631 u47 47) u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3840,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1155,(R Z4798 u78 78),Z1155,Z1155⟩,⟨Z2030,Z5569,Z2030,Z2030⟩,⟨(R u57 Z2917 57),(R (R Z6979 u47 47) u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4194 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1365,(R Z4901 u78 78),Z1365,Z1365⟩,⟨Z2220,Z5816,Z2220,Z2220⟩,⟨(R Z3074 u64 64),Z7207,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z655,(R Z4347 u91 91),Z655,Z655⟩,⟨(R u96 (R u79 Z1589 79) 96),Z5311,(R u96 (R u79 Z1589 79) 96),(R u96 (R u79 Z1589 79) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6302 u88 88),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3388,(R Z7464 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u86 Z895 86),(R Z4625 u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1854 68),(R Z5447 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u120 Z2693 120),Z6732,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3633,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7688,(R u1 Z5 1)⟩,⟨Z914,(R Z4641 u109 109),Z914,Z914⟩,⟨(R u68 Z1863 68),(R Z5457 u91 91),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2700,(R Z6745 u47 47),Z2700,Z2700⟩⟩,⟨⟨(R u68 Z174 68),Z3860,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1178 u88 88),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z1178 u88 88),(R Z1178 u88 88)⟩,⟨Z2045,Z5578,Z2045,Z2045⟩,⟨(R u57 Z2926 57),(R Z6998 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4210,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1403,Z5196,Z1403,Z1403⟩,⟨Z2225,(R Z5822 u109 109),Z2225,Z2225⟩,⟨Z3088,(R Z7244 u46 46),Z3088,Z3088⟩⟩,⟨⟨Z664,(R Z4361 u91 91),Z664,Z664⟩,⟨(R u96 Z1635 96),(R (R Z5319 u91 91) u109 109),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2484,Z6358,Z2484,Z2484⟩,⟨Z3417,(R Z7471 u47 47),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,(R (R Z7740 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z973 4),Z4685,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1946 u46 46),(R Z5488 u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u53 Z2729 53),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z225,Z3883,Z225,Z225⟩,⟨(R u121 Z1279 121),(R Z4825 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2073 120),Z5690,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2942 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,Z4250,Z493,Z493⟩,⟨Z1447,(R Z5219 u91 91),Z1447,Z1447⟩,⟨Z2248,Z5855,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),Z4397,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u65 Z1700 65),Z5358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6482 u47 47) u88 88),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3458,(R Z7528 u47 47),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3762,(R Z7779 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1018 u88 88),Z4729,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1977,Z5525,Z1977,Z1977⟩,⟨(R u53 Z2759 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u79 Z315 79),(R Z3986 u78 78),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1315,(R Z4857 u78 78),Z1315,Z1315⟩,⟨(R u106 Z2166 106),(R Z5731 u109 109),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4289,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,Z5256,Z1498,Z1498⟩,⟨(R u106 Z2284 106),Z6074,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7352 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z771,Z4493,Z771,Z771⟩,⟨Z1787,(R Z5392 u109 109),Z1787,Z1787⟩,⟨(R Z2609 u118 118),(R (R Z6568 u64 64) u128 128),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3547,(R (R Z7596 u64 64) u128 128),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3800,(R (R Z7827 u46 46) u47 47),(R u4 Z158 4)⟩,⟨(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R Z4784 u78 78) u91 91),(R (R (R u86 Z1124 86) u88 88) u118 118),(R (R (R u86 Z1124 86) u88 88) u118 118)⟩,⟨Z2016,Z5554,Z2016,Z2016⟩,⟨(R u117 Z2846 117),(R Z6942 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4027 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1340,(R Z4884 u78 78),Z1340,Z1340⟩,⟨Z2189,(R Z5795 u109 109),Z2189,Z2189⟩,⟨(R u121 Z3026 121),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z607,(R Z4316 u91 91),Z607,Z607⟩,⟨Z1553,(R Z5291 u109 109),Z1553,Z1553⟩,⟨(R u79 Z2434 79),Z6190,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3353,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z843 65),Z4597,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1827 4),Z5417,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2665,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2665,Z2665⟩,⟨Z3591,(R (R Z7648 u46 46) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3674,(R Z7701 u46 46),(R u1 Z13 1)⟩,⟨Z935,Z4653,Z935,Z935⟩,⟨(R u53 Z1879 53),(R (R Z5473 u91 91) u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 Z2705 120),Z6769,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3866,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1203 u22 22) u32 32),(R (R Z4810 u78 78) u91 91),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R u120 Z2059 120),Z5585,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2930 121),(R (R Z7008 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4228,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1415 u32 32),Z5201,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2232,(R Z5831 u109 109),Z2232,Z2232⟩,⟨Z3098,(R Z7254 u47 47),Z3098,Z3098⟩⟩,⟨⟨(R Z678 u46 46),(R Z4366 u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),(R Z5326 u91 91),(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨Z2491,Z6410,Z2491,Z2491⟩,⟨Z3424,(R Z7479 u46 46),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R Z7756 u47 47),(R u65 Z33 65)⟩,⟨(R u4 Z982 4),Z4692,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,(R Z5493 u91 91),Z1952,Z1952⟩,⟨(R u53 Z2736 53),(R Z6845 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z251 u22 22),(R Z3894 u78 78),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1291,(R Z4842 u78 78),Z1291,Z1291⟩,⟨(R u57 Z2095 57),(R Z5717 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R Z7064 u46 46),Z2946,Z2946⟩⟩,⟨⟨(R Z518 u15 15),Z4257,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1461,Z5224,Z1461,Z1461⟩,⟨(R Z2266 u42 42),Z5868,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3180 u64 64),(R Z7304 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4402,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1735,(R Z5365 u109 109),Z1735,Z1735⟩,⟨Z2560,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2560,Z2560⟩,⟨Z3472,(R (R (R Z7565 u47 47) u64 64) u128 128),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3778,(R (R Z7790 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z4769 u78 78) u91 91),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2001 u47 47),Z5530,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2818 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z3992 u78 78) u91 91),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1320,(R Z4870 u78 78),Z1320,Z1320⟩,⟨(R u106 Z2175 106),Z5741,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z7132,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4294,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1507,Z5265,Z1507,Z1507⟩,⟨Z2313,(R (R Z6097 u64 64) u128 128),Z2313,Z2313⟩,⟨(R Z3259 u128 128),(R (R Z7361 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4506,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1799,Z5397,Z1799,Z1799⟩,⟨Z2634,(R (R Z6600 u64 64) u128 128),Z2634,Z2634⟩,⟨Z3566,(R (R Z7604 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3809,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1129,(R Z4790 u78 78),Z1129,Z1129⟩,⟨Z2022,(R Z5559 u109 109),Z2022,Z2022⟩,⟨(R (R u120 (R Z2906 u118 118) 120) u128 128),Z6961,(R (R u120 (R Z2906 u118 118) 120) u128 128),(R (R u120 (R Z2906 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4037 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,(R Z4889 u78 78),Z1347,Z1347⟩,⟨Z2209,Z5800,Z2209,Z2209⟩,⟨(R u121 Z3037 121),(R Z7184 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4328 u91 91),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1571,Z5296,Z1571,Z1571⟩,⟨(R u79 Z2445 79),(R (R Z6230 u64 64) u128 128),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3373,Z7447,Z3373,Z3373⟩⟩,⟨⟨Z859,Z4609,Z859,Z859⟩,⟨(R u4 Z1834 4),(R (R Z5423 u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2670,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2670,Z2670⟩,⟨Z3596,(R (R Z7657 u47 47) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R Z7723 u46 46),(R u1 Z18 1)⟩,⟨Z950,Z4666,Z950,Z950⟩,⟨(R u117 Z1900 117),(R Z5478 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2710 120),Z6783,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z206 65),Z3875,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z4815 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u120 Z2064 120),Z5656,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2934 121),(R Z7028 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z440,Z4234,Z440,Z440⟩,⟨(R u96 Z1431 96),(R Z5208 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2236,Z5840,Z2236,Z2236⟩,⟨Z3102,(R (R Z7264 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨(R u79 Z735 79),Z4374,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z5333,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R Z2501 u128 128),(R Z6438 u47 47),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3430,(R (R Z7500 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,(R (R Z7762 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z989 4),Z4702,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z5501 u91 91),Z1963,Z1963⟩,⟨(R u117 Z2745 117),Z6858,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u86 Z270 86),Z3938,(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1302,(R Z4847 u78 78),Z1302,Z1302⟩,⟨(R Z2105 u42 42),Z5722,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u57 Z2951 57),Z7076,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,Z4266,Z546,Z546⟩,⟨Z1472,Z5229,Z1472,Z1472⟩,⟨(R u106 Z2271 106),Z5970,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3203,Z7322,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z751 79),Z4410,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1750,Z5371,Z1750,Z1750⟩,⟨Z2582,(R (R Z6530 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3501,(R Z7576 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3784,(R (R (R Z7795 u47 47) u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R Z4775 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2007,Z5535,Z2007,Z2007⟩,⟨(R u53 Z2822 53),(R (R Z6916 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4004 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1328,(R Z4875 u78 78),Z1328,Z1328⟩,⟨(R u106 Z2179 106),Z5750,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u57 Z3002 57),(R Z7141 u46 46),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4305,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1527 96),Z5278,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2320 u46 46),Z6106,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3319,(R (R Z7392 u46 46) u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4533,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1813,Z5402,Z1813,Z1813⟩,⟨Z2648,(R (R Z6650 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3577,(R (R Z7626 u64 64) u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3835,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1146,(R Z4794 u78 78),Z1146,Z1146⟩,⟨Z2027,(R Z5565 u109 109),Z2027,Z2027⟩,⟨(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R Z6976 u88 88),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨Z387,(R Z4046 u78 78),Z387,Z387⟩,⟨Z1358,(R Z4895 u78 78),Z1358,Z1358⟩,⟨(R Z2215 u47 47),Z5809,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3066,(R Z7198 u46 46),Z3066,Z3066⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4344 u91 91),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u96 Z1583 96),Z5305,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2454,(R Z6280 u46 46),Z2454,Z2454⟩,⟨Z3384,(R (R Z7452 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R Z887 u22 22),Z4616,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1848 68),(R Z5428 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z6727 u46 46),Z2690,Z2690⟩,⟨Z3613,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z967 u91 91),Z4674,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u117 Z1913 117),(R (R Z5482 u91 91) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),Z6798,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3879,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1251 57),(R Z4820 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u120 Z2068 120),Z5677,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2938 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4244,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1436,(R (R Z5214 u91 91) u109 109),Z1436,Z1436⟩,⟨Z2240,Z5846,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7284 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),Z4388,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u1 Z1677 1),Z5339,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2506 u128 128),(R Z6454 u88 88),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3446,(R Z7510 u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3756,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1006 68),Z4721,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1973 u118 118),(R Z5508 u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u117 Z2750 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3970,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1310,(R Z4852 u78 78),Z1310,Z1310⟩,⟨(R u121 Z2123 121),(R Z5726 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2974 121),(R Z7091 u46 46),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4272,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1485,Z5234,Z1485,Z1485⟩,⟨Z2276,(R (R Z6028 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z3209 u118 118),(R (R Z7339 u46 46) u88 88),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u79 Z755 79),Z4416,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z5388,Z1765,Z1765⟩,⟨Z2601,(R Z6556 u46 46),Z2601,Z2601⟩,⟨Z3539,(R (R Z7587 u64 64) u128 128),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3792,(R (R Z7802 u64 64) u128 128),(R u4 Z151 4)⟩,⟨(R u86 Z1107 86),(R Z4779 u78 78),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z2011,Z5541,Z2011,Z2011⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6931 u64 64) u128 128),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4019 u78 78) u109 109),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1336,(R (R Z4880 u78 78) u109 109),Z1336,Z1336⟩,⟨(R u106 Z2183 106),(R Z5790 u109 109),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z3012 57),(R Z7160 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4311,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u86 Z1535 86),(R Z5285 u109 109),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2388,Z6130,Z2388,Z2388⟩,⟨Z3337,(R (R Z7422 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u96 Z804 96),Z4546,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1817,Z5410,Z1817,Z1817⟩,⟨Z2660,Z6682,Z2660,Z2660⟩,⟨Z3583,(R (R Z7639 u46 46) u88 88),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3841,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1172,(R (R Z4799 u78 78) u91 91),Z1172,Z1172⟩,⟨Z2032,Z5570,Z2032,Z2032⟩,⟨(R u57 Z2918 57),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4196 u91 91),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1367,(R Z4902 u78 78),Z1367,Z1367⟩,⟨Z2221,(R Z5817 u109 109),Z2221,Z2221⟩,⟨(R Z3075 u64 64),Z7217,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z657,(R Z4352 u91 91),Z657,Z657⟩,⟨(R u79 Z1593 79),Z5312,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6310,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3390,(R Z7465 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u86 Z897 86),(R Z4629 u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1857 68),(R Z5449 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2694,Z6733,Z2694,Z2694⟩,⟨Z3635,(R (R (R Z7682 u46 46) u47 47) u88 88),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7693 u46 46),(R u1 Z9 1)⟩,⟨Z917,(R Z4642 u109 109),Z917,Z917⟩,⟨(R u68 Z1864 68),(R Z5461 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2701,(R (R Z6747 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z175,Z3861,Z175,Z175⟩,⟨(R Z1179 u88 88),(R (R Z4806 u78 78) u91 91),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2053 u56 56),Z5579,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2927 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1404,Z5197,Z1404,Z1404⟩,⟨Z2226,(R Z5826 u109 109),Z2226,Z2226⟩,⟨Z3092,(R (R Z7247 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z666,(R Z4362 u91 91),Z666,Z666⟩,⟨(R u96 Z1638 96),(R Z5320 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2485,Z6362,Z2485,Z2485⟩,⟨Z3418,(R (R Z7473 u64 64) u128 128),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R (R Z7747 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z976 4),Z4686,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1948 u46 46),(R Z5489 u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),Z6831,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z228,Z3884,Z228,Z228⟩,⟨(R u121 Z1280 121),(R Z4838 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u120 Z2076 120),Z5692,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2943 121),Z7053,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4252,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1448,(R Z5220 u91 91),Z1448,Z1448⟩,⟨Z2259,Z5856,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7297,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z744 79),Z4398,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1706,Z5360,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R (R Z6489 u64 64) u88 88) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R (R Z7530 u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3763,(R Z7783 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1023,Z4730,Z1023,Z1023⟩,⟨Z1984,Z5526,Z1984,Z1984⟩,⟨(R u53 Z2761 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u79 Z316 79),(R Z3987 u78 78),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1316,(R Z4858 u78 78),Z1316,Z1316⟩,⟨(R u106 Z2169 106),Z5735,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2979 121),(R Z7124 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4290,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,Z5259,Z1499,Z1499⟩,⟨Z2285,Z6078,Z2285,Z2285⟩,⟨(R (R Z3235 u47 47) u64 64),Z7356,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z773,Z4501,Z773,Z773⟩,⟨Z1788,(R Z5394 u109 109),Z1788,Z1788⟩,⟨(R Z2611 u118 118),(R Z6588 u46 46),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3548,Z7598,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3801,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R (R (R u86 Z1125 86) u88 88) u118 118),(R Z4785 u78 78),(R (R (R u86 Z1125 86) u88 88) u118 118),(R (R (R u86 Z1125 86) u88 88) u118 118)⟩,⟨Z2018,Z5556,Z2018,Z2018⟩,⟨(R u117 Z2847 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4028 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1342,(R Z4886 u78 78),Z1342,Z1342⟩,⟨Z2193,Z5796,Z2193,Z2193⟩,⟨(R u121 Z3027 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z609,(R Z4321 u91 91),Z609,Z609⟩,⟨Z1564,Z5292,Z1564,Z1564⟩,⟨(R u79 Z2436 79),Z6194,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3355,Z7439,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z845 65),Z4600,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1828 4),(R Z5419 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2666,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2666,Z2666⟩,⟨Z3593,(R (R Z7649 u47 47) u88 88),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3675,(R Z7702 u47 47),(R u1 Z14 1)⟩,⟨Z938,Z4656,Z938,Z938⟩,⟨(R u53 Z1885 53),(R Z5474 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2706,(R Z6775 u46 46),Z2706,Z2706⟩⟩,⟨⟨(R u1 Z187 1),Z3868,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z4811 u78 78) u91 91),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2060,Z5586,Z2060,Z2060⟩,⟨(R u121 Z2931 121),(R (R Z7015 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4229,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1418,Z5205,Z1418,Z1418⟩,⟨Z2233,(R Z5835 u109 109),Z2233,Z2233⟩,⟨(R Z3099 u128 128),(R (R Z7256 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4367 u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5328,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2493,Z6414,Z2493,Z2493⟩,⟨Z3425,(R (R Z7483 u46 46) u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R (R Z7758 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u4 Z984 4),Z4697,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,(R Z5496 u91 91),Z1954,Z1954⟩,⟨(R u117 Z2742 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z254 u22 22),Z3906,(R Z254 u22 22),(R Z254 u22 22)⟩,⟨Z1294,(R Z4843 u78 78),Z1294,Z1294⟩,⟨(R u57 Z2097 57),Z5718,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),(R (R Z7067 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z526 79),Z4258,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1469,Z5226,Z1469,Z1469⟩,⟨(R Z2268 u42 42),Z5872,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z7306 u64 64) u128 128),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z748 79),Z4403,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1736 u42 42),Z5367,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2574,Z6494,Z2574,Z2574⟩,⟨Z3489,(R Z7567 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3780,(R (R Z7791 u46 46) u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z4770 u78 78),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2003 u47 47),Z5531,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2819 53),Z6902,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z330,(R Z3993 u78 78),Z330,Z330⟩,⟨Z1322,(R Z4871 u78 78),Z1322,Z1322⟩,⟨(R u106 Z2176 106),Z5742,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2999,(R Z7133 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),Z4301,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1510,Z5266,Z1510,Z1510⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z6098 u64 64) u128 128),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3260 u128 128),(R Z7366 u46 46),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z784 u32 32),Z4520,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1802,Z5398,Z1802,Z1802⟩,⟨Z2635,(R (R Z6626 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3568,Z7618,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3823,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1134,(R (R Z4791 u78 78) u109 109),Z1134,Z1134⟩,⟨Z2024,(R Z5561 u109 109),Z2024,Z2024⟩,⟨(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R Z6967 u46 46),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128),(R (R u120 (R (R Z2907 u88 88) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4040 u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1349,(R Z4891 u78 78),Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z5801,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z3039 121),(R (R Z7187 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z621 u15 15),(R Z4334 u91 91),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5297,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2446 79),(R (R Z6232 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3375,Z7448,Z3375,Z3375⟩⟩,⟨⟨Z864,Z4612,Z864,Z864⟩,⟨(R u4 Z1836 4),(R Z5424 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2680,(R (R Z6710 u64 64) u128 128),Z2680,Z2680⟩,⟨Z3601,(R (R (R Z7659 u64 64) u88 88) u128 128),Z3601,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R Z7724 u47 47),(R u65 Z20 65)⟩,⟨Z956,Z4668,Z956,Z956⟩,⟨(R u117 Z1903 117),(R Z5479 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2716,(R Z6789 u46 46),Z2716,Z2716⟩⟩,⟨⟨(R u65 Z207 65),Z3876,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z4817 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2065,Z5661,Z2065,Z2065⟩,⟨(R u121 Z2935 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z461,Z4236,Z461,Z461⟩,⟨(R u96 Z1432 96),(R Z5210 u91 91),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2237,Z5842,Z2237,Z2237⟩,⟨(R Z3103 u128 128),Z7265,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z736 79),Z4376,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1659,Z5335,Z1659,Z1659⟩,⟨Z2502,(R (R Z6446 u64 64) u128 128),Z2502,Z2502⟩,⟨Z3441,(R Z7501 u88 88),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,(R (R Z7763 u46 46) u47 47),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z990 4),Z4704,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1965,(R Z5502 u91 91),Z1965,Z1965⟩,⟨(R u117 Z2747 117),(R Z6859 u46 46),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3954,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1304,(R Z4848 u78 78),Z1304,Z1304⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5723,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2953 57),(R Z7079 u47 47),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4269,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1473,Z5230,Z1473,Z1473⟩,⟨(R u106 Z2272 106),Z5990,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R (R Z3205 u118 118) u128 128),Z7325,(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z752 79),Z4412,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1752 106),Z5372,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2583,(R (R Z6532 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3503,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3786,Z7797,(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R (R Z4776 u78 78) u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2008,Z5537,Z2008,Z2008⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6919,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4008 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1329,(R (R Z4876 u78 78) u109 109),Z1329,Z1329⟩,⟨(R u106 Z2180 106),Z5751,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z3003 57),(R (R Z7144 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4306,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 (R u86 Z1528 86) 96),Z5282,(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨(R Z2321 u47 47),Z6110,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3323,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z793 79),Z4541,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1814,Z5403,Z1814,Z1814⟩,⟨Z2649,(R (R Z6652 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3579,(R (R Z7627 u46 46) u47 47),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3837,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1151,(R Z4796 u78 78),Z1151,Z1151⟩,⟨Z2028,Z5566,Z2028,Z2028⟩,⟨(R u57 Z2914 57),(R Z6977 u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4048 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R Z4896 u78 78),Z1363,Z1363⟩,⟨Z2216,Z5814,Z2216,Z2216⟩,⟨Z3072,(R Z7199 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z653,(R Z4345 u91 91),Z653,Z653⟩,⟨(R u96 (R u79 Z1587 79) 96),Z5306,(R u96 (R u79 Z1587 79) 96),(R u96 (R u79 Z1587 79) 96)⟩,⟨Z2472,(R (R Z6290 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3385,(R Z7457 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z888,Z4620,Z888,Z888⟩,⟨(R u68 Z1851 68),(R Z5429 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2691 u56 56),(R Z6728 u47 47),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3620,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3706,(R Z7730 u47 47),(R u65 Z25 65)⟩,⟨(R Z968 u91 91),Z4681,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1924,(R (R Z5485 u91 91) u109 109),Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R Z6814 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3880,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1268 121),(R Z4821 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u120 Z2070 120),Z5678,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2939 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4245,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u96 Z1438 96),(R Z5215 u91 91),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2241,Z5850,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7286 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z740 79),(R Z4390 u109 109),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u65 Z1689 65),Z5352,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6466 u88 88),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3451,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3758,(R (R Z7768 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),Z4722,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u118 118),Z5521,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u117 Z2751 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z303 u15 15),(R Z3982 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1311,(R Z4853 u78 78),Z1311,Z1311⟩,⟨(R u121 Z2125 121),(R Z5727 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7106 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4280,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,Z5247,Z1495,Z1495⟩,⟨Z2278,(R Z6054 u88 88),Z2278,Z2278⟩,⟨Z3211,(R (R Z7340 u47 47) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z756 79),Z4418,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1770,Z5389,Z1770,Z1770⟩,⟨Z2602,Z6562,Z2602,Z2602⟩,⟨Z3540,Z7588,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3795,(R (R Z7811 u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u86 Z1108 86),(R Z4781 u78 78),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2012,(R Z5551 u109 109),Z2012,Z2012⟩,⟨(R u117 Z2843 117),(R Z6934 u88 88),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4020 u78 78) u109 109),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1337,(R (R Z4881 u78 78) u109 109),Z1337,Z1337⟩,⟨(R u106 Z2185 106),(R Z5791 u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u57 Z3013 57),(R (R Z7162 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z595,Z4312,Z595,Z595⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5286 u109 109),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨(R u106 Z2391 106),(R Z6158 u47 47),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3341,(R Z7428 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z811,Z4547,Z811,Z811⟩,⟨Z1818,Z5411,Z1818,Z1818⟩,⟨Z2661,(R (R Z6686 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3585,(R (R Z7640 u47 47) u88 88),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3854,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1175,(R (R Z4801 u78 78) u91 91),Z1175,Z1175⟩,⟨Z2035,Z5571,Z2035,Z2035⟩,⟨(R u57 Z2920 57),(R Z6989 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4198,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1394,(R Z4903 u78 78),Z1394,Z1394⟩,⟨Z2222,(R Z5818 u109 109),Z2222,Z2222⟩,⟨(R Z3077 u64 64),(R (R Z7226 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z658,(R Z4357 u91 91),Z658,Z658⟩,⟨Z1594,(R Z5313 u91 91),Z1594,Z1594⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6336 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3412,(R (R Z7467 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨(R u86 Z901 86),(R Z4632 u109 109),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1859 68),(R Z5453 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2697 120),Z6734,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3637,(R (R (R (R Z7684 u46 46) u64 64) u88 88) u128 128),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3651,(R Z7694 u47 47),(R u1 Z11 1)⟩,⟨Z922,(R Z4644 u109 109),Z922,Z922⟩,⟨Z1871,(R Z5462 u91 91),Z1871,Z1871⟩,⟨(R u120 Z2703 120),(R Z6760 u46 46),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u1 Z176 1),Z3862,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1180 u88 88),(R (R Z4807 u78 78) u91 91),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2055 u56 56),Z5580,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2928 57),(R Z7005 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4222 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,Z5199,Z1409,Z1409⟩,⟨Z2228,(R Z5829 u109 109),Z2228,Z2228⟩,⟨Z3093,Z7248,Z3093,Z3093⟩⟩,⟨⟨Z669,(R Z4364 u91 91),Z669,Z669⟩,⟨(R u96 Z1644 96),(R Z5324 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2487,(R (R Z6398 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3420,Z7474,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7751 u47 47),(R u65 Z31 65)⟩,⟨(R u4 Z978 4),Z4689,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1949 u46 46),(R Z5491 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),(R Z6835 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z249 u22 22),Z3885,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨(R Z1282 u91 91),(R Z4840 u78 78),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2078,Z5706,Z2078,Z2078⟩,⟨(R u121 Z2944 121),Z7058,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4253 u91 91),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1449,(R Z5221 u91 91),Z1449,Z1449⟩,⟨Z2261,Z5862,Z2261,Z2261⟩,⟨Z3158,Z7301,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z745 79),Z4400,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5362,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3470,(R Z7542 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3764,(R Z7784 u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),Z4732,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1990,Z5527,Z1990,Z1990⟩,⟨Z2806,(R Z6897 u46 46),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z321 79),(R Z3988 u78 78),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1317,(R (R Z4868 u78 78) u109 109),Z1317,Z1317⟩,⟨(R u106 Z2173 106),Z5736,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u106 Z2980 106) 121),(R (R Z7127 u64 64) u128 128),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4291,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1500,(R Z5260 u109 109),Z1500,Z1500⟩,⟨Z2287,(R Z6086 u46 46),Z2287,Z2287⟩,⟨(R Z3237 u47 47),Z7357,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4502,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1789,(R Z5395 u109 109),Z1789,Z1789⟩,⟨Z2613,Z6594,Z2613,Z2613⟩,⟨Z3550,(R Z7601 u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3803,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4787 u78 78),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2020,Z5557,Z2020,Z2020⟩,⟨(R u117 Z2848 117),(R Z6956 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4029 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1344,(R Z4887 u78 78),Z1344,Z1344⟩,⟨Z2198,Z5797,Z2198,Z2198⟩,⟨(R u121 Z3028 121),Z7175,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z618,(R Z4324 u91 91),Z618,Z618⟩,⟨Z1566,Z5293,Z1566,Z1566⟩,⟨(R u79 Z2437 79),(R Z6222 u47 47),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3357,(R Z7441 u47 47),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z849 65),Z4601,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R Z5420 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2668,(R Z6702 u47 47),Z2668,Z2668⟩,⟨Z3594,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3677,(R (R Z7704 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z940,Z4662,Z940,Z940⟩,⟨(R u53 Z1888 53),(R Z5475 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2707,(R (R Z6778 u64 64) u128 128),Z2707,Z2707⟩⟩,⟨⟨(R u1 Z193 1),Z3873,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R Z4812 u78 78) u91 91),(R (R (R Z1208 u22 22) u32 32) u56 56),(R (R (R Z1208 u22 22) u32 32) u56 56)⟩,⟨Z2061,Z5654,Z2061,Z2061⟩,⟨(R u121 Z2932 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4230,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1419 u32 32),Z5206,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2234,(R Z5836 u109 109),Z2234,Z2234⟩,⟨(R Z3100 u128 128),(R Z7261 u46 46),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4368 u91 91),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R (R u96 (R Z1656 u88 88) 96) u128 128),Z5329,(R (R u96 (R Z1656 u88 88) 96) u128 128),(R (R u96 (R Z1656 u88 88) 96) u128 128)⟩,⟨Z2495,Z6422,Z2495,Z2495⟩,⟨Z3427,(R (R (R Z7485 u46 46) u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R Z7759 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z986 4),Z4698,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1959,(R Z5497 u91 91),Z1959,Z1959⟩,⟨(R u117 Z2743 117),(R Z6852 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u86 Z257 86),(R Z3914 u91 91),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨Z1299,(R Z4844 u78 78),Z1299,Z1299⟩,⟨(R u57 Z2100 57),Z5719,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2948 57),Z7071,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4260,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1470,(R Z5227 u109 109),Z1470,Z1470⟩,⟨(R u106 Z2269 106),Z5958,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7320 u88 88),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z749 79),Z4404,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u106 Z1743 106),Z5368,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2576,Z6498,Z2576,Z2576⟩,⟨Z3495,(R (R Z7574 u46 46) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3782,(R Z7792 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4772 u78 78),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2004,Z5533,Z2004,Z2004⟩,⟨(R u53 Z2820 53),Z6904,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,(R Z3996 u78 78),Z334,Z334⟩,⟨Z1325,(R Z4873 u78 78),Z1325,Z1325⟩,⟨(R u106 Z2177 106),Z5745,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z3000 57),(R Z7134 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4302,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1519,Z5267,Z1519,Z1519⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6099 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R Z3261 u128 128),(R (R Z7387 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4528,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1805,Z5400,Z1805,Z1805⟩,⟨Z2639,(R Z6642 u47 47),Z2639,Z2639⟩,⟨Z3570,(R (R Z7622 u64 64) u128 128),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3830,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u68 Z164 68)⟩,⟨Z1135,(R Z4792 u78 78),Z1135,Z1135⟩,⟨Z2025,(R Z5563 u109 109),Z2025,Z2025⟩,⟨(R u120 (R (R Z2908 u88 88) u118 118) 120),(R Z6968 u47 47),(R u120 (R (R Z2908 u88 88) u118 118) 120),(R u120 (R (R Z2908 u88 88) u118 118) 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4041 u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1352,(R Z4892 u78 78),Z1352,Z1352⟩,⟨(R Z2212 u47 47),Z5804,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3050 u91 91),Z7191,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4336 u91 91),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1581 96),Z5300,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u79 Z2447 79),Z6234,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3376,(R Z7449 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z873,Z4613,Z873,Z873⟩,⟨(R u4 Z1837 4),(R Z5425 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2681,Z6716,Z2681,Z2681⟩,⟨Z3609,(R Z7662 u88 88),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R (R Z7726 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z964 u91 91),Z4672,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u117 Z1907 117),(R Z5480 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2721 53),(R Z6790 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3877,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R (R Z4818 u78 78) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2066 120),Z5662,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z2936 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4241,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 Z1433 96),(R Z5211 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2238,Z5844,Z2238,Z2238⟩,⟨(R Z3104 u128 128),Z7278,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u79 Z737 79),Z4378,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u1 Z1663 1),Z5337,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2503 u128 128),(R (R Z6448 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3443,(R (R Z7508 u46 46) u88 88),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3739,(R (R (R Z7765 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z999 68),Z4705,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1968,(R Z5506 u91 91),Z1968,Z1968⟩,⟨(R u117 Z2748 117),Z6861,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3963,Z281,Z281⟩,⟨Z1305,(R Z4850 u78 78),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5724,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2955 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4270,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1476,Z5232,Z1476,Z1476⟩,⟨Z2274,(R Z6018 u47 47),Z2274,Z2274⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z7328 u46 46),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u79 Z753 79),Z4413,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u106 Z1755 106),(R Z5382 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2584,Z6534,Z2584,Z2584⟩,⟨Z3505,Z7578,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3787,Z7798,(R u4 Z148 4)⟩,⟨(R u117 Z1067 117),(R Z4777 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2009,Z5539,Z2009,Z2009⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6928 u46 46),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4016 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1331,(R (R Z4877 u78 78) u109 109),Z1331,Z1331⟩,⟨(R u106 Z2181 106),Z5752,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z3010 57),Z7145,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4309,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1530 96),Z5283,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u106 Z2385 106),Z6114,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3331,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4542,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1815,Z5407,Z1815,Z1815⟩,⟨Z2658,(R (R Z6670 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3581,(R (R (R Z7629 u46 46) u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3839,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1153,(R Z4797 u78 78),Z1153,Z1153⟩,⟨Z2029,Z5567,Z2029,Z2029⟩,⟨(R u57 Z2916 57),(R (R Z6978 u46 46) u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4190,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,(R Z4897 u78 78),Z1364,Z1364⟩,⟨Z2219,Z5815,Z2219,Z2219⟩,⟨(R Z3073 u64 64),(R (R Z7201 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z654,(R Z4346 u91 91),Z654,Z654⟩,⟨(R u96 Z1588 96),Z5310,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6292 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3386,(R (R Z7460 u64 64) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R u86 Z891 86),(R Z4624 u109 109),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1853 68),(R Z5430 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2692 u56 56),(R (R Z6730 u64 64) u128 128),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3632,(R (R Z7679 u47 47) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3719,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R Z969 u91 91),Z4682,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,(R (R Z5486 u91 91) u109 109),Z1937,Z1937⟩,⟨(R u53 Z2726 53),(R (R Z6825 u46 46) u88 88),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3881,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1270 121),(R Z4823 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2071,Z5679,Z2071,Z2071⟩,⟨(R u121 Z2940 121),Z7038,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4246,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u96 Z1439 96),(R Z5216 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2242,Z5851,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7287 u46 46) u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z741 79),(R Z4392 u109 109),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u65 Z1692 65),(R Z5355 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6470 u88 88),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3454,(R Z7518 u46 46),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z88,Z3759,(R Z7772 u46 46),Z88⟩,⟨(R u68 Z1012 68),Z4724,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1975 u118 118),Z5523,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R u117 Z2752 117) u118 118),(R (R Z6878 u46 46) u47 47),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R Z306 u15 15),(R Z3984 u78 78),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1312,(R Z4854 u78 78),Z1312,Z1312⟩,⟨(R u106 Z2163 106),(R Z5729 u109 109),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2976 121),(R (R Z7114 u46 46) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4281 u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,Z5249,Z1496,Z1496⟩,⟨(R u106 Z2280 106),Z6058,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R (R Z7342 u64 64) u88 88) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u79 Z757 79),Z4420,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1773,(R Z5390 u109 109),Z1773,Z1773⟩,⟨(R Z2607 u118 118),(R (R Z6566 u64 64) u128 128),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3545,(R Z7593 u46 46),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3797,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u86 Z1110 86),(R Z4782 u78 78),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2013,Z5552,Z2013,Z2013⟩,⟨(R u117 Z2844 117),Z6940,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4024 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1338,(R (R Z4882 u78 78) u109 109),Z1338,Z1338⟩,⟨(R u106 Z2186 106),(R Z5793 u109 109),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u57 Z3014 57),(R Z7164 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z599,(R Z4313 u91 91),Z599,Z599⟩,⟨(R u96 Z1539 96),(R Z5289 u109 109),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6166 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3351,(R Z7429 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),Z4548,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1822 4),Z5415,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2662,(R (R Z6688 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3586,(R Z7641 u88 88),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3858,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1176 u88 88),(R (R Z4802 u78 78) u91 91),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2039,Z5572,Z2039,Z2039⟩,⟨(R u57 Z2921 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4200,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1397,(R Z5193 u91 91),Z1397,Z1397⟩,⟨Z2223,(R Z5820 u109 109),Z2223,Z2223⟩,⟨Z3086,(R (R (R Z7237 u64 64) u88 88) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z660,(R Z4358 u91 91),Z660,Z660⟩,⟨(R u79 Z1595 79),(R Z5315 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2481,(R Z6338 u47 47),Z2481,Z2481⟩,⟨Z3413,Z7468,Z3413,Z3413⟩⟩,⟨⟨(R u86 Z903 86),(R Z4637 u109 109),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u68 Z1860 68),(R Z5455 u91 91),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2698 120),Z6738,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3639,(R (R (R (R Z7686 u47 47) u64 64) u88 88) u128 128),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31437 ok31437)
