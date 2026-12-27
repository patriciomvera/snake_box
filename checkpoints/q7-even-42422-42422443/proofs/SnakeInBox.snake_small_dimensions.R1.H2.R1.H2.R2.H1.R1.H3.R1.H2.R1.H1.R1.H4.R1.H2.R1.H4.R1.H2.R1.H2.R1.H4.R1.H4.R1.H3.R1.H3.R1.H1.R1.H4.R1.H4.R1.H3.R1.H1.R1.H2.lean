import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s28856 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3441021) (lf 155653) (lf 155653)) (node (lf 3825541159) (lf 113256409186332) (lf 3825541159) (lf 3825541159)) (node (lf 5167947789) (lf 9372062995410194464846) (lf 5167947789) (lf 5167947789)) (node (lf 2023669) (lf 140750105968652) (lf 2023669) (lf 2023669))) (node (node (lf 1006739467) (lf 963869282075574277) (lf 1006739467) (lf 1006739467)) (node (lf 97318524477583) (lf 1008900882047959084) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232775720983) (lf 124807187365900) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 1153018271562596372) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 801725406134829203) (lf 1135020364855738446) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 135252279705766) (lf 9298077846437966217268) (lf 135252279705766) (lf 135252279705766)) (node (lf 69825498701903) (lf 1022407286104293408) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 1153040262600785952) (lf 3211543) (lf 3211543))) (node (node (lf 10478164980977407000588) (lf 1144040758115811430) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1153024871049330848) (lf 1116994970223247418) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 136355080093896) (lf 124809065988158) (lf 136355080093896) (lf 136355080093896)) (node (lf 3162439) (lf 1044936275599802424) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 102258473926661) (lf 1335431) (lf 1335431)) (node (lf 15637815465) (lf 1117015860944044060) (lf 15637815465) (lf 15637815465)) (node (lf 6375989319) (lf 1144031961552912470) (lf 6375989319) (lf 6375989319)) (node (lf 16712114357) (lf 1153003977508569102) (lf 16712114357) (lf 16712114357))) (node (node (lf 81000833945388945089052676) (lf 1135006071204577332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 9150395804158429397038) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135254360244374) (lf 124807187382286) (lf 135254360244374) (lf 135254360244374)) (node (lf 14093884496544902529086) (lf 846764700942467094) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14429659287) (lf 1117010364258517078) (lf 14429659287) (lf 14429659287)) (node (lf 1515689) (lf 9150593965840568942644) (lf 1515689) (lf 1515689)) (node (lf 141302345474265) (lf 103365099675684) (lf 141302345474265) (lf 141302345474265)) (node (lf 3277089) (lf 103365099634724) (lf 3277089) (lf 3277089))) (node (node (lf 1297089471455658008) (lf 963864884028997660) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 56630687948871) (lf 9150548943038434689100) (lf 56630687948871) (lf 56630687948871)) (node (lf 1958091) (lf 1044959922884509788) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 17181409374) (lf 3277145) (lf 3277145)))) (node (node (node (lf 188423) (lf 138547391594524) (lf 188423) (lf 188423)) (node (lf 12550758539) (lf 1144050653250650140) (lf 12550758539) (lf 12550758539)) (node (lf 7584096335) (lf 9372063005305799114848) (lf 7584096335) (lf 7584096335)) (node (lf 17114783959) (lf 1153022669206519822) (lf 17114783959) (lf 17114783959))) (node (node (lf 11745222795) (lf 102263641997370) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 8486430111093989425198) (lf 12148170899) (lf 12148170899)) (node (lf 136903762043033) (lf 1022424877485293588) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249050849) (lf 1153018271965249562) (lf 17249050849) (lf 17249050849))) (node (node (lf 10268893333) (lf 1117015860944044037) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 7896125300132025040954) (lf 103916399648923) (lf 103916399648923)) (node (lf 57731139018789) (lf 1022418282294476848) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506477) (lf 140748629196838) (lf 3506477) (lf 3506477))) (node (node (lf 8338730055520019054755) (lf 1135002771930857500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 598087) (lf 9371981929517390020684) (lf 598087) (lf 598087)) (node (lf 7315497005) (lf 1153002877862707212) (lf 7315497005) (lf 7315497005)) (node (lf 3457381) (lf 140751984640088) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1187975) (lf 1116987273641295877) (lf 1187975) (lf 1187975)) (node (lf 6936768500368374268044) (lf 918828889500385324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16443449541) (lf 9372063008604333998182) (lf 16443449541) (lf 16443449541)) (node (lf 136905641238745) (lf 6789077440436839301140) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805715087) (lf 1135019265209892940) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 1144009971320258606) (lf 103916265447573) (lf 103916265447573)) (node (lf 68725987057693) (lf 1022438071759241238) (lf 68725987057693) (lf 68725987057693)) (node (lf 3244301) (lf 8560118000500578123808) (lf 3244301) (lf 3244301))) (node (node (lf 12550627467) (lf 136348368306276) (lf 12550627467) (lf 12550627467)) (node (lf 174830805049390) (lf 963872582355566650) (lf 174830805049390) (lf 174830805049390)) (node (lf 9076870068535266394278) (lf 1044959920468590648) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326265) (lf 1153030368069730352) (lf 3326265) (lf 3326265))) (node (node (lf 1368103) (lf 1008908577555300380) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 1008919573745631310) (lf 5302231115) (lf 5302231115)) (node (lf 17114718439) (lf 8117306059743079727116) (lf 17114718439) (lf 17114718439)) (lf 3457393)))) (node (node (node (node (lf 548871) (lf 3359103) (lf 548871) (lf 548871)) (node (lf 7046766629) (lf 1135020364117164060) (lf 7046766629) (lf 7046766629)) (node (lf 112713566560397) (lf 9150593984532266614870) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023603) (lf 1153029266142167052) (lf 2023603) (lf 2023603))) (node (node (lf 10403029131) (lf 1008905281637974068) (lf 10403029131) (lf 10403029131)) (node (lf 1071953480082866342) (lf 94565517000748) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 52232641372183) (lf 1022438071088152588) (lf 52232641372183) (lf 52232641372183)) (node (lf 141304224719069) (lf 103364025630740) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10182728842672787832836) (lf 1008923970718318597) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135251876954262) (lf 927840485996347444) (lf 135251876954262) (lf 135251876954262)) (node (lf 1576329145188270158) (lf 103364831240224) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326231) (lf 140748226543648) (lf 3326231) (lf 3326231))) (node (node (lf 10805764239) (lf 138546787516421) (lf 10805764239) (lf 10805764239)) (node (lf 13624729795) (lf 9372062984415078187066) (lf 13624729795) (lf 13624729795)) (node (lf 1117020816129196200) (lf 124807723860036) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3342663) (lf 127555966140478) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597603) (lf 117656670355484) (lf 1597603) (lf 1597603)) (node (lf 3959791659) (lf 7517011996) (lf 3959791659) (lf 3959791659)) (node (lf 52232104534087) (lf 1035951066443448416) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023543) (lf 1153009475066789902) (lf 2023543) (lf 2023543))) (node (node (lf 112711552868493) (lf 918836587491065914) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702697) (lf 8264979110216524578862) (lf 11879702697) (lf 11879702697)) (node (lf 66526426882073) (lf 1044959917650018318) (lf 66526426882073) (lf 66526426882073)) (node (lf 141304358953199) (lf 1153011674626949142) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1761431) (lf 1144031962022789206) (lf 1761431) (lf 1761431)) (node (lf 12416622761) (lf 98963563511860) (lf 12416622761) (lf 12416622761)) (node (lf 140752589652184) (lf 1022425978070679588) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260709) (lf 140748494979108) (lf 3260709) (lf 3260709))) (node (node (lf 1319065) (lf 1135001672419213340) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 8486511192379956658252) (lf 127007486189767) (lf 127007486189767)) (node (lf 1663147) (lf 140753059471464) (lf 1663147) (lf 1663147)) (node (lf 3244381) (lf 1044956066809086014) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1237127) (lf 139646432673799) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 9297942734051098345516) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6510190609) (lf 1135033558256894052) (lf 6510190609) (lf 6510190609)) (node (lf 2023639) (lf 78071634313230) (lf 2023639) (lf 2023639))) (node (node (lf 1187857) (lf 1144016568860000314) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 9371873826633658515502) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930377) (lf 124804502634516) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227907) (lf 140747823628314) (lf 3227907) (lf 3227907))) (node (node (lf 10805780629) (lf 1135030259721961477) (lf 10805780629) (lf 10805780629)) (node (lf 846779546229620890) (lf 9150503897146556252218) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 107598678076771388835266596) (lf 1022435874480783408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244337) (lf 8560118009296671146032) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 927840484519739420) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5973286981) (lf 9298276018015710412876) (lf 5973286981) (lf 5973286981)) (node (lf 138554371571884) (lf 846761401736445964) (lf 138554371571884) (lf 138554371571884)) (node (lf 3424615) (lf 1153049062720471132) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1187973) (lf 918829990421299246) (lf 1187973) (lf 1187973)) (node (lf 8707709974640019669132) (lf 927836087949836332) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16443482261) (lf 1144052852273938544) (lf 16443482261) (lf 16443482261)) (node (lf 141303956054201) (lf 6125039689778361270292) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 11879587985) (lf 1008919575154917454) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759972) (lf 1135002771931398190) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843421) (lf 1022405086678351898) (lf 1843421) (lf 1843421)) (node (lf 3211535) (lf 972880884343177248) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 139646433263621) (lf 18143888236565) (lf 18143888236565)) (node (lf 12685025441) (lf 1008908577824047162) (lf 12685025441) (lf 12685025441)) (node (lf 66527500755045) (lf 124807724630084) (lf 66527500755045) (lf 66527500755045)) (node (lf 3506491) (lf 140749300285488) (lf 3506491) (lf 3506491))) (node (node (lf 10847144907794593103878) (lf 1135009369000722460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13758980291) (lf 1035941170838798414) (lf 13758980291) (lf 13758980291)) (node (lf 17114718383) (lf 6789194529629104635916) (lf 17114718383) (lf 17114718383)) (lf 3473779)))) (node (node (node (node (lf 548883) (lf 3473791) (lf 548883) (lf 548883)) (node (lf 11342766245) (lf 1035945568885194780) (lf 11342766245) (lf 11342766245)) (node (lf 990904631520952460) (lf 1117010363385938006) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8389599349) (lf 5903624714399380570126) (lf 8389599349) (lf 8389599349))) (node (node (lf 11476787339) (lf 1035926877187244037) (lf 11476787339) (lf 11476787339)) (node (lf 1071952929991475342) (lf 1035922479812231212) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804250415303) (lf 1022398488803180558) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104127525053) (lf 140750106034196) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12147925139) (lf 117654455762949) (lf 12147925139) (lf 12147925139)) (node (lf 1405154423310975000) (lf 9298086853637220974644) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 6510338137) (lf 1022435873407041568) (lf 6510338137) (lf 6510338137)) (node (lf 3277083) (lf 846773497975144484) (lf 3277083) (lf 3277083))) (node (node (lf 10738679958) (lf 139646433361927) (lf 10738679958) (lf 10738679958)) (node (lf 97926681079912863791333380) (lf 927853680941187148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909355) (lf 1022438074980466758) (lf 909355) (lf 909355)) (node (lf 3211601) (lf 108864268386374) (lf 3211601) (lf 3211601)))) (node (node (node (lf 303109) (lf 123151744991239) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 126451354222620) (lf 11745468587) (lf 11745468587)) (node (lf 130855776895174) (lf 1035951067114553440) (lf 130855776895174) (lf 130855776895174)) (node (lf 8523800679) (lf 747675609777618958) (lf 8523800679) (lf 8523800679))) (node (node (lf 918828891648401540) (lf 1008908577555300357) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 797232803100295312) (lf 7600977388355065577518) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12691900407449987383320) (lf 1022405086275698708) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17181958382) (lf 990895282181603350) (lf 17181958382) (lf 17181958382))) (node (node (lf 3825410071) (lf 123154362826848) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 9150620987438333214772) (lf 1531963) (lf 1531963)) (node (lf 140752589619360) (lf 140752723410980) (lf 140752589619360) (lf 140752589619360)) (node (lf 3211559) (lf 8560081975002093977638) (lf 3211559) (lf 3211559))) (node (node (lf 15100813457) (lf 918829986595848220) (lf 15100813457) (lf 15100813457)) (node (lf 127008023109831) (lf 1035940071327170636) (lf 127008023109831) (lf 127008023109831)) (node (lf 8389533805) (lf 639588117061419020) (lf 8389533805) (lf 8389533805)) (node (lf 3277151) (lf 1153042464039993412) (lf 3277151) (lf 3277151)))) (node (node (node (lf 204805) (lf 927836090164428844) (lf 204805) (lf 204805)) (node (lf 103915728511147) (lf 9297969755648862617644) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396716463577138528272) (lf 139646433362020) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 13872496543863466164312) (lf 882783598598979598) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 139279) (lf 112156897542149) (lf 139279) (lf 139279)) (node (lf 11363716797751741530148) (lf 9298122879135705120814) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1802442) (lf 1022405086409916438) (lf 1802442) (lf 1802442)) (node (lf 3178761) (lf 1153049058291286042) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 1144037459580928096) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 8265069188806141919290) (lf 16980091067) (lf 16980091067)) (node (lf 108202919607636519910162470) (lf 140752723509296) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3424565) (lf 103365904941104) (lf 3424565) (lf 3424565))) (node (node (lf 95119098552483) (lf 1035926877187244060) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159881) (lf 963883576666538062) (lf 7047159881) (lf 7047159881)) (node (lf 7584211023) (lf 6789122472035066576908) (lf 7584211023) (lf 7584211023)) (lf 3359083))) (node (node (node (lf 1253521) (lf 95666438012974) (lf 1253521) (lf 1253521)) (node (lf 26941189316623) (lf 9298086849239174463532) (lf 26941189316623) (lf 26941189316623)) (node (lf 134155184308372) (lf 1022399588180606988) (lf 134155184308372) (lf 134155184308372)) (node (lf 9445854497302812229816) (lf 720657308400746516) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1812111379) (lf 1035941172919189582) (lf 1812111379) (lf 1812111379)) (node (lf 12416606375) (lf 9372080992216517935150) (lf 12416606375) (lf 12416606375)) (node (lf 2072797) (lf 103364428587034) (lf 2072797) (lf 2072797)) (node (lf 3326223) (lf 140750106132512) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069845) (lf 126452763590758) (lf 51129237069845) (lf 51129237069845)) (node (lf 17248493745) (lf 9298167921729048674362) (lf 17248493745) (lf 17248493745)) (node (lf 62129454243913) (lf 120958896332892) (lf 62129454243913) (lf 62129454243913)) (node (lf 3350935) (lf 990895284463304760) (lf 3350935) (lf 3350935))) (node (node (lf 15503532199) (lf 112156897542172) (lf 15503532199) (lf 15503532199)) (node (lf 1695947) (lf 1035941171509903438) (lf 1695947) (lf 1695947)) (node (lf 13577312605488510992432) (lf 846777894411108364) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 95666437472284) (lf 1335429) (lf 1335429)) (node (lf 11879653541) (lf 1144031961552699420) (lf 11879653541) (lf 11879653541)) (node (lf 1062970472097415308) (lf 9298194958719975735382) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8389566517) (lf 8559955861018387841038) (lf 8389566517) (lf 8389566517))) (node (node (lf 7453250302387237781643) (lf 1116991672560844852) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672337) (lf 7896017207143898185774) (lf 62125695672337) (lf 62125695672337)) (node (lf 135254427492550) (lf 1022407284896333838) (lf 135254427492550) (lf 135254427492550)) (node (lf 1153060608667254972) (lf 140747421237268) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10256777027746147745798) (lf 1035945571099918422) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1405189058262794264) (lf 9298122882434240004148) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555800609) (lf 140752723378208) (lf 53332555800609) (lf 53332555800609)) (node (lf 3490077) (lf 8560118002699601379364) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 1144050653720461432) (lf 1318945) (lf 1318945)) (node (lf 918844288368394372) (lf 8265105227498765598796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941731) (lf 124809066037336) (lf 1941731) (lf 1941731)) (node (lf 3424599) (lf 140751985410136) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1351813) (lf 7516422149) (lf 1351813) (lf 1351813)) (node (lf 11745452195) (lf 136347495825436) (lf 11745452195) (lf 11745452195)) (node (lf 130855776862350) (lf 1117015860944175200) (lf 130855776862350) (lf 130855776862350)) (node (lf 16712130791) (lf 8560081961807954444302) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723237347941498886) (lf 1035930177802911802) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 3959840787) (lf 9150503890549486485550) (lf 3959840787) (lf 3959840787)) (node (lf 14564384921) (lf 1022418280415428628) (lf 14564384921) (lf 14564384921)) (node (lf 17249067257) (lf 140747555454998) (lf 17249067257) (lf 17249067257))) (node (node (lf 5972893717) (lf 123152819290117) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957909018) (lf 1144013269855240244) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 811043) (lf 1022425978204897318) (lf 811043) (lf 811043)) (node (lf 3375405) (lf 91265773846566) (lf 3375405) (lf 3375405))) (node (node (lf 12013838499) (lf 95664222879772) (lf 12013838499) (lf 12013838499)) (node (lf 8486466157489772093574) (lf 1144026463994675276) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7315693645) (lf 5903624713299868942348) (lf 7315693645) (lf 7315693645)) (node (lf 3514795) (lf 990900775981645894) (lf 3514795) (lf 3514795)))) (node (node (node (lf 335897) (lf 94567060504620) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 9297996777246626889772) (lf 130304007577765) (lf 130304007577765)) (node (lf 5839151123) (lf 1117019159479058534) (lf 5839151123) (lf 5839151123)) (node (lf 141303956299993) (lf 1153042460416114702) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 3288604689) (lf 112159112429644) (lf 3288604689) (lf 3288604689)) (node (lf 101716973740181) (lf 1008901981559586862) (lf 101716973740181) (lf 101716973740181)) (node (lf 1654938) (lf 124807187447830) (lf 1654938) (lf 1654938)) (node (lf 3293449) (lf 792721501656055840) (lf 3293449) (lf 3293449))) (node (node (lf 1270046982634954770) (lf 126452763508836) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 139100905971885) (lf 9298086856935755857978) (lf 139100905971885) (lf 139100905971885)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211577) (lf 7969876242132420296752) (lf 3211577) (lf 3211577))) (node (node (lf 774711505958748292) (lf 1144013269854748700) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14564270277) (lf 9298122896727891165262) (lf 14564270277) (lf 14564270277)) (node (lf 7449927727) (lf 1153009474932572172) (lf 7449927727) (lf 7449927727)) (lf 3285391))) (node (node (node (lf 1646745) (lf 1144009971924451374) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169894) (lf 963864885774172204) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232775721043) (lf 1022408384273760268) (lf 52232775721043) (lf 52232775721043)) (node (lf 1024123) (lf 6493992585651732906004) (lf 1024123) (lf 1024123))) (node (node (lf 10403094675) (lf 113258758275150) (lf 10403094675) (lf 10403094675)) (node (lf 16577405079) (lf 7600977391653600460852) (lf 16577405079) (lf 16577405079)) (node (lf 139103322218701) (lf 1022435873004388378) (lf 139103322218701) (lf 139103322218701)) (node (lf 3277077) (lf 1153029267484344352) (lf 3277077) (lf 3277077))) (node (node (lf 51129505521677) (lf 1117019159478976519) (lf 51129505521677) (lf 51129505521677)) (node (lf 140750106329264) (lf 1144016568390025274) (lf 140750106329264) (lf 140750106329264)) (node (lf 66527500738601) (lf 127558584074344) (lf 66527500738601) (lf 66527500738601)) (node (lf 3227973) (lf 140749836894264) (lf 3227973) (lf 3227973))) (node (node (lf 8486285992611741450374) (lf 1135019264605519900) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 1117005965339525198) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 891816089708183564) (lf 974947) (lf 974947)) (lf 3219847))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 548869) (lf 548869)) (node (lf 7046766631) (lf 1035941170838618140) (lf 7046766631) (lf 7046766631)) (node (lf 6241755149) (lf 9372081009808703979598) (lf 6241755149) (lf 6241755149)) (node (lf 2007267) (lf 76972122685452) (lf 2007267) (lf 2007267))) (node (node (lf 1812045835) (lf 963869285229969460) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 9150593961442522431532) (lf 131403519221927) (lf 131403519221927)) (node (lf 65426915254343) (lf 1022424876948422668) (lf 65426915254343) (lf 65426915254343)) (node (lf 1711436586065756252) (lf 846777894947979284) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1220629) (lf 1144027563506122757) (lf 1220629) (lf 1220629)) (node (lf 135252279705750) (lf 9371864822732938641460) (lf 135252279705750) (lf 135252279705750)) (node (lf 69825364418639) (lf 1022408385615937568) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227927) (lf 8560280130087163756576) (lf 3227927) (lf 3227927))) (node (node (lf 10478164982626875768844) (lf 1144040757645852679) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1597507) (lf 1135009369001164858) (lf 1597507) (lf 1597507)) (node (lf 136355080093864) (lf 127558583386174) (lf 136355080093864) (lf 136355080093864)) (node (lf 3211591) (lf 140749837156408) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 112155286536199) (lf 1204363) (lf 1204363)) (node (lf 15637881001) (lf 1135030259721961500) (lf 15637881001) (lf 15637881001)) (node (lf 5302181903) (lf 9298276023513268551766) (lf 5302181903) (lf 5302181903)) (node (lf 2072821) (lf 6125039686479826386958) (lf 2072821) (lf 2072821))) (node (node (lf 81000834017446539126980612) (lf 1144013269854748677) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795094032) (lf 9297969756748374245422) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 1022424877082640398) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 720658407912374294) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14429659287) (lf 1117010364392734806) (lf 14429659287) (lf 14429659287)) (node (lf 1515673) (lf 9298167918430513791028) (lf 1515673) (lf 1515673)) (node (lf 123709890961569) (lf 124807187562532) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326241) (lf 140750106165284) (lf 3326241) (lf 3326241))) (node (node (lf 1297089471455658000) (lf 1008900880973791260) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 98530627489893313900199942) (lf 9298122895628379537484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958059) (lf 140752723869788) (lf 1958059) (lf 1958059)) (node (lf 3293529) (lf 140753059151976) (lf 3293529) (lf 3293529)))) (node (node (node (lf 319495) (lf 138546786828295) (lf 319495) (lf 319495)) (node (lf 6862972516324592599178) (lf 1144052852273938460) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583948817) (lf 9372081019704308629600) (lf 7583948817) (lf 7583948817)) (node (lf 2089207) (lf 1044938477173276686) (lf 2089207) (lf 2089207))) (node (node (lf 13892706443) (lf 1116994970222804997) (lf 13892706443) (lf 13892706443)) (node (lf 1532083) (lf 927837188266770478) (lf 1532083) (lf 1532083)) (node (lf 16711950553) (lf 1022425976996937748) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 1153022670011826202) (lf 17249018081) (lf 17249018081))) (node (node (lf 10805780631) (lf 1117015861816655968) (lf 10805780631) (lf 10805780631)) (node (lf 103366643826858) (lf 8265060181606887161914) (lf 103366643826858) (lf 103366643826858)) (node (lf 107598678076773038304280644) (lf 103365904982064) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522861) (lf 1153049059096592422) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 1144009971319816220) (lf 1351717) (lf 1351717)) (node (lf 5973286983) (lf 1117004865827897420) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 5903633720499123699724) (lf 16980484301) (lf 16980484301)) (node (lf 3539301) (lf 1153049062452035672) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1253511) (lf 1135001672419213317) (lf 1253511) (lf 1253511)) (node (lf 8707709976289488486564) (lf 9150503889449974857772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564237461) (lf 9372081023002843512934) (lf 14564237461) (lf 14564237461)) (node (lf 136905641107641) (lf 846759203250028564) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11879456911) (lf 1135019265344110668) (lf 11879456911) (lf 11879456911)) (node (lf 101716973625493) (lf 1035923579323858990) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718491165) (lf 124804636852246) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260685) (lf 1153022670414479392) (lf 3260685) (lf 3260685))) (node (node (lf 1269899) (lf 136347495727111) (lf 1269899) (lf 1269899)) (node (lf 12685090993) (lf 9150548933142830039098) (lf 12685090993) (lf 12685090993)) (node (lf 9076870067985174806694) (lf 140752723574840) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 1153040263674527792) (lf 3359035) (lf 3359035))) (node (node (lf 10846892702916925472774) (lf 102261292744732) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5302214723) (lf 9150593980134220103758) (lf 5302214723) (lf 5302214723)) (node (lf 16040911055) (lf 1153011673955860492) (lf 16040911055) (lf 16040911055)) (lf 3482023)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 3825606697) (lf 1144027563506122780) (lf 3825606697) (lf 3825606697)) (node (lf 121509793849485) (lf 9298167937122211463254) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859763) (lf 1153042460281896972) (lf 1859763) (lf 1859763))) (node (node (lf 11476770955) (lf 98962757812229) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 1116987273641754668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 103367511432038939215151174) (lf 124803965763596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141304224719037) (lf 990895282047385620) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10182836929063844724740) (lf 1008923973201428566) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1515577) (lf 8486430114392524308532) (lf 1515577) (lf 1515577)) (node (lf 1843297) (lf 124807187529760) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 1153049058693939232) (lf 3162395) (lf 3162395))) (node (node (lf 10403111055) (lf 138547391594608) (lf 10403111055) (lf 10403111055)) (node (lf 1017924579749298371) (lf 7896134317226884448332) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 136355079848104) (lf 1044959921273897028) (lf 136355079848104) (lf 136355079848104)) (node (lf 3457357) (lf 891820490975920196) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 117653515763719) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 136347495727132) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 123152819322976) (lf 52232104501263) (lf 52232104501263)) (node (lf 8523817079) (lf 846766899428884494) (lf 8523817079) (lf 8523817079))) (node (node (lf 774698310208405636) (lf 927843783054671877) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702673) (lf 8486340039101441851438) (lf 11879702673) (lf 11879702673)) (node (lf 12691792317210438467608) (lf 140752723230734) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140754603131118) (lf 1153018271696814102) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1253401) (lf 1144031961552699399) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 1116991671688265780) (lf 16711622837) (lf 16711622837)) (node (lf 123709823844512) (lf 1022435873675477028) (lf 123709823844512) (lf 123709823844512)) (node (lf 3309861) (lf 1153049058962374692) (lf 3309861) (lf 3309861))) (node (node (lf 1319057) (lf 1144008871808172060) (lf 1319057) (lf 1319057)) (node (lf 118211393151171) (lf 1008918474234003532) (lf 118211393151171) (lf 118211393151171)) (node (lf 1071986468854513834) (lf 5903597691702104670220) (lf 1071986468854513834) (lf 1071986468854513834)) (node (lf 3342685) (lf 17180639294) (lf 3342685) (lf 3342685)))) (node (node (node (lf 1368199) (lf 810742494416699397) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292748) (lf 7896017206044386557996) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7584096329) (lf 1144040757645852772) (lf 7584096329) (lf 7584096329)) (node (lf 2039929) (lf 1044913185855356942) (lf 2039929) (lf 2039929))) (node (node (lf 1140973581) (lf 927853682350473292) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 8265105211006091182126) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930329) (lf 1044959918052671508) (lf 136904298930329) (lf 136904298930329)) (node (lf 3416479) (lf 1153040262198132762) (lf 3416479) (lf 3416479))) (node (node (lf 12416393365) (lf 1135030260326170720) (lf 12416393365) (lf 12416393365)) (node (lf 102816283967642) (lf 9298077849736501100602) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273252903) (lf 1022438073504071728) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260721) (lf 1153022671488221232) (lf 3260721) (lf 3260721))) (node (node (lf 88255274378863047984037892) (lf 963869282075574300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047028805) (lf 9372062994310682837068) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1153006176397639692) (lf 1957999) (lf 1957999)) (node (lf 3457383) (lf 140753058463838) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1253509) (lf 1008901982968873006) (lf 1253509) (lf 1253509)) (node (lf 8707709976289488437388) (lf 8486430109994477797420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16443285653) (lf 9372081032898448162936) (lf 16443285653) (lf 16443285653)) (node (lf 136904835801273) (lf 6493974571253223391252) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 792721505079378060) (lf 113256409186309) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 9002857885867424759956) (lf 1144009971320356910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101305037) (lf 1022407285701640218) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 990895282852692000) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 139646903238756) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248526513) (lf 8486511182484352008250) (lf 17248526513) (lf 17248526513)) (node (lf 57731273498697) (lf 108864268427334) (lf 57731273498697) (lf 57731273498697)) (node (lf 3522875) (lf 1153049059767681072) (lf 3522875) (lf 3522875))) (node (node (lf 11342766243) (lf 927853678659469340) (lf 11342766243) (lf 11342766243)) (node (lf 1679563) (lf 113257214672974) (lf 1679563) (lf 1679563)) (node (lf 16040714415) (lf 846773496364531724) (lf 16040714415) (lf 16040714415)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653543) (lf 117655261069340) (lf 11879653543) (lf 11879653543)) (node (lf 1062962225558880396) (lf 1144031961552814166) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121131109) (lf 6124985643284297842702) (lf 8121131109) (lf 8121131109))) (node (node (lf 13624270987) (lf 98963563118597) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1116987273641852972) (lf 1450033) (lf 1450033)) (node (lf 119311441649815) (lf 1022399588314824718) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153060609204256988) (lf 140747420975124) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 810731505810817156) (lf 117656670470230) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1405189058262892584) (lf 9371873829932193398836) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 53332690018337) (lf 1022438072430329888) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375389) (lf 8560081973902582349860) (lf 3375389) (lf 3375389))) (node (node (lf 10738679950) (lf 139647037456496) (lf 10738679950) (lf 10738679950)) (node (lf 11953940559313576148996) (lf 9150512914241415659596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 614443) (lf 124807858077766) (lf 614443) (lf 614443)) (node (lf 3244369) (lf 1044943977818423366) (lf 3244369) (lf 3244369)))) (node (node (node (lf 565253) (lf 123154362794012) (lf 565253) (lf 565253)) (node (lf 11611234467) (lf 1117019159478976540) (lf 11611234467) (lf 11611234467)) (node (lf 113813011087502) (lf 9150621011627589025888) (lf 113813011087502) (lf 113813011087502)) (node (lf 8523800663) (lf 8560036925811680657422) (lf 8523800663) (lf 8523800663))) (node (node (lf 1171471) (lf 1008908580038639674) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 7896125293534955274286) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 1022407285298987028) (lf 15101272279) (lf 15101272279)) (node (lf 17114775790) (lf 140750106050582) (lf 17114775790) (lf 17114775790))) (node (node (lf 5972893719) (lf 1035951066443415557) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115755) (lf 9298194940028278063156) (lf 34638576115755) (lf 34638576115755)) (node (lf 827491) (lf 1022413883576811558) (lf 827491) (lf 827491)) (node (lf 3227943) (lf 1153018272770555942) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 927837185984806940) (lf 2617548835) (lf 2617548835)) (node (lf 7896134315035445444742) (lf 112157703045196) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194637) (lf 7305550241306580729868) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 1153049061109858372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 204817) (lf 963864887183458348) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 9371756731943835041836) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716473472877395984) (lf 1135043453861691492) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 13872496543863466164280) (lf 1153029266276384782) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214731789) (lf 112159112331340) (lf 2214731789) (lf 2214731789)) (node (lf 11363716797751741530132) (lf 9371909855430677545006) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1802394) (lf 1022407285433204758) (lf 1802394) (lf 1802394)) (node (lf 3211529) (lf 6493992592248802672672) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 1144037459110920199) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 8486430117691059191866) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563297027211302) (lf 103366441852984) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473717) (lf 140750106263600) (lf 3473717) (lf 3473717))) (node (node (lf 99517413499043) (lf 98963563118620) (lf 99517413499043) (lf 99517413499043)) (node (lf 13490512069) (lf 8486466157483194499150) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 846764700271378444) (lf 7584210991) (lf 7584210991)) (lf 3391851))) (node (node (node (lf 1384593) (lf 1116988374025961518) (lf 1384593) (lf 1384593)) (node (lf 34637904994319) (lf 9371873825534146887724) (lf 34637904994319) (lf 34637904994319)) (node (lf 134154915709076) (lf 1022401787203895308) (lf 134154915709076) (lf 134154915709076)) (node (lf 9187586568371679461560) (lf 8117288049742616723476) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1812127763) (lf 113257214492677) (lf 1812127763) (lf 1812127763)) (node (lf 12416606359) (lf 7896044232040197341236) (lf 12416606359) (lf 12416606359)) (node (lf 16980353229) (lf 124807187480602) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 140748226281504) (lf 3178773) (lf 3178773))) (node (node (lf 51129237069837) (lf 126452897808486) (lf 51129237069837) (lf 51129237069837)) (node (lf 17248493729) (lf 9371954898024021098554) (lf 17248493729) (lf 17248493729)) (node (lf 62129454243881) (lf 124809335242844) (lf 62129454243881) (lf 62129454243881)) (node (lf 3547567) (lf 103366441812024) (lf 3547567) (lf 3547567))) (node (node (lf 11745419427) (lf 1035940071326973980) (lf 11745419427) (lf 11745419427)) (node (lf 13893197963) (lf 9150621001731984375886) (lf 13893197963) (lf 13893197963)) (node (lf 974965) (lf 8117396131735627300876) (lf 974965) (lf 974965)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 95666571690012) (lf 1597573) (lf 1597573)) (node (lf 12416524453) (lf 123152013983772) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 9371981935014948159574) (lf 1695823) (lf 1695823)) (node (lf 7852564533) (lf 1153002877996924942) (lf 7852564533) (lf 7852564533))) (node (node (lf 1155085) (lf 1116991671687872519) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 8264952088618760306734) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 118761685827734) (lf 1022413881966198798) (lf 118761685827734) (lf 118761685827734)) (node (lf 1139544861982818492) (lf 1153049057888632852) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1252047977019793414) (lf 117655261069317) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 11511308765289616048152) (lf 9371909858729212428340) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321697) (lf 1022408385884373028) (lf 6510321697) (lf 6510321697)) (node (lf 3178785) (lf 103365099372580) (lf 3178785) (lf 3178785))) (node (node (lf 53328528777241) (lf 1144052852743716988) (lf 53328528777241) (lf 53328528777241)) (node (lf 1630279) (lf 963882477154910284) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 1044959922616074328) (lf 1941707) (lf 1941707)) (node (lf 3178841) (lf 120958896291932) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1613957) (lf 136347495137287) (lf 1613957) (lf 1613957)) (node (lf 12550791339) (lf 138546787516444) (lf 12550791339) (lf 12550791339)) (node (lf 1071970524325265550) (lf 1135030259722092640) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130775) (lf 1153018271159943182) (lf 16712130775) (lf 16712130775))) (node (node (lf 9961593105863934074886) (lf 1035930177937129530) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 1482931) (lf 9298077843139431333934) (lf 1482931) (lf 1482931)) (node (lf 136904298930391) (lf 103364025933844) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249067233) (lf 1153049058022850582) (lf 17249067233) (lf 17249067233))) (node (node (lf 3825475609) (lf 123154228707424) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957843482) (lf 9298276004821570879540) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1892579) (lf 1022438072832983078) (lf 1892579) (lf 1892579)) (node (lf 3391789) (lf 140748628934694) (lf 3391789) (lf 3391789))) (node (node (lf 11476983971) (lf 1035923578652311580) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 1035940071998275660) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315693613) (lf 6051198665889813790732) (lf 7315693613) (lf 7315693613)) (node (lf 3375461) (lf 140750776680518) (lf 3375461) (lf 3375461)))) (node (node (node (lf 598041) (lf 1035922479140667397) (lf 598041) (lf 598041)) (node (lf 103915728511117) (lf 7896125292435443646508) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832836805) (lf 1135033558256975974) (lf 14832836805) (lf 14832836805)) (node (lf 136905775456473) (lf 140747018584078) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 270353) (lf 1117004865827602437) (lf 270353) (lf 270353)) (node (lf 103915996995733) (lf 9150593962542034059310) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 1022424877619511318) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 1153018272367902752) (lf 3326217) (lf 3326217))) (node (node (lf 1270046982634954762) (lf 126452897726564) (lf 1270046982634954762) (lf 1270046982634954762)) (node (lf 1135011022429913260) (lf 9371873833230728282170) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 131407143297191) (lf 1022425979412856888) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227961) (lf 8560172052492199690288) (lf 3227961) (lf 3227961))) (node (node (lf 810740302977712260) (lf 918836583665713180) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15638012101) (lf 9371909873022863589454) (lf 15638012101) (lf 15638012101)) (node (lf 8523735119) (lf 6493992581253686394892) (lf 8523735119) (lf 8523735119)) (lf 3375473))) (node (node (node (lf 1646761) (lf 837768490630152197) (lf 1646761) (lf 1646761)) (node (lf 91277957880799342247591950) (lf 9150548925446248644652) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 48934106587207) (lf 1022413881831981068) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040507) (lf 747678906165018644) (lf 1040507) (lf 1040507))) (node (node (lf 12013707411) (lf 1117005966212005966) (lf 12013707411) (lf 12013707411)) (node (lf 12013854871) (lf 8265060178308352278580) (lf 12013854871) (lf 12013854871)) (node (lf 16980353229) (lf 1022438072027676698) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 891800693458386976) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 1135033558256893957) (lf 51129237020685) (lf 51129237020685)) (node (lf 140750106329248) (lf 1035930176393625658) (lf 140750106329248) (lf 140750106329248)) (node (lf 108807751456828358694338600) (lf 17181409379) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260741) (lf 1153029269094957112) (lf 3260741) (lf 3260741))) (node (node (lf 1384489) (lf 1144026463994478620) (lf 1384489) (lf 1384489)) (node (lf 6241755211) (lf 1135020364117442638) (lf 6241755211) (lf 6241755211)) (node (lf 974899) (lf 990895281510514700) (lf 974899) (lf 974899)) (lf 3375485))))) (node (node (node (node (node (lf 90119) (lf 3506557) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 113257214492700) (lf 3288670245) (lf 3288670245)) (node (lf 51132458639373) (lf 8486511197877514797142) (lf 51132458639373) (lf 51132458639373)) (node (lf 2007219) (lf 1044912086343729164) (lf 2007219) (lf 2007219))) (node (node (lf 1812062219) (lf 1008905279020367877) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 9371954890327439704108) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 1711436586065690716) (lf 8560117993903508357140) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 29139004497941) (lf 1144027563976278094) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675349635222) (lf 7896134304032744914996) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1576312652513853518) (lf 1022413883174158368) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3277079) (lf 1153042461624074272) (lf 3277079) (lf 3277079))) (node (node (lf 10805797015) (lf 136348368306288) (lf 10805797015) (lf 10805797015)) (node (lf 4765294659) (lf 1144016568390123578) (lf 4765294659) (lf 4765294659)) (node (lf 128108541313192) (lf 1022425980218163268) (lf 128108541313192) (lf 128108541313192)) (node (lf 3227975) (lf 1153049060304551992) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 113258623778844) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1144037459110920220) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 9372062999808240975958) (lf 7449862223) (lf 7449862223)) (node (lf 16980549813) (lf 6789122473134578204686) (lf 16980549813) (lf 16980549813))) (node (node (lf 95117487743115) (lf 1144013270325116980) (lf 95117487743115) (lf 95117487743115)) (node (lf 11216124826914660876304) (lf 9371756733043346669614) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769431) (lf 1022425976594284558) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544365527102) (lf 8117288050842128351254) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1237139) (lf 1135024762768031830) (lf 1237139) (lf 1237139)) (node (lf 2039993) (lf 9371954894725486215220) (lf 2039993) (lf 2039993)) (node (lf 141302345474209) (lf 124805576114212) (lf 141302345474209) (lf 141302345474209)) (node (lf 3195173) (lf 140748494716964) (lf 3195173) (lf 3195173))) (node (node (lf 1297089471455625232) (lf 94564711235612) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 98531217785703672605851654) (lf 9371909871923351961676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859787) (lf 127558583386206) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 107758448312382) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 139646432673797) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 7895990184446622285868) (lf 1417261) (lf 1417261)) (node (lf 6510190665) (lf 126451354222692) (lf 6510190665) (lf 6510190665)) (node (lf 16577781975) (lf 140750105985038) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 1135009369000722437) (lf 13892968591) (lf 13892968591)) (node (lf 1466531) (lf 9150512897748741242926) (lf 1466531) (lf 1466531)) (node (lf 16711885001) (lf 1022435872601735188) (lf 16711885001) (lf 16711885001)) (node (lf 1157564759124410592) (lf 990895282450038810) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 12416393367) (lf 1117015860944044039) (lf 12416393367) (lf 12416393367)) (node (lf 103366643826842) (lf 8486421110491804434490) (lf 103366643826842) (lf 103366643826842)) (node (lf 107598678076773038304280612) (lf 124807187660848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3457327) (lf 846777896827027504) (lf 3457327) (lf 3457327))) (node (node (lf 55528894308389) (lf 837768490630152220) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028807) (lf 1135019264605814860) (lf 7047028807) (lf 7047028807)) (node (lf 16980484269) (lf 846759202713157644) (lf 16980484269) (lf 16980484269)) (node (lf 3359079) (lf 1044956066809102428) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1384583) (lf 1135001673023848492) (lf 1384583) (lf 1384583)) (node (lf 8707655931444491223180) (lf 9298077842039919706156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16443449493) (lf 1135043453861691504) (lf 16443449493) (lf 16443449493)) (node (lf 141303956185305) (lf 846761402273316884) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10805715085) (lf 1144026464464650316) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 9371981913024715604014) (lf 103915996881045) (lf 103915996881045)) (node (lf 1567305453124812828) (lf 1044959918186889238) (lf 1567305453124812828) (lf 1567305453124812828)) (node (lf 3326221) (lf 103364830937120) (lf 3326221) (lf 3326221))) (node (node (lf 1532059) (lf 138546787418117) (lf 1532059) (lf 1532059)) (node (lf 12685090977) (lf 9298122885732774887482) (lf 12685090977) (lf 12685090977)) (node (lf 1908841) (lf 12617277502) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1153042462697816112) (lf 3391803) (lf 3391803))) (node (node (lf 88859811084653856798556166) (lf 1035930175722176540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214667) (lf 9298167932724164952142) (lf 5302214667) (lf 5302214667)) (node (lf 16040911023) (lf 846767998806310924) (lf 16040911023) (lf 16040911023)) (lf 3391859)))) (node (node (node (node (lf 548875) (lf 3408255) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 1008923970718318620) (lf 7046832169) (lf 7046832169)) (node (lf 121509793800333) (lf 9371954913417183887446) (lf 121509793800333) (lf 121509793800333)) (node (lf 135256306630834) (lf 140746884366348) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 13624254603) (lf 98964972798004) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082866318) (lf 1135001672419672108) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 103367511432038939215052822) (lf 1044959917515800588) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224653533) (lf 103364025892884) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10182836931263069331460) (lf 1008923970718318599) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 66524279119913) (lf 927840486801653812) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510338141) (lf 1022424878290599968) (lf 6510338141) (lf 6510338141)) (node (lf 3195163) (lf 8560036937906308562980) (lf 3195163) (lf 3195163))) (node (node (lf 87971266216078) (lf 139646433361925) (lf 87971266216078) (lf 87971266216078)) (node (lf 1613893) (lf 8265069198701746569292) (lf 1613893) (lf 1613893)) (node (lf 909421) (lf 140752723673156) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 990899682778251332) (lf 3490125) (lf 3490125)))) (node (node (node (lf 106501) (lf 117656804573212) (lf 106501) (lf 106501)) (node (lf 3959775267) (lf 138546787418140) (lf 3959775267) (lf 3959775267)) (node (lf 113813078204559) (lf 1117015860944076896) (lf 113813078204559) (lf 113813078204559)) (node (lf 8121147495) (lf 8560027918612425900046) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 963872580610506757) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879686313) (lf 837765195719196718) (lf 11879686313) (lf 11879686313)) (node (lf 12691900403601495359512) (lf 1022399588717477908) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 140754603131118) (lf 846777895082197014) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 1677910037) (lf 123152013983749) (lf 1677910037) (lf 1677910037)) (node (lf 16711622825) (lf 1144013269855141940) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214430691488) (lf 1022438072698765348) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3326245) (lf 6789194543922755797030) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 810743593928343580) (lf 15100813457) (lf 15100813457)) (node (lf 127007486173379) (lf 9150593979034708475980) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941613) (lf 6124958620587021942796) (lf 1941613) (lf 1941613)) (node (lf 3162463) (lf 140753058463806) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1630343) (lf 837764092583575557) (lf 1630343) (lf 1630343)) (node (lf 11068532857727317475340) (lf 810742497637990444) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7584096273) (lf 136347495825508) (lf 7584096273) (lf 7584096273)) (node (lf 66528306077785) (lf 140747018321934) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2214731791) (lf 963882479369502796) (lf 2214731791) (lf 2214731791)) (node (lf 1482805) (lf 963865985285799982) (lf 1482805) (lf 1482805)) (node (lf 9150593986187843141784) (lf 140752723279892) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3514795) (lf 1153042461221421082) (lf 3514795) (lf 3514795))) (node (node (lf 14563877013) (lf 1135030260460388448) (lf 14563877013) (lf 14563877013)) (node (lf 12685107381) (lf 9371864826031473524794) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563847118798918) (lf 124806381682736) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309873) (lf 103365904678960) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414891845003001860) (lf 1008905279020367900) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 729161) (lf 9372081008709192351820) (lf 729161) (lf 729161)) (node (lf 7584211047) (lf 6051252709085342334988) (lf 7584211047) (lf 7584211047)) (lf 3211625))) (node (node (node (lf 1384581) (lf 1008901983103090734) (lf 1384581) (lf 1384581)) (node (lf 1433647) (lf 927836088755142700) (lf 1433647) (lf 1433647)) (node (lf 134155184308420) (lf 1022395190134030348) (lf 134155184308420) (lf 134155184308420)) (node (lf 9445854497302812360920) (lf 6789122476433113088020) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1204243) (lf 113258623959118) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 9298276001523035996206) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16980386013) (lf 1022408385213284378) (lf 16980386013) (lf 16980386013)) (node (lf 3260687) (lf 103364831199264) (lf 3260687) (lf 3260687))) (node (node (lf 51129505521691) (lf 139647037456484) (lf 51129505521691) (lf 51129505521691)) (node (lf 17248526497) (lf 1008908578629353530) (lf 17248526497) (lf 17248526497)) (node (lf 57731273498665) (lf 118759873077336) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162431) (lf 103366441549880) (lf 3162431) (lf 3162431))) (node (node (lf 11745435815) (lf 963882476215304220) (lf 11745435815) (lf 11745435815)) (node (lf 13758980235) (lf 1135020364117344334) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712428351662) (lf 8117360102938608271372) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3375481)))) (node (node (node (node (lf 1138821) (lf 9060515845) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 1117010363385823260) (lf 12416524455) (lf 12416524455)) (node (lf 1062970472097464460) (lf 1035945569556414550) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121131061) (lf 846758103335731214) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476885643) (lf 98964972896308) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 1144008871808729132) (lf 62125695688749) (lf 62125695688749)) (node (lf 135804250415255) (lf 1022401787338113038) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609204256956) (lf 1153029266679037972) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1237015) (lf 117656804687958) (lf 1237015) (lf 1237015)) (node (lf 1405189058262892568) (lf 963869283820683316) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 6510338081) (lf 124805307940896) (lf 6510338081) (lf 6510338081)) (node (lf 3440925) (lf 1153018272636338212) (lf 3440925) (lf 3440925))) (node (node (lf 10738647182) (lf 1135043453861691397) (lf 10738647182) (lf 10738647182)) (node (lf 13758931139) (lf 9298086866831360507980) (lf 13758931139) (lf 13758931139)) (node (lf 109412288176133264657432618) (lf 1044959921408114758) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3260753) (lf 140750777450566) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1155205) (lf 6711115781) (lf 1155205) (lf 1155205)) (node (lf 12550774955) (lf 1135033558256893980) (lf 12550774955) (lf 12550774955)) (node (lf 1071970524325265550) (lf 9298194964217533874272) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986798679) (lf 1153012773601722382) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961448974183116652550) (lf 1008908580172857402) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 8265060175009817395246) (lf 3959857203) (lf 3959857203)) (node (lf 14564384969) (lf 1022408384810631188) (lf 14564384969) (lf 14564384969)) (node (lf 141304359002337) (lf 1153030366324899862) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2214797333) (lf 1035951068523839584) (lf 2214797333) (lf 2214797333)) (node (lf 34638576050203) (lf 1116991671688364084) (lf 34638576050203) (lf 34638576050203)) (node (lf 843875) (lf 103365233893414) (lf 843875) (lf 843875)) (node (lf 3309863) (lf 8560118003799113007142) (lf 3309863) (lf 3309863))) (node (node (lf 11208532131) (lf 963865983540641820) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 1117004865827799116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194605) (lf 639588119208902668) (lf 7584194605) (lf 7584194605)) (node (lf 3342687) (lf 972886377472131142) (lf 3342687) (lf 3342687)))) (node (node (node (lf 335889) (lf 94564711235589) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 7896044227642150830124) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396716473472743178256) (lf 1144050653250650212) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 13872496543863466033208) (lf 1153030365788028942) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3288473613) (lf 1035940071326973957) (lf 3288473613) (lf 3288473613)) (node (lf 11363716796102272647188) (lf 1008901980754280494) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14765605018) (lf 1022418280549646358) (lf 14765605018) (lf 14765605018)) (node (lf 3227913) (lf 6789194540624220913696) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 1144037459715145824) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 927843785336537146) (lf 16980091061) (lf 16980091061)) (node (lf 131407277777095) (lf 124807187726392) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 96763331985456) (lf 3522869) (lf 3522869))) (node (node (lf 99517413531813) (lf 1116991671687872540) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270279) (lf 963883577471844430) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 8117288045344570212364) (lf 8523735143) (lf 8523735143)) (lf 3441003))) (node (node (node (lf 1646737) (lf 1135002772535476270) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 8265105209906579554348) (lf 34637770711055) (lf 34637770711055)) (node (lf 134155184144532) (lf 1022405085738827788) (lf 134155184144532) (lf 134155184144532)) (node (lf 9445854497302006923448) (lf 8560009907512451268628) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 5570256915) (lf 113258624057422) (lf 5570256915) (lf 5570256915)) (node (lf 12416508055) (lf 837768494254080052) (lf 12416508055) (lf 12416508055)) (node (lf 15101305037) (lf 1022424877887946778) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 7305793446681575456800) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 1117019159478976517) (lf 18143888187405) (lf 18143888187405)) (node (lf 17248428193) (lf 1035930175722520634) (lf 17248428193) (lf 17248428193)) (node (lf 66527500754985) (lf 12617277534) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178821) (lf 1044938479991849016) (lf 3178821) (lf 3178821))) (node (node (lf 15503515811) (lf 112157702848540) (lf 15503515811) (lf 15503515811)) (node (lf 1663171) (lf 9298194954321929224270) (lf 1663171) (lf 1663171)) (node (lf 958547) (lf 1153022669072302092) (lf 958547) (lf 958547)) (lf 3473785)))) (node (node (node (node (lf 1138823) (lf 98959536390149) (lf 1138823) (lf 1138823)) (node (lf 15637749925) (lf 1035951066443415580) (lf 15637749925) (lf 15637749925)) (node (lf 5302214727) (lf 1117010363386036310) (lf 5302214727) (lf 5302214727)) (node (lf 16980582645) (lf 5903633721598635327502) (lf 16980582645) (lf 16980582645))) (node (node (lf 42334217805837) (lf 1135006070465789957) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126824) (lf 810743597149618222) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 135254427492502) (lf 1022418280012775438) (lf 135254427492502) (lf 135254427492502)) (node (lf 2089087) (lf 6125039690877872898070) (lf 2089087) (lf 2089087))) (node (node (lf 1252047976952643590) (lf 117656670568534) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1515701) (lf 1008905279289163828) (lf 1515701) (lf 1515701)) (node (lf 6510288929) (lf 1022413883442593828) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 882808892064038948) (lf 3211553) (lf 3211553))) (node (node (lf 1297054836503805968) (lf 783720896249823260) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 56630151028807) (lf 8486466156383682871372) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941675) (lf 140752723837016) (lf 1941675) (lf 1941675)) (node (lf 3211609) (lf 140752253845596) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1105927) (lf 136348502523932) (lf 1105927) (lf 1105927)) (node (lf 11745452171) (lf 139646433361948) (lf 11745452171) (lf 11745452171)) (node (lf 6510207053) (lf 1144037459111051360) (lf 6510207053) (lf 6510207053)) (node (lf 2040055) (lf 846777894545326094) (lf 2040055) (lf 2040055))) (node (node (lf 11745239183) (lf 102262098051077) (lf 11745239183) (lf 11745239183)) (node (lf 12550840499) (lf 7896134300734210031662) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509721) (lf 124807187431444) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304224751841) (lf 846764701210902554) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 5972959257) (lf 123152819290119) (lf 5972959257) (lf 5972959257)) (node (lf 11585104749883086422042) (lf 9372080995515052818484) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1859779) (lf 1044959919260631078) (lf 1859779) (lf 1859779)) (node (lf 3440941) (lf 891803991993270310) (lf 3440941) (lf 3440941))) (node (node (lf 12013854883) (lf 95665028186140) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 9150621000632472748108) (lf 1646665) (lf 1646665)) (node (lf 8389501005) (lf 846758103201513484) (lf 8389501005) (lf 8389501005)) (node (lf 3391845) (lf 1153049061244076102) (lf 3391845) (lf 3391845)))) (node (node (node (lf 598057) (lf 94566926385196) (lf 598057) (lf 598057)) (node (lf 130304812916909) (lf 8265060173910305767468) (lf 130304812916909) (lf 130304812916909)) (node (lf 16443482329) (lf 1144040757645934694) (lf 16443482329) (lf 16443482329)) (node (lf 136905775325369) (lf 1153049057485979662) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 401425) (lf 1117004866700378188) (lf 401425) (lf 401425)) (node (lf 99517816152213) (lf 9298167915131978907694) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057741) (lf 1022425977131155478) (lf 68725987057741) (lf 68725987057741)) (node (lf 3178765) (lf 846777895753285664) (lf 3178765) (lf 3178765))) (node (node (lf 12550627475) (lf 8926396516) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705583) (lf 8265105217603160948794) (lf 69823216705583) (lf 69823216705583)) (node (lf 135805189808295) (lf 1022435875017654328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3277113) (lf 1153029268558086192) (lf 3277113) (lf 3277113))) (node (node (lf 810742502000967812) (lf 927843783054671900) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15638143177) (lf 1008919572940324942) (lf 15638143177) (lf 15638143177)) (node (lf 8523735087) (lf 846766899294666764) (lf 8523735087) (lf 8523735087)) (lf 3408241))) (node (node (node (lf 7379454317793767374980) (lf 918833285130780677) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 91277957943850287122137102) (lf 9371909854331165917228) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 48934106587159) (lf 1022418279878557708) (lf 48934106587159) (lf 48934106587159)) (node (lf 1007675) (lf 6789194534027151147028) (lf 1007675) (lf 1007675))) (node (node (lf 10403111059) (lf 1135020364117164037) (lf 10403111059) (lf 10403111059)) (node (lf 16577257623) (lf 918833286741590068) (lf 16577257623) (lf 16577257623)) (node (lf 53332690001999) (lf 1044959918455324698) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326229) (lf 8560181050895361425440) (lf 3326229) (lf 3326229))) (node (node (lf 10478164982626875818004) (lf 1135033558861054054) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 140750106263712) (lf 9298194943326812946490) (lf 140750106263712) (lf 140750106263712)) (node (lf 136904835915977) (lf 17181728956) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293509) (lf 891813887597920312) (lf 3293509) (lf 3293509))) (node (node (lf 2751782949) (lf 963883575726948380) (lf 2751782949) (lf 2751782949)) (node (lf 42336231399437) (lf 1144027563506401358) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 103363489021964) (lf 811059) (lf 811059)) (lf 3391869))))) (node (node (node (node (node (lf 155655) (lf 3539325) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 1117005965339246620) (lf 3825541157) (lf 3825541157)) (node (lf 100344827939107644646129676) (lf 1008923971792142422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2023651) (lf 140746884104204) (lf 2023651) (lf 2023651))) (node (node (lf 9597722763) (lf 1008905281503756340) (lf 9597722763) (lf 9597722763)) (node (lf 792729753094504590) (lf 1035922479141126188) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 52232641470535) (lf 1022435872064864268) (lf 52232641470535) (lf 52232641470535)) (node (lf 14020088513050675347548) (lf 1153022669609173012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 83417800140907063963435012) (lf 1144027563506122759) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135252279607446) (lf 8265069185507607035956) (lf 135252279607446) (lf 135252279607446)) (node (lf 1576329145255452750) (lf 1022418281220735008) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 3293463) (lf 1044923081460269088) (lf 3293463) (lf 3293463))) (node (node (lf 10805797007) (lf 136348502524016) (lf 10805797007) (lf 10805797007)) (node (lf 13356277955) (lf 9298276008120105762874) (lf 13356277955) (lf 13356277955)) (node (lf 1117020816129196200) (lf 1022435875822960708) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3260743) (lf 107764756545598) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 117653515763717) (lf 1597579) (lf 1597579)) (node (lf 3154485291) (lf 126450683117596) (lf 3154485291) (lf 3154485291)) (node (lf 6375989263) (lf 9372081014206750490710) (lf 6375989263) (lf 6375989263)) (node (lf 2007221) (lf 8560009904213916385294) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835723) (lf 918836583665713157) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702701) (lf 7896044228741662457902) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882121) (lf 1022435872199081998) (lf 66526426882121) (lf 66526426882121)) (node (lf 115457101795695841518534718) (lf 8560009908611962896406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14429642899) (lf 1144031961552699397) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 1035926877187637300) (lf 16711622825) (lf 16711622825)) (node (lf 141302345441441) (lf 1022424878559035428) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227941) (lf 1153042461892509732) (lf 3227941) (lf 3227941))) (node (node (lf 10625756950164750401552) (lf 94565516541980) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 98531217821732469624815622) (lf 1008918473428697164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859755) (lf 17181728862) (lf 1859755) (lf 1859755)) (node (lf 3178845) (lf 108857959956542) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1171591) (lf 139646903238684) (lf 1171591) (lf 1171591)) (node (lf 26941055082509) (lf 783720899873718316) (lf 26941055082509) (lf 26941055082509)) (node (lf 7584096333) (lf 1117019159478976612) (lf 7584096333) (lf 7584096333)) (node (lf 2023655) (lf 882783596854099982) (lf 2023655) (lf 2023655))) (node (node (lf 7600842263877932630150) (lf 1135009369605242938) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1466515) (lf 9298086850338686091310) (lf 1466515) (lf 1466515)) (node (lf 16711884953) (lf 1022438071625023508) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 140750106083354) (lf 3195139) (lf 3195139))) (node (node (lf 14563877015) (lf 1117015861950873696) (lf 14563877015) (lf 14563877015)) (node (lf 103366643761306) (lf 918836586081779770) (lf 103366643761306) (lf 103366643761306)) (node (lf 107598382910851810972958756) (lf 1022424879364341808) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178801) (lf 828759094768107568) (lf 3178801) (lf 3178801))) (node (node (lf 55528894341157) (lf 918833285130780700) (lf 55528894341157) (lf 55528894341157)) (node (lf 598085) (lf 1144026463994773580) (lf 598085) (lf 598085)) (node (lf 15906480301) (lf 6051225687487578062860) (lf 15906480301) (lf 15906480301)) (node (lf 3408231) (lf 140752253075548) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1646727) (lf 1144008872278605868) (lf 1646727) (lf 1646727)) (node (lf 8707709976289488486540) (lf 8265069181109560524844) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14832672917) (lf 1144050653250650224) (lf 14832672917) (lf 14832672917)) (node (lf 141303956185273) (lf 1153006176934510612) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456909) (lf 963883578881130574) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 1116988373153480750) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12839492374438441746460) (lf 140752723296278) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 3162383) (lf 882808891795603488) (lf 3162383) (lf 3162383))) (node (node (lf 12550627467) (lf 138547391594596) (lf 12550627467) (lf 12550627467)) (node (lf 17248526521) (lf 9371909862027747311674) (lf 17248526521) (lf 17248526521)) (node (lf 62129454243941) (lf 107764756799556) (lf 62129454243941) (lf 62129454243941)) (node (lf 3473723) (lf 1044931877553291312) (lf 3473723) (lf 3473723))) (node (node (lf 10847144904496058220550) (lf 102262098051100) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893214411) (lf 9371954909019137376334) (lf 13893214411) (lf 13893214411)) (node (lf 17114718415) (lf 747674508118507532) (lf 17114718415) (lf 17114718415)) (lf 3424627)))) (node (node (node (node (lf 286739) (lf 3441023) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 117654455762972) (lf 7046897705) (lf 7046897705)) (node (lf 1062970472097464516) (lf 117655261184086) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007157) (lf 1153049057351761932) (lf 2007157) (lf 2007157))) (node (node (lf 10403045515) (lf 98962757812231) (lf 10403045515) (lf 10403045515)) (node (lf 1071953480082833550) (lf 1144008871808630828) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 103367511432038389123694614) (lf 140752723214348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304224522429) (lf 1044938477575929876) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268876947) (lf 1008923973335646294) (lf 10268876947) (lf 10268876947)) (node (lf 66524279119897) (lf 9150512901047276126260) (lf 66524279119897) (lf 66524279119897)) (node (lf 53332690051105) (lf 1022425977802244128) (lf 53332690051105) (lf 53332690051105)) (node (lf 3244315) (lf 6789194542823244169252) (lf 3244315) (lf 3244315))) (node (node (lf 87971266216078) (lf 139646903238768) (lf 87971266216078) (lf 87971266216078)) (node (lf 11953832472922519257092) (lf 927853680135880780) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 1022435875957178438) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 140750643232836) (lf 3178833) (lf 3178833)))) (node (node (node (lf 172037) (lf 123151744991237) (lf 172037) (lf 172037)) (node (lf 3959775243) (lf 139646433263644) (lf 3959775243) (lf 3959775243)) (node (lf 131405532684431) (lf 1144037459110953056) (lf 131405532684431) (lf 131405532684431)) (node (lf 8121147479) (lf 1153011674090078222) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828891447050372) (lf 963872583764852794) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 9297996778346138517550) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297584074776) (lf 1022401787740766228) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17181958390) (lf 1153022669743390742) (lf 17181958390) (lf 17181958390))) (node (node (lf 2214797335) (lf 123154228609120) (lf 2214797335) (lf 2214797335)) (node (lf 16711622809) (lf 1035926877858742324) (lf 16711622809) (lf 16711622809)) (node (lf 140752589652128) (lf 1044959919126413348) (lf 140752589652128) (lf 140752589652128)) (node (lf 3162407) (lf 792724800190939174) (lf 3162407) (lf 3162407))) (node (node (lf 1843361) (lf 837765192095219740) (lf 1843361) (lf 1843361)) (node (lf 127008023044291) (lf 9371954907919625748556) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584194661) (lf 846754804666581004) (lf 7584194661) (lf 7584194661)) (node (lf 3244383) (lf 891820484667686980) (lf 3244383) (lf 3244383)))) (node (node (node (lf 204807) (lf 918828887084204037) (lf 204807) (lf 204807)) (node (lf 97318390292645) (lf 9150395803058917769260) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644405983100600336) (lf 138546787516516) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 66527500640313) (lf 7305793436785970806798) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3288473615) (lf 1008918475643289676) (lf 3288473615) (lf 3288473615)) (node (lf 31339638464533) (lf 9150548926545760272430) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832722075) (lf 1022401787874983958) (lf 14832722075) (lf 14832722075)) (node (lf 3383707) (lf 140747823890458) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 1144037459110920197) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 7896134307331279798330) (lf 12685107373) (lf 12685107373)) (node (lf 108203214782563847118798886) (lf 1044959919931719728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375413) (lf 882808892869345328) (lf 3375413) (lf 3375413))) (node (node (lf 88255274414894044026257412) (lf 98962757812252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 860233) (lf 8265105228598277226574) (lf 860233) (lf 860233)) (node (lf 8523751535) (lf 6493974566855176880140) (lf 8523751535) (lf 8523751535)) (lf 3342697))) (node (node (node (lf 1646725) (lf 1035923580733145134) (lf 1646725) (lf 1646725)) (node (lf 34637904994343) (lf 9150512896649229615148) (lf 34637904994343) (lf 34637904994343)) (node (lf 120960776175764) (lf 1022398488668962828) (lf 120960776175764) (lf 120960776175764)) (node (lf 9445854497302812360888) (lf 846764700808249364) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1543675923) (lf 1035941170838618117) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 9372062977818008420398) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1810637) (lf 1022418280818081818) (lf 1810637) (lf 1810637)) (node (lf 3293455) (lf 1044938478381236256) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 126451354222597) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416589985) (lf 9150593969139103825978) (lf 12416589985) (lf 12416589985)) (node (lf 66528037642343) (lf 124809066807384) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277119) (lf 882808893406216248) (lf 3277119) (lf 3277119))) (node (node (lf 127005338443943) (lf 1008918473160097820) (lf 127005338443943) (lf 127005338443943)) (node (lf 13893198019) (lf 1144027563506303054) (lf 13893198019) (lf 13893198019)) (node (lf 7584161841) (lf 1153018271025725452) (lf 7584161841) (lf 7584161841)) (lf 3408249)))) (node (node (node (node (lf 1204357) (lf 126452897726469) (lf 1204357) (lf 1204357)) (node (lf 15637749927) (lf 1135024762163740700) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 9150621006130030886998) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389566565) (lf 666610814337318926) (lf 8389566565) (lf 8389566565))) (node (node (lf 13624369291) (lf 1116991671687872517) (lf 13624369291) (lf 13624369291)) (node (lf 62125695672361) (lf 9372080991117006307372) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804116066455) (lf 1022405085873045518) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153060609204125884) (lf 1153042460818767892) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1252013892092182534) (lf 1035945570965700694) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11511308765289616048152) (lf 9150548929844295155764) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510321753) (lf 1044959918857977888) (lf 6510321753) (lf 6510321753)) (node (lf 3473693) (lf 846777896021721124) (lf 3473693) (lf 3473693))) (node (node (lf 10335993998) (lf 1135043454465704056) (lf 10335993998) (lf 10335993998)) (node (lf 13758963909) (lf 9371873843126332932172) (lf 13758963909) (lf 13758963909)) (node (lf 1958125) (lf 140752723689542) (lf 1958125) (lf 1958125)) (node (lf 3342673) (lf 118759873036376) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1220741) (lf 126450682527749) (lf 1220741) (lf 1220741)) (node (lf 11611234443) (lf 1144040757645852700) (lf 11611234443) (lf 11611234443)) (node (lf 130855776895118) (lf 9371981940512506298464) (lf 130855776895118) (lf 130855776895118)) (node (lf 17114800375) (lf 792711606051405838) (lf 17114800375) (lf 17114800375))) (node (node (lf 9961593089371192508422) (lf 102261292744709) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3959840803) (lf 8486421103894734667822) (lf 3959840803) (lf 3959840803)) (node (lf 16711885015) (lf 1022413882368851988) (lf 16711885015) (lf 16711885015)) (node (lf 17249067261) (lf 1153040261929697302) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410069) (lf 1035951066443415559) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957909034) (lf 1135006070466281524) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 811075) (lf 1022424878693253158) (lf 811075) (lf 811075)) (node (lf 3326247) (lf 140750106181670) (lf 3326247) (lf 3326247))) (node (node (lf 11476967587) (lf 1008901980485435420) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 1135019264605716556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389501029) (lf 1152999579327774732) (lf 8389501029) (lf 8389501029)) (node (lf 3490145) (lf 1153040265150922822) (lf 3490145) (lf 3490145)))) (node (node (node (lf 598033) (lf 94566926286892) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 837764095402262572) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151171) (lf 1144052852273938532) (lf 5839151171) (lf 5839151171)) (node (lf 113643491687329514818043960) (lf 1153040261392826382) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 139277) (lf 1035940073407561804) (lf 139277) (lf 139277)) (node (lf 103916265447603) (lf 8486511175887282241582) (lf 103916265447603) (lf 103916265447603)) (node (lf 14765605018) (lf 103364160151574) (lf 14765605018) (lf 14765605018)) (node (lf 3260681) (lf 846773497706709024) (lf 3260681) (lf 3260681))) (node (node (lf 1270030489893355530) (lf 126450683117573) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 16980091053) (lf 9150512904345811009594) (lf 16980091053) (lf 16980091053)) (node (lf 131407277777063) (lf 124806918291512) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178809) (lf 140749300023344) (lf 3178809) (lf 3178809))) (node (node (lf 6641602578041397330052) (lf 1135006070465789980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 9150548944137946316878) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 8560009903114404757516) (lf 7449927759) (lf 7449927759)) (lf 3457387))) (node (node (node (lf 1384601) (lf 1144009971790233646) (lf 1384601) (lf 1384601)) (node (lf 91276186993368266130636814) (lf 963864884968865836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 9445854496202495295672) (lf 1153009475469443092) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10134659219) (lf 113257214492679) (lf 10134659219) (lf 10134659219)) (node (lf 16577405095) (lf 9297996781644673400884) (lf 16577405095) (lf 16577405095)) (node (lf 16980386013) (lf 1022425977399590938) (lf 16980386013) (lf 16980386013)) (node (lf 3227925) (lf 8560172043696106668064) (lf 3227925) (lf 3227925))) (node (node (lf 51129505521685) (lf 1117019160351539302) (lf 51129505521685) (lf 51129505521685)) (node (lf 103366442483872) (lf 102262098395194) (lf 103366442483872) (lf 103366442483872)) (node (lf 66528037642341) (lf 127555966140515) (lf 66528037642341) (lf 66528037642341)) (node (lf 3195205) (lf 140750106329144) (lf 3195205) (lf 3195205))) (node (node (lf 15503581351) (lf 1117004865827602460) (lf 15503581351) (lf 15503581351)) (node (lf 1663115) (lf 9371981930616901648462) (lf 1663115) (lf 1663115)) (node (lf 958515) (lf 103363488759820) (lf 958515) (lf 958515)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 98959536390151) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 123152819290140) (lf 12416589993) (lf 12416589993)) (node (lf 6375989323) (lf 1135024762163953750) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 846759202847375374) (lf 2040053) (lf 2040053))) (node (node (lf 80999653353768227677749252) (lf 1135006071070359604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494582086001678942224) (lf 810743597954924590) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1108004270018969750) (lf 103363623280654) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 14093884496544902529118) (lf 6789122477532624715798) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1253527) (lf 117655261069319) (lf 1253527) (lf 1253527)) (node (lf 16711622837) (lf 1008905280094470196) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738600517664) (lf 1022418281489170468) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 990895283121127460) (lf 3244321) (lf 3244321))) (node (node (lf 10625756950164750401552) (lf 918828887084204060) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 56630687899719) (lf 963882477960216652) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958115) (lf 124809334472796) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 127555966140510) (lf 3227993) (lf 3227993)))) (node (node (node (lf 122887) (lf 138546786828293) (lf 122887) (lf 122887)) (node (lf 12550758563) (lf 1135043453861691420) (lf 12550758563) (lf 12550758563)) (node (lf 7583948877) (lf 9298276029010826690656) (lf 7583948877) (lf 7583948877)) (node (lf 17114783975) (lf 8560117990604973473806) (lf 17114783975) (lf 17114783975))) (node (node (lf 13892722831) (lf 102263507779642) (lf 13892722831) (lf 13892722831)) (node (lf 12148170915) (lf 8265069182209072152622) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043081) (lf 124804502372372) (lf 136903762043081) (lf 136903762043081)) (node (lf 17249050873) (lf 1153009475872096282) (lf 17249050873) (lf 17249050873))) (node (node (lf 5973155865) (lf 123154362925152) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 7600977394952135344186) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1859747) (lf 140752723427366) (lf 1859747) (lf 1859747)) (node (lf 3457325) (lf 1153040263003439142) (lf 3457325) (lf 3457325))) (node (node (lf 12013887651) (lf 1116988373152940060) (lf 12013887651) (lf 12013887651)) (node (lf 4899528773) (lf 9298194953222417596492) (lf 4899528773) (lf 4899528773)) (node (lf 8389500973) (lf 7231790286609372577804) (lf 8389500973) (lf 8389500973)) (node (lf 3424613) (lf 1044953867785846872) (lf 3424613) (lf 3424613)))) (node (node (node (lf 79791760605869320014184452) (lf 94565516541959) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460010125) (lf 918828888695078956) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832836757) (lf 9298276032309361573990) (lf 14832836757) (lf 14832836757)) (node (lf 141303956283609) (lf 5903633724897170210836) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 9731956877) (lf 1135019264605519877) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 9371954891426951331886) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332555702301) (lf 1022435872735952918) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195149) (lf 8117396142730743578656) (lf 3195149) (lf 3195149))) (node (node (lf 1269907) (lf 136347495727109) (lf 1269907) (lf 1269907)) (node (lf 174830805049402) (lf 8486466146488078221370) (lf 174830805049402) (lf 174830805049402)) (node (lf 9076870068535266394310) (lf 1022438074040942648) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309881) (lf 891809489551409200) (lf 3309881) (lf 3309881))) (node (node (lf 810742502202318980) (lf 963872580610506780) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 1663051) (lf 8486511193479468286030) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 7969732107153134878732) (lf 7449731119) (lf 7449731119)) (lf 3441009))) (node (node (node (lf 1138699) (lf 927840488210939956) (lf 1138699) (lf 1138699)) (node (lf 97318524510351) (lf 1008900881242652716) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232775721031) (lf 103363489062924) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 846773496901402644) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 1135020364721520718) (lf 12013756563) (lf 12013756563)) (node (lf 101167016493206) (lf 918833287546896436) (lf 101167016493206) (lf 101167016493206)) (node (lf 69825498701911) (lf 140752723329050) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 972865486751203360) (lf 3162391) (lf 3162391))) (node (node (lf 10478164982626875817996) (lf 1144040757645852677) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140749837828256) (lf 9371981919621785370682) (lf 140749837828256) (lf 140749837828256)) (node (lf 136904835915945) (lf 124807723647038) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342661) (lf 1153040264211398712) (lf 3342661) (lf 3342661))) (node (node (lf 3288670247) (lf 1008919572671741980) (lf 3288670247) (lf 3288670247)) (node (lf 6241755205) (lf 9298276019115222040654) (lf 6241755205) (lf 6241755205)) (node (lf 111830139851395718072385586) (lf 1044938477039058956) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p28856 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x444a891c35d2245449e0c284d8a24b06bc1bf51238bba202633c8808a24304dc8215047806e00ec823511f8c2e16dc340c6790d011cfe3f1873ea23b3c8c74882cf1eed411e261846e9fcf05bc67446838cf21a0a7c4c22b1fcd3e1e12885aa9d7b39dc6ec816f1d7d20263409047101137267c485411f0d1d8e3b18dd302de3af23b1c16902ea3722367c6cf0ec5446e409908a8f830b443a9c7c10fc61d4a88cc1751081445e3df87f30e794426310803700720aec884511583fa34f2879d0f300bd444e1928300a223168c132510f8c3e4436192863d0cdd442e3f187c0a2130c941765107898611ca373c03f0fee1b9c05b51058baa153236ac7eb0daa017a881c797033e1dc4391510188a64336866805ea1ab017c86a81c8a1ff185c2db853305da070c2a2868121fb1efc3f98800a1f7124c0ca50f98f361bfe3fb86fe8fcb1ffc3f285fea1ef067c870d0e10e0543d63ce86f58ff21bd2879d0dd0da51e7e3cf87eb21e31c7c0d350ef8276410a36fc0ef0231056e0ad86dea1db0efc82150eb8092012c18450e98c361f9e3f987e70bfd439e3f5879ea1cb1c6c871c7f70dcd43863f5871ea1bf0c9433847918f2243763fc86dea1b70544074807ca1b301240258304a1af0c943374931925e24c403e50d58e4a1b4a869c4b10daf017c36b87a0a1a3017c22a90cda19a1b52867c79f219b1fac3c947278fd61c9a4b6c96b12da01f2865c15300f9432625b849c8d5b18fc2f086aca09b13c482647998fe61e62863c59b0b0543163b9876aa1870a9c14447cb8fc61f2a404c8090ec61a8633d86a10bf60cda860c9730ff542fe2f88293051142f62cb8fcca0a714d482950bb8c62175434f50b98b4a135a85bc23b20e542d61d0854ca16708ec1a88feea1630f6c03e50af8e361c2e3fb870aa15b1c84855c6d700bd42a638f875b8fd61d6a3afc7b30ebd429e32186aaa14b15642c350a38b9e1a7a3ebc7d70b2942863118696a13f0b2416583ed87da136284ec5a909a1426e27484d08ffb0fac26846cb8d961ff2367c6cf0ff61a02847d08f0f31426630284708d4b19ec352509787623f3a84ac5db0d491ede1f585828d9b1b343db504180be410418d50898c4611c283fc5bf21121a7a825d07f2095424e32484a0a12319240948308a11f1fcc407508d87e60fbc015508b8cf618c42ea86a08aa714d42a95089a0ae1a12843c53b0a7e07e23e8c6cf0fa21652842c687210716543fd880b0fa14206311869487db0fdc1fa802a87d30fb41f4802aa0ff16a482c507d82ca0d1283dc4e909a541e62b3854ea0ef1f2440750758a7a14fc015507385860d2a838c3eb09b141be1f59058a0db18cc281869e8f171f8c3c5506b89f2170c34c50698be2419e3fe87ff0fb941967e987daa0c7173c830c67b0d41412611d90489de73bcc74981751c0d417e11d828ca0bb0fc482c505b8c9204a4181505982ca136282bd04710111f263f987c8a0ab089c14a82788fa71f4c2ca50538742154a828c6490252128234fc67b0d3d413e27b904d8c461a4a825c2c3209305941a5504790161fea3a2c7e30e89411631e83250ce5410e18c805f20831d7436bc7d90dad155e1c383b48507012c2ab828303f10bbe01c8211036a076a173c2e70c0a0bba055c03504b602aa81fc6f502b71fe438e415982b6002c0ac503d81a6067281dc0fb0c1940e615e8342a06f0aec1815035806e0aec16381129f9f191c7e75033806e052c03e455b8a76156c2d55031836a0762817c62705d50f9e026838907ce0eca816c2130422098a77bc3cf078e3bda77ec3c11a1d3bd677a8efd077e3bda77ac3c507963bd2815c0f9022540a61058310a04f03e40a58112a04b01341eb807ca04717bc7855021806a407280fc25f2031407607c82e30225406e80c80ad0b8e098a80cc03501551c963fc87248f031fdc3c050178c6e17a4356432f865a0cbc03e501582ca4022809c4e91fe940462f5843aa01f057c0b1802aa01b3f5c26c8ae387ea0ed24b9c80b0ec502a662e897312e240440af8163201e02a42688ae309fe30543248129093a12841d5802b058a14fc803c45d0c193116162832103d60c02571d01102ca2dec80780a902aa401c57184c1818a17ac21b44bf8352047c0ca40a9946240348088bf10a02176c807816516f6055433d897312e2404c2798c5b188a401c3fd8ae30d9e1d8c404869f0bf618a43158633067a316460a822504520c940948a91060e127418185c7054e07b425f84c10c1616ac03e8285015206ac0755013a01e1342808c4d9201f0fac1f8900d977610f45f84fe386ae3f8a622c4e10d0a16dc622500b86a23f6a804c235069e0d1a7f4c5c11fd1401e33d835d0bba08ac3528feb06753f96299861b0b763f92802c3570d29400e25b9001825212727ffc7030fd61baa7fec6490c193fee19582ea9ff30b0c3064ff78d7e1a5a7fac3f109a13fce1f584d69fe318642df86809fdf0b0c1a14fed8cf61a8c35285f30b1a1a027f0c3390bee3f827f5c80d0ecb1ffc3b24fe9813a09327f3c2b5066d3f960e385489fc713c434d4fe18676163c3404fdf87b616227eec6e70fee1e3a7edc1651fb30b0c1a24fd787e213627eac595101a1f4e3ff87d29fa7202c4044fd18c461a6a7e7c53b0bca07dc2b14fcd8c861aca2c1c4f109a116062c0807b0b05) (ReplayFast.packedGroup 6 0x25cc35052078cfa481c3df876710221a82903c5f90bfa481683092039fd60cda900c21903b541a68348686a3b742348ed51ff8c7a0c02858c03b21613e5e3d986529dd33e5c28a8ee8a3fb43f42a151fb8bf60cda8fcc0f3022d47de04280b69eb30f341e38f58a3eb1c0c08b51f38c8e158a8f8d15b0d0547be318908b20ee1f52405c3d3101547b63d9880ea3d706cc0e451e984ae07628f3c5bf0d09479682b8684a3c718f489751e1a0ae1a0a80dd01b0519477e07280b0a3bb1bd438051db8bc616aa8ecc0df0161475e2ee86a685a71d4416951d5887a2e7a8e9c6110d05474637186f8895b42ac25651cf8bba2b62256c7a10959473631e9196a39707dc18447918f22028a8e4c5bd0d09471e5aa843d168d465631e9194a38b189c30650058b8a40128e1c5e30c8a0ec42af51c1838e186c2a251bf863a46f615d902ea35b18f48d6517f869e45fa8ddc6250d2946e631687e6a36f0b140fc51b585760c7c17451b384620a328d8c2310b5546be1b98302a32716f48c951ad8c3e437a8d5c5b70b7e2a228cdcaff087a2c321a0c3410c1912ee25d919aa353191430651a78c32467a8d2c6b90c6f18dc35751a3810e00aa8d0c5e90d65467e2df8686a33b18e48cb519b8c76465a8ccc6190d0d465e3109195865619c28c9c5bf14c10d1e1208346a32315942b05039847640e28c7c6190d0542b6856819ca31b184489e4ffb8c423fea8c5c5a904cd462603a8398a30f0e542365185875a00aa8aad1550d65460e1149181856a0cf28bfc235068545f62db86170d0d45ee0459018a2f3074c13150ff87d643fa81cc34d207145de2c1859b209945d63b98792a2e7442c2a15171894619428b7d0570d0145b60dc81d6a2d70e1c1d9514d89f245328b4c5e10c7e0f541ee855ea2cf178431f85630abe085c2c55165871e1dfc02f51638ca245863ca87eca2bf0c2c174515d8c3e1314338515b8d961fba842c3e1210945661118584a2af184c2b48652a2ab168c1a351538296044a8a8d03b0225453e369874d05453e267c48fcaa29b170c34946758c6a204433a880ea2970aac154807c8ceb1f2c3cc87d5091615942518674a2930fac27784d0a28f17a4358513d89ba444e2de8686a20b170c27d8692a1ff13ac26850858cf208ac84250b58432077a83fc2210b09415615782ad00f94076369874d0549406e070807ca01b1294328433f84560cfa7f0c2210b1110ce2d084329f133e0c3278fc090170e1c1db47ff8ad219423fcc045228d1fde33c90fe8fe719e483f47f1806a406a3f5c6791fc11fa631a90b48fc7013480647e18a6a44f23ecc64920011f5e33e8f888dbf010436f47d58a6a44123e7c2c322251f162e990548f7b052c80e45518a6a154219dc67d0675150e2998542820f00bc083454d8a6a15320e7c031039d072e01881ca839b00c40e641c9806207221c8c03307210e3e019838e872700cc1c940a3805a028a04fc02d013d028601680a08233010408c411d8082047208dc0410235045e0208116821700bc08540b5807e02d205cc03f017102de01f80b6817700fc05d41e5808607920f3c04303cd078e02181e283d3010c0f4410d805e0432084c02f02110e9602283a4874f01141d343a3808a0e8a351c67b0d45153e29a854e8e771ffc39d47b98ffe1ef23cac80b0f891dee3ec877a8e531f6439446e38fb21b8a3a5c7d90e951bb63ec86ec8f0f1f643ca47858fb21e1a009c7eb00251de63f587788e671fac39947038fd61c0a37bc7eb0ded1dce3f587848eab1dcc3aa47438ee61d0a3c6c7b90f191c663dc87188f7f1f8c3eb47b58fc61f823d9c7f30fe11d463f987508f5b1fcc3df47718ee21ed23d5c7710f551dfe3b8877e8f4b1dc43e747978ee21e923c4c7710f2d1dde3b887888e9b1ecc3a647358f661cd2395c7b30e551b1e3fc86c68edb1fe43bb470d8ff21c32397c7f70f591b6e3fb876c8db31fdc39745ff8fd217fa2cac7d50b29017e36d805e8da71b6402f46d18da6017a364c6d100bd004e36480128d8f1b1c00950798b9a14d483c50958cf6425219bc67d066d0cfe33e833e867319f419c433d8cfa0cf2343c6790d0d1a1633c86848d4f19ec35345458a6615122a3c5330a8d1526299854895c7013457151318a7a44c2141c213050502ae07380aa8aaf01342ab506d8bb641b2818c2112061409e01b9026a05700dc8155021829640820fcc04b03f10ede02683b6877701341dd43b5809a0ed21d9c04d07650ee602683b883b300e40ec40af806a02ba056c0350159070629f81c0871714f41c54113806e044a063c047018d158e29d8562816300d405845618a7615822afc53b0abd075e01c81d683bf00e40ef41db8072076a0eec03903b90e6601d83989fe319e47f8511b8072446a843c04b210d405e35c9016a28f03741e09100a28b024c2d551439ed63d8c3278f4aa2830edc29e860ca27f169c2d2809920e944f62ea854e8cdb180c303866ca27716ec0e38248a273013424d51378a7e169c0ed82649e7739341388f3aa26b44d428084ff17b144d65f28503181544ce760816b1bdd3b0e74381691d85441e31d861f096e19c233bc61f220d19d633a86010ced44c61ea83d9071544be30f860ca237019401081da8ed71dac3b9911a8d9f19e4367512d806e00ec26d8474a25708ac89151298c7a)) (q (ReplayFast.packedGroup 6 0x5d465e5307803a0184056530585c64ae2981c51d1b3534f604380c6853f17bc14f4d339a66353c0ff8d3c9a6708341018d32a603366468885111a29366628e85151b314bfe3828118a5fb34340b48cf4a5f71efc3b3833ca5f317bc6a54a338a7628ca97bc18506051da638c8768a5eb046496dd0f90955223e23f888e946728cc96d92f38ade15dc51352f18ace2cd295ec14125794bbe87180b4a5db056c0cf52b98a7e4ae2975c53b143a15a450d52e9a5ce30a42bb8c30a5cf15a42b78c2a8e9f25cc3a752e59ab2100463e4ceb99de33ac1678caea5c704bc08c52e1808a010466e52df815a008c08952dd9b5236743278d62a5b714ec96cca310ad228a296bc53f25ab08740ed429f84e20a7a969c21706014366303860b21b1486601b9218a5a3181c3058302a59f34bc66582cf1ac128ce29d8a2b945628e42b38a32a59b14ec4e989d10ace273a19cc76506714b2e29d806700ca16123b5c35d0ed61f5a964cda11a2e05b40bb923519fa332c031902aa58f4b1c6448175198d4b1e0bb817918dd4b1668f85411ab14b0e50e8567143d48d66d0816d24694ace36a92b2a5831b6436452bf82c6057c83a52b98436076a95bcd071a020b3c6584ce39b2636642428ce2a563084c0fc523599fa36840bb81791996323490cc0f922eb022483a50a58a76397603c80770b09395e2e7862b20c1226e1eb90a48ab301042ac8e208daf1b5c255488f879a144421083a322ea113a2aec6d30ebe40a22acc0431c6a32ac0228e55111e157490c80451caa010c71a888f0ab239742ae92b11956181417a82ef1c8238bc44d8e57246a119472992b71c35223e95880431c6a011472a804919560bf417d82f51c82223c2498497220e395c17792c11c5e226c72e488f9c82010c71a80451caa202c72992b90c3e0bbc71792c11cba226c2a08e57111e119495f52c1842e4b0295cc0451caa202c72080431c6a45041ea83d722ba395c1778e5d1ca64ae471752c187ae161a44dc61f2572193c729889b08d64afe1678e1aa57b03dc08952bb869a3f62958c627008638d465592b0a14b085c85252b98c9e15044b152b7859e150444752b587e210da24bc4970c194ace38f81a4a5630bf490c52af836a075a882c62322090d0e164823f06854ab60a481129563111c2208ab0a557171c13452a9829a40aa943c613250d4a9e07284149037012402381969033206c40c909f82ca416684f9058a54b187c94a44eb87d613ac26a51c58a7619148e252a388e6103423847118dda1c42950c63d06054a7e8b7869e8fd314d43f4529d8d0e49568ad86508c7f18fc92a529b8bce3f3294cc7950ff54a5e2f386b2a1e31b5487852958c7a3fe282cd05902ca16a41a552938aee194234dc5c309f61a6a93ec61f24f94a4640787b30ca146561a982e8a2e745cc2a246918d2227028b0c2bb229b192418149b189e23f424d7d1730ca126b627d8fd0933b19448b0854c8d23188c36089bd0d2213dc34b4691a29a26c42d99195137e3fdc827859b0b8a1a444ce89b90aee0d444d7822906aa26b415a81c70a8a1eec4b9833d251f055426b45ff838e17fc8858544a4e708740ef51958d7a13dc261904f0b3216b42e2899d137246544d681c708da26e47fb838d0a9211c43e181030eaa0b541599272a33b0f6c1cc515f8c86489a7fbd15f233a27044dc861b135a183c27883551fed4a361148336a2bf457c4df527d8d7e44128cec6171371457e30989b89573190c1804ab787ea0e6225dd11f097519d6408880f22161ecc2a286530386457a25dd27d0b621a1434084db09c617d43088619153a1ff455a8ab92026130c361832b156212ec8ce8ab3156e41b41d085030ce949fe93f8810a51716c434247b98f721f727cbcf97101d4a262bb854522e6194a943c5770a8545ce3dc87ee8feb45cc3fa5285a23e26e2941c4e10d094a062b38542a4ff1ed42f8527d8b621a1488f84e1137149ee1c684db08d949e631e831f206d49de30c8680a4eb137434252738c7a1832938c2b323c549be0548c30a4db0b3c0e4526b8c8e0b140fa8300a4d31ddc37852678bca0a2292ed25d0d914996077810a8833165c2d08412882310642cd8410a207036c881844ea4c7041c930c31124bf1d7c37d4285850a46c20f2c54b03c9497637f8116a4b705d4084525981e205a4084479f8f3e12aa92bc66b07ba161a21cc7770e1110ce2198438a4ab1784359429f8da61d3414f52538a3a3f02928c589249f01dc266524d80e21332925c117001e078a924c6430d5d491e1eb83b8a363171c8d8524589123ada921c15109993f2e2f78fcaa48319ac2c446e7810a1b9a834c5b120d148fe1e286d4a47b0aec8ff523b8c8e17940fb8560a473189434d4307840e00c4020813121550bfe183860905fd48de11183dd0cd6162a91ac4610c1948ce0248047032948c622f84d0a45f178c3238560a45b03bc084522b81de48a608491dd0dbd489e15d860ca44b1834911c1b903b5488616e8112a43f08742c5521d820e002c04f521b85f20bcc306521985f618328e8d1d10211485e324849ca42b03c40b78108870f0e1c1cc5213811202b2908c081016e0284374d0dd0dd1483e08391dd02314836163802a8173020405c51f5a3ea1baa387c0f302ae0464381870ea417020c04f920982ae1c2c36e46a19fa6) (ReplayFast.packedGroup 6 0x46429f9c1e106160c022cac7ad0b2908ce15f823327e550ce2cd85a904d150c601c803504c150be31f8580a85b17a47e64bb78b6616bc5db45fd8bfa1efaa15c18b05fd092e04e85c1049550a61f084069dd73a2c6fd81751dd5509e2e087bea84b05ec77554238ade17c2a10cc65283f313c2b48c5a98bf15dc62f541d8696168c7e652898b5e4a22a0dc08b01591ee62d78577250e1ee42f854198ba617c2a0bc05f0f12113aa0ac04d075e00aaa09c21503f150462d084d898c7159c631540f83ee499a8e5c647239550362d0828ca81715bc625540984ce4dbc143540784ce4dbc8d9540582ca134aa01c089015d45e61199178a80307dc323923b060215941858652a7ff02fc21953fd847207cc0e053fb8b6e185c2a243ed85820fb29fcc3f700554fde0fa81c0a7eb0fd426853f383a607029f8d10b07fe4a1a97dc22b0bb219f497d527f8b9e16bc72b857724fd42fe2f2923b03ee159485f51bba2de1fec2c891baa7df3f3c91d93ed87ae0eca9f5c09d1bb94fa611382951fe24f9e89d93d98e86201a8b7d16f20c14a3615a928ca6a704d49a9535f825e4d7a8edc53b23b53f5633d8fd4a79f081c9a15335826a4cd29adc3bf26b54d061019340a66f04d499b5263826e498a8a0c04d22814cf6097933ca76718ac9d953718a1e4dc29c8c12f2721495e1119256a4a30f7492851378b3244da9cdc3d127b14d4609b93cea32b0c748ca5347826e4d1a999c0d127354c460689310a64703449a85175806a45d2977c0e32665496e09a925aa423032c90841e584060792936c20724d949061119240a2af18b48ab51eb83fa47aa943c5af250d48f62cc9322a3d30c7c91e47e98bae1fa205cc0cb017146ae10c91e8a32716c48c947e18b6246aa3eac6310fc11b7e09686de8f9f18c43ea47bd8c7a1f3a3a3c0370f790a8e06782a325de1d1a9a5c0872695156601f85589a7b037c69e49ad8b8626b28b5c3d322d5155e1e98556a06300e481853e58bd603141484fd58a6a3f5484553c985824f229f1c1751d054f860f08300a7bf43144038682a37725cc19b435986b246ea2c6c58d0b1e4812865c21f219511ae235860ca7bb010409986d4a28b06cc0e5427f81c6031c13f9144a7b705c408453d9827e193c25853d780661de436a8009071d4f5607393b8a7a7032c04084270a2a4d447ee844ea7a3168c2d4843aa79f0b3c08653cd8b2e168c13153cb8e961c8204bc63b0941025604b80950b554f2615f802aa32b0aec8ca53c788de11b4313902aa78b47dc07991f4a49b438c37f80b70016045a147c07524990a1e14785a3050d4f0e29a85cd0fa14ec69d8840ea783200c8858548a76f0b0c9db52818b5e4a029dfc31d206d4ef63028302a77703949dcc08920314ede1928302a76b16c493b53b38c224a7a89ad13518854ec62e3901908214c5e0779316a6db0f1c1c2842126d948b6096922ca38b471408953afa1561e8425753ad8c0211ca9d5c24503b94ea61638100a74f100c0bd93a581024e9207dc0fb20b54e9606580a0a6f70e149bd53a38a1a14129d0c1b303c54e7e01983c721554bb697680a0a73b0f5403e539b810a4c429ccd2e724dd197632e866320754e5e02290f0a72b0fe422753938eee017a9c8c169033d09ae167933c84c309842ce826aa71f0b34188538d8c8e161a9c5c1510f214e261eb83b6a70f1034056538581ca02b29c1c0e520314e0606b840101414dfe04180a0a6e304d49b8537d8c824a5a9bdc3c107454de608b831926731d7c3835317825a4ce498b53778102032c05b5375833a42a418c53738e3a069a9b8c0ef266d4dbe04380df01594db624483a2a6d745249095369889e1e4c3c7877921c60e3c00680b6a6cf119490d523f808a48fa9b2c017003e01f29b1c015003a01f29b0c3c10842113a90ed0dd2439497e92f810ca6bf0104856535d8226187c81d535b808a0e148b253598bc615829abc2e122a5496609a9258a6ab0b84813408b811602342d55353805e069c38e871f0dea1b540038108a6a3109c05b534f84ea02d2957c211255d4d3638f819ca623108c05b50a1805e4c4227bc4f721414d2e06f90188f2300d4072807c88a30f1c068840101021e442284783877e0e141d1838f0eda1e0a9a4c6110d0110b6216842f0b554d1e07882cf020d4d1636993438ebe0c429a0c043078a152c369933f8e6a079a87bc12f01e643dc08b50f58272042487a84aaa67b081c188533b896e187c2395229825a03bc0b89228a673477408452b381b24aca13fc09104fe031a99bc177266b067c81f8108a6670a040fc8025018d4cc601983c921554cbe04280b4a65b1214672532b8a3a321a994c08f20e94b0e9618a1aa64f147467c5175a60e45d2991c5a726454c96303860b0c060ba433990a502254c2e9858d54a64709a49008266a6430c7c95c531f8c060e34239531d84de0a6a98dc54b16154c66096931781de045a595c6070c1606241844b298ace2ef2593c53b164e2cac2b78b28a22b0f3c1e38d8a9a37346c88a8d2ea62b003c0e45313827a04d46625311a1561be4084530fa57a332a7f1c5c50c063f8a986c039006a09a2900c53f240113ee27d8398a5e3182c303830096634bc4598530b997a0b3c6914d6f8a3a35ba68dc2090406346a86ac1b321a94bae9758a20a43b1bd490e53099902))) (q (q (ReplayFast.packedGroup 6 0x487e1eb921ea86b18143009434aa37011402191baaa2f0eac25054cf8c5a16c42b7929ca53316c4a2192990d0d522618e905aa7c31d741884f978c563e5ca5c50c781ba5222808d3e12885314e2b7856718a52dfe261861f0ce12df635d924896f718cc34f4b6b88622d4e1ea83b683d707ac5a98b6b16bf1b045af4b7587e240425afd0c7209d2d4e5ba8b5303d62aae1f8858293cb13fc45cc633214507ae5be88b916fa07ac3fd951683d72df44f28b6b16f62dfc0f58b5f0c6613fc7e9906d0d3e2d4c2ee943d15552dee5be89e516d64a6c5a98b7588822dea45cc9e511722daa4f2cb7513ca1aec5bf4b7593ca49245bf4b45823e0c8c18149e593ca43fc5a249e596ea07ac5af901316a6279483684e3299d401e315869e83d707aca8c8b6a917717141ab89b0917313844f241eb83d645245a241eb887a2d4c09488b9117607ac828909107560b1c162951a83d704a432488b91176401c10a81eb20b60b1c25083ab2a3700ac061900f032d401e45d88b9294a421c0fc82c50c921f648038ff4a94b04a432480c5032a5294a8d81ed093a54760a8807d07aa10caa8dd05121224f941d5823d2419529606285eb01d25292a8cc4b30fb1545e8be8b74a1ab07f486a524b8e061ccc9255515810202d2a89c25b27a9544630e8692a7230f6401d804701c6432a8abc0cd2722439499747f5a2ae15a43fa550f829240aa6f9c3f9013a137c6f950fda7f643f48be550d871a040c23a550ba5ea000436b548181de4282a12c60b29014fde0ba94248d4f18cc35351bb8c6246ea875c5a721d52ede2d88bb6a3830b149fb46b58b764702355c6b50d554976021925c8ceb184c33a47c18b7647040e387c0aa1317147e85507826a4282a82d45b01c60652355c4ed2a061a4c26886010b421aaaa81c59b09a1540627992398b8648e2312c62506aa1a5a057d403015e53fe1fb84d8a0230314808523986aa48e2a7ec577145d47c68f88654a41f03bc90754d78c8a535aa7dc5830b363f42a7cd0fd0d0d03ae05f80ea94cb16cc53254278bb6509aa7bc44117894bd609992f4a9eb06d496a54518b7a5142a79c39908e953c60aa907089ef1b0427b54ef8cfa08a42da87bea9db4a1c949838d094611b2949c613252553ae2208447171d2be62238af8a9d3110421e8afea9cf0f6423a54e58462501aa71c6130b7215121acc5c506b1538650291b3818a0a9c2f591b2a9bf1274a6ec6450aad536e2b787e8a9b313c4269433982aa0ce214ec1ff0539535e1d884a08d4f176c28186a684b319142f28560849f093c12c85aaa81b16a4a0654d581820a32a69c651094614aa15fc64523520afc24c54c180e25302a68c56f0f9d092e1138295049546a629d91a8a99f415c8be54cd866e430434346998b8a1a62a65c5b10d0d532603882b0a98f0eac1c54a818b7e2a02a62c5cf0bb62f820c6c049008e0632169c2d310010afe15f83ed075e403aa61c5690b7652aaa60c1210352516a0d1c35706f906860d08053034552fe82b906c935f15dc4d79286a97b19f4114942787c2509aa5dc56f0a9952e631590a28bfb08a42da85fca96f3fac72b513b8a7616046d45117a22e44eaa5ac6490d6e1aba2afc6470abd52ce0449384a9630ad416a54af85260c2c1bf54ad86ba395aa55c1c723821d4e3a982d48e9f0ad411481c7067a1d3c16a47698ed20602a54c2b50c5648161ae85dd04564812a53c0c50bd6529626085a9051917fe315867b0a6615dc2ff54a3a0620bfaa50c33d12e61eeaa4fc2b51649527615d831d0601526e7e685a109a110a611e829087cb06641bf43e3818a0652199d0e102350ae62d18266856f175429a835d0f960ccc15c82b70f7e0f941f184290d8e46ec3e787310406078aa4cc1f30601525e906949587ea1362a49c2a704c94fe69fa93f909a152463b2833ca37717542a95123845216fc891458d856a16348dd9276a91f1b141bc548d84560cf2a45c57718515226105855ca5f714d41f092faa90f08c4153940ea5df084c97754858a6a4beaa41c21305615206301947fa0620ba2a3ed47d15f54836162920ca61b16a41fa83f7261a00aa6f9d47b1be551f658f843f160d51ee0579403011a135aa3cc6410c1951de2d284d0a0e73f4c39c4fd58baa3f52120c0af28060904839547587d6059427984d6a8e71774830545b832a064404780c6a7bf4f7c3eb40a38102032c051416782ce516aa38c6410d5d3a5e7828e9702ea382aa37c5bd174d51b60f0944295232a242b48a90a8d74a6c5615469a5362c32a33c641234151960948194a8c7374c2008ee6a8c30fac20a545f8c8e0c028dcc5352371517634187558eaa201a875c607058641cc0b090eb28b7057483a54598b4a1832a2bc16509d517f62fe833c87db0afc1f6455f8bc6157aa2ad3c90c19188631e8621063e19caa29c3cf0da951461f087bea10b16f42ef9084a89f159491d544d809601342b1544b8b520992a11c5cd2845512603d81f8a83b0594a0e5447901610c2a22c1b503f1510e2e6856f0c5a153aa20d0e5033d4bb604180d302d64bb2a1fc56f0c5a194aa0ec2c328394ff616293fc89ab0fc426a543d87e213028dac621236950ee29a85d70f7d50e60aa833ca86f17ac1f885aaa86b07dc18051918b6a071c2bb92890a8a17ec3e042798e8a1ed413c85f103c2) (ReplayFast.packedGroup 6 0x32a46c182731a9d30ce51b8a410ade28f260ecc1d1d7e05cc6ec4c1d82da05e46e54bc3978639dc0bc8dc0978705dc5e14bf9a17641dc8dd4bc382f63762228cfc91eca3c9c7d88e0b1cb23f1c21385ef048e11425c0cf050a2a3f1a169c2d30d0d2dde9068ffc968f1844a674b219f76108c72d47ff8c5a1ffa573c5db200d2a4e9fa900f09a526168c7875505a923e6085800f03992306024804d0941179e47c88f50055048683d84e9213612cc09043ab813a2f1a15fd04b0bce2e1445f88c1130a2e0c15f8b6d09fe14045b08b5507e23fd47eb84db02c60ec40f58a9310061f2c828839b075646ec90681e121212a4e34285bd147345245a342bf89d20afa4c3c4a30fb10afe2f38b8520262d542818b6109a6134446088bf09660afc090c98708da04849e349878966134c87f8ab700f20f4c815953108e10afe25984d30c4e0afc23685570936061429549858bce2e144c38b610a0626124c3c98709da4fd431188c1117e13b4269900f09a2169432482c50c19261e2f38b8516da14044c2caab16a9179ea0e85e725362d522f3d41d0c7e46942f38b6d09fa2d84a5a8b8309ee18440f585d70c5a41443ec839b094626745bb46b1896e1f622f3d41d0d5e1aec32085e716c2507427e8b7d16d9179e35885a10bce13640b28b548d4b11fc2428eb88b0701349ce44f789ee2e044c38985213d13de27b84f10d4a2f0c2b08ff50b051a963db84f78ac231948a48a391786138459087fb1fa613dc2c1c43d17f113de27b86a518ce261c4c283f11fae0ec462c908b06ba529457344f78d4a319c2b08c1d09fe0cc428591491786160c63286c50b7a137451c928309ee3e843fd835d1fa62b9c85d8c590c8e521c0fb949d06b5160e3528c6729b2160c0aa859b07e226c45fc8a931fd641b259ac6c51f811a9694d8bf90ac210f43524a9386ae0d54549918316691a8e407875110221cfc88585bb04520ad430d81c70d6a0924168953505aa15241e5820d224113de63386a320ae2c8213ec35509ed09de13e859104ed15862b08ada985b08a41ae8c098bba0ada5f1c35109ed158627485608ac704540f082fe8ac34524a8c8ff5183a2f0c2b08a3917c6319c5fc850322ee31942718fc68ac3134c9fa8be318ce261c4c28165201e058c5c08a39241a15841ae8ae70d8207cc11c93e50ac631948488bf918b20eec60e850307423ee427186a5a2922f0a2b0d3f5130a261c0b1900f02ca2e04906815517c6319c2b086a515ce08e42b181f327ca424462c83bb17f230741d085031f4d158e0fa90910ac51a96115833a8ac750f49f74561930a261c95f8be318ce4314409908b18b2191c0fa8561213a42441848c1d0d4a41b4a398bf9286e2b9a2b0c1f50c8e165c2ce85630ac2487c8e04be38d7613445d6c5a1214d2c86590868296df05d46fb4b218c2e3132352cc670c6604a460e46a38d4a1a8c84590950bba18cc62c8bf915ce425c60e47698ed20cf256dd1490aaa30fc5d68aab17c610fc61c4a83829a40ac2694a21aa7646a426c83f7292d251e83b87d4928b0ad430c94cc928718d4829455582461554a168ada8aab28848258b6f0aaa45245d684e30d0a1fec091867d04564a6c7e68be30bc20f8461993c31871250631385a507ee515221dd45909b10fce1f980c30875202629985b72106447a367c6cf06791f8e3d68801223d17ce29d85868aab16dc6164123987231042aa812315050ade40482b70bee480a091c123101a1b2c9f64123a0962dbc11485cf0b620adc1ae812315b50ade83085f31011048e2d882b710061fec8858973024630cc323923b03ee1594a4e8b210d6a30b2091d04b16de08a42e7853529de0f7c09184c117c50ade2d893b50d0a2c8426d82bb291230248368ff517c5048e85d863120962dbc33e894512820adc19e81550245155662085b120962dbc2aa8b21276a186440187fb22561f2c7e98adb290e30cc8d98be320da3024828839b0f9e159c61645558b62310433f86c520962dbc616861722562b6c12cc353063a0a9c1bc4123928e250caa98c090fb2414426c83d50fc607dc12c85550b52048aaa9d06d287a2f8aa3fc6b724910d6635b83590c86189c1aa831d28fe5272aa8c5b10d01553e26d8ff4a7db447c61643898ac615841c493ecaa9b0554a4650c38462430a164c21d03b108fe164823f06950b0e1618627063a0d34174507da57a0c0a829c5d720a50af615e907caa970fd41c5554989c616f48cc50c38bd2430aaa3c0890055048e144914b02460c8c17f469986ae1a62aa2c191011e0652aa1c627007200dc1765541857652228afc6271f9a167c8af553f8c5e0e842eb899ca01b18bc806553d87ae0ed225ecf5d0a823c52090c601097a048424e54d789fa282a9a4d15b26910ec62f183b129ae062c21d553b8fb241441ea87e2a18f431c2f855398ad21f3a4cec569133954dea998310aa6b093406a8248aa6715e410393faa6874d0c38355318c021262a97c13b034e54b685483108abb03742ae552b8c5652e48f69292aa5318cc50a51fb8d4a1a8c2c891faaa4f0a4c1464dc99b923c6aa92c7290eb941f61a6907caa47173c352508589c64212357c6bb0d5d46162f181f5086e10c40619184aa4309bc83c5411a8223f329f9c8010f66200c3e5862d0c1e1814300854f27e6194aa8fc6bb0d59)) (q (ReplayFast.packedGroup 6 0xc023b0c8470a7e14f422f900f21710c56301904521b2181c30583151a2e0c0c2938ccb006e117c91a45278a7e14f40b4817519fa323404480fd006a00aa18ac603221a0db46bc43058362436404d867f017a14ec2c089912036366c1828da90c06149c2908d171b4244b491a4305817a14ec0d88a411f7228da0d8c0bd0a760c942c089911ffa44ea04dc67f017a14ec2518fef01360e34182830b064a0c742c0901b0ec200ec29e831500ea06c41cc84f525910c562d283151996119c81384d6862b180c081831509ea11c23b0c5b10a76290451b8a2f0c221fd218ac76119fa484c646817506291d860b483159af20d9468b43058136128c303860b0c0643643b0830501360e342518fef0cfe02f429d853f0a7a180c2c0901b20a611c459684f5062a076a829c6070c1641f2596c5b10c064b3c2388b2d09b6185c808d4f90a850c1604d84a313060c127fdc35303b1260e86c86070c16180c3b0d045214a319496990b0860b026c2518fef0cfe182c29f853d0c06406c18282ed05d611c41a984f503b20c5603d8398860b026c233867f09463fbc80d850b0a7616046b082cd21b200ec05e8305035e345a182c5b10a7648d451b8a2f0b9a3e9c2f880db041654ba04dc4a31fde02f42d8867f0a76180c18282cd063a026c30b83150c96160480d913b1b16358409f846d09b614943438d171006036c88595332a6e1d749988fb913050c56182831d059a128c7f7867f0c063fec8228d8b1ac2406c1e4813f062a142c3b0879709613fee04d8617060a0c7486c860b2a86128c7f780bd0b62181c2cf85a70a76180c2c092d1239a1fdc07b846d20ea136c3438803221615140e191b506d60c0410b94d5210d31562e685d117ed026e182831d094602f42d885a50c16166429d853f0c06312c5178fb918aa41148e686c3185e138434288050e32111c28e8bb90826026c0c181031ff60bb41a982c89f731844303860b2aa2200c3e59010860b128c7f7867f0c060c147dc901b064a401c968501b8d8a44ea182c4a30c0e182c30192b905de0c14803d2bd08e53fbe05e86030aca41144c84fb98a763ee436185811fde3ff61b38d789fdf362c1e48d2f0a16128c3018d61027e081c23684730a4a4af46d28d1719ca036c02084812a153ee625186070c063ee4338913a9f730c9489d4fa78fba1b2c3ef87ad0c06185c8be927b0a853afe06f807c9aab0ad41684d45a5f23682691cd311ac60b3c6664c67842e421a632c53b188301d40398584987f14ec29e953c9327185c83449918a7626442bb856718c1264629d940b18a91f8e2f78d5084ab14fc12a86db8432076232bc59f0b4e348c968456b9a2e17bc6824551838e2a521afc3d908e10ab6005925a817b314429d8c5d0b4e166429f87e3017a3fbc5c2835f055a15ac190831d0aa2076c61f456b98a226344c8853b18ba35546858d451af2083c09d80d90ad215ac82142ad855a169c05e8fef170a314429d8c5d0c1614fc30182a9054e076454a855105d23192156c5a7017a3fbc5c28c510a763174303860b0a7e0ab454a855125620c022a8c30b064a0c7427b8b390c2615a415a87c0855b0d7c05e8c510a763174303860b055a421c180832509ee15a46bc435f8b4e02f47f78b850fc6181c305853b0b020c94633830106ee085c13dc2a7210d071633883dd20fd02f629d80bd0b020c943f186070c160c0462c86650d864c0461e40bd8fc631444c68991131e14ec62e860b017a0c2c192831d18820d8c27b92b9167218b430985691a5e07146a781c701b22a548bf8fe3170a28f463482b5259216dc26d868705a6200c400810522161ecc80e85430792195a05ec27b017a01ec1ea83d918a2264c4c7853b18ba181c2cf85a50b4e182c82d92d106023084092908720ea03041468435054e2ff481883a11a5236542a08d8484f71f8c628898d132214ec62e86070c16180c33984f70ad24b746b08d171b360dac09d8d4f0416416c61084a7094a4aca13bc0fd265102f64c9898f0c0e167c2d3860b04ee4bc48438303028e01f48a580bd051909de0fd84a30fc631444c689910a763174303860b0a7a0c0c18081e103da08441098aeb06fe17646c184f70d7e31a42db8617223e200c88587450f9615442b5827b04ee355c9628d41073209cc64e818b20e109ee628860b0c0634042a08d0d08c60bb495b8b3884ef04ec8218319019a03643ab827704f61b6c115835e8aa3358468b8d4f0a86154409d80d921d9360e31686130ad2458c2a747e398a2264c4c7853b18ba181c3058603033231043f1836d06d20c0c180814318b219bc27b85691b063afc0f68aeb031230e275fc59f0b4e406c8434d8386d2167c2d3807b210e348e0c4828c98b3181c29d86030b02085c3388c4d87ba16123f1c199188231442d3860b0c063fbc6268b8509ee31642b28c671fc631a42db86171a460ba40e187e30a89348e30385a70b3214ec96b826320fe0dd48ae4c678aca314429f8a95059216ec8da8b390c364c2c15a8103295531660cc8c41189a13dc62889930c0e182c30186730cde0dd41808c59152a40c4a128c659a46071c59c4c5982a2169c2cc8267205a13143c84c4d98a214ec62e864b0ad216046bc4c4198a214ec62e85a70b320c9418e858109ee4ae459c85691a5e345c0e3836506de30fe1318a949873) (ReplayFast.packedGroup 6 0xf34255909d001e03dc66d400f9b12001c66080370b3e169429d853d08ee427423f8cdb1b0a01241dd87f520e9001e05d8d59026e035414f8d47000e320c0078d271a1a03646c485151a6f54b40d24d279afe001c641800f053e351c05d8d59026e181c30583032052429c0c4875719ea328c87180cf04e64cba003c0bb01aa001c0b78cf502ea429c68646578cae421a14fc0d5000e0a7c641817522750a7e83e80d5000e420c97e40d581763564081820b040e351c1758d26800f02ec00392d0801f02ec6ac853f059a0b3c6938d6904be0772003c0bb1ab204dc081802f0c1614ec301905322561d7437c8fe7000e328c01f86d10e4a035469382ed059e041c00781cd13a20c5c80d9066851714fc29e80352a8d03567f3802f20a602ec6ac8137000e328c01f86d121ba44ac37c80490206167c2d3853f0a7a00e41758d4701aa0b3408380ed001603c40158cf50112320c04f8245059240c46c58d37051617bc13889bc81ab02ec08182eb1a8e00fc6ac8137005e14fc17792d703ba34dc6c58245053d001e7f3912b0df2414c02480bb1ab204dc017853f22ba351c0038d27007209dc67a80f1020e0b3417792d703ba35a469b8d8b048a097c84a8c8321ba0352003d12b0df245746a38fe720a6012405d8d59026e00bc1679347020e33d4003800f04ee1b4401a87251906091c0e4515d8176356408182eb1a4e4d1c0c58cf4a27741f4686512b9fce44aa896c2130502421a895c02f20a602ec6ac81372156010c69b80070176356489582ef1a4e0b3c40f5053877a0f341e090531b0d44ae166926281ab020c06a809ea14f181c30592f68fdf1fbc32850978e3e1d6c135c13704d5420ea898d689b1b1bd492c40bb805e420c05d8d371fce44ac6a390971a1a04d46bf81ff008609bc8a790a71b1944ae1b18d689fcf037406880d71a8e328c6418fe71ad102ee8418215210e02ec06e80d11a8e0a046515083877a44aa05dc0bb05ea336c0969083005e42ac3829318a12f0dcc6c640bb842a421c136853f212e1c14376912d1a8e0a0465195150176320c20d8423235636146938c3f0412362a896c53b040a08346938d8b26421602895c53b079a44549208d86a14f14ec2f790a71b1543b606d819ea14f199c2c050a58c0e182c184509d88ee14ec29e84810912361c5a98d84a12f0bd498c8cdaa12b010c10186d0a107010c0208d3705ea336a83ec3751b19419e2b48d8aa0a70d846c242eb8c16180c12a82eb2401413e3ab8310a037192c7fec53b0b013fbe12f934a9fcf021c0554fb98c3618645464d818d86443262cc6070c0631643374d6f8ad2159c27b4d578be2419caa841c58c0e14ec30181c50cdd34fe01b853f0a7a023c07c802a98a316c42db8c509a4b05d463b4cbf8b32413a2a5c54b1a1d31ae20d855698c70f3c1e68d9a8a97340c2a58d169827304c6d44c578b6e185c9e0917c982734fc2a58d9696ff36a46c685411a611546628855116711d0e3a1824c967b4d8c80c47f78fee05d40b58cae8db714fc36d4b2d8a76088c7ef4af1a5460e62552cc81080235a254bcc751a0a091c6804a5383b20b7c1334991a692194a4c1c6b50f5a20047f847f79fce32c23b7c207041634722a7cd251aae0b3c65f45278416036415243b78a3636421b0c53b0a7a124c1db4315930215a44cc427b894611ca0d8c4f5073102f66b78d0a813714ec30180bd013606c42b28991221a1afc6318c56836306c418a827b059a181c305830306020bbc95e92ce862b09ec0d886070c160c0416681b125a23194852853b0b0243643018c59042e1994858900684f706c4303860b0a76180c18a858106c2149c110907f07ba19c41b5830104f65092293c1b10a76160404d86070c160c0462c8217210e1afc33286c31886195c9804361836214ec2c0809b0c0e182c59e86bf18b20c0218ac1b121b2181c3058d79062a0d544ec836106d2345c1818527261d0d8629f83151fc635e41aa81dd1a5e294c05e859f0b4e353c14a8247154a32349a5828c862b35e404d80bd0b3e169c59e8353152e0c546a7829515e20a241469031269634bc1238c8c862b026c521899b03624364305860306d60da412a910d1a2e0bb4635923508be4b72189c6b515090c161679262816b18d42a7409b817a14ec04d81b1060a0c542b292d1165a02d41b086c30cca254c61b85cd0ede4af407b82cd1306361c6ae864b0b62180c7d385f104160374189846d0eba136c9cf917d0276200c688910b06da4fec0e193248edf35742b2860b0c061fdc66292d7164a0b3c695436183620c54182860b06c102d618a83050362182c05a866506c3316489440b5817a06c418a92d1060a436404d860b0a7644a40928d81042e421c2c2826d00de0d8483a876f00fe030422686ed016a329a596c1b125a20c1405e85b10a76312c51785cd165a304c6174b2d860a06c430387618d862dfa18ac1b10c0e182c18180bd03620c1418a87610c06443436185b10a762cb46258c2f0b9a304e270868510061f2c29d8c4b12d643642cf860b20b644a40928c1303c241d431a89430aa62fbc1cd83f2965b02f40d88305062a180c88686c321b214ec2b38c371302049483a859f0b4a14ec2208bf70feb030c21b47618a7628dc2b38a2e862b180c82290d90c0e182c18a8a2f0ec21fdc4ec92cf05de)))) (q (q (q (ReplayFast.packedGroup 6 0x32ca0f2cd9b265a3652093c53b17762ef42bb8bb0820f150c08381270312328a0e4c53b164e2cc46b78577165d049e083854309f60db4650410f81e64bd2083c54309f6001c64b810707b61e3c08786671659043e003854309f6325c087810707b614ec2c28d07196204dc29e83db0732011c01d85a50b3214fc10b821d1a06340495b81271a22116c20a8087005603b408593cf0df5049e0218d0501ba32c401784a3079a356416490d4821f14f408383db0732011c01d85a50b3214fc23184671a2210541e680df010e00ac07680f7021e044466890b125ae04cc0fd8217044234046818d050062037492e41079a2e3f9c68082090062011c01d83cf020e118c68881271a0a15ac83e80dd03921c9c9ee8cd101ee41d40438a9705ea340c66091ea839303743c984671a26118c688851708aa0fe4201936f18e9049e0838047007614fc29e812701ae31d4043802b01ee0dc496841279fce34048968d0301c6041c2318d110176345c1e782090062011c01d853f0a7a049c63a8087005603b407b8cd102664972093cd030086118c6888d17079e34041048031024e42ac3d081c91a0e119c9cd85171a25072668b8d011a0600c409381b3043e40cc1e993411a1d049e2318d11027e341c10f903307a6152c1cb8ce90a76119c689840302e627ca083cd17079e32c40838c7501ae049c0e481370272341c9c88d1083933f9c680912d1a06010c68b8209006200ec36886f50392485467441c9a25a340c023853f0a7a023c13b802b19a203b492e4127820e31d406b8cb11a2e0f3c7f38d01041200c4023803b0b4e1664682856b152e099442f812704ee3344096901c824f31d43fb89a6820f32c4023803b0a7e14f406f8087005603b40838137025a04e46838cd11a2209dc1ec845b272233a41cc8d131a0a15ac80d82150a1a3452083c0470a7a14fc01d8087005603b406f8cb11a2e3f9c68082090c0615b406e8d05225a340c0d9812704da2bc413b8ce92036419c08386f30df21b6439481e50392343c12283d306c24a8c8ec506786e24ada80dc171270e344a578d12d2149049e89680470a7a14fc01d80870056181c3058d3d0612167c2d2853b024e511a2b6d36f1a2e3f9c680820900620f3c57886d50f261b4437a80470a7a14fc01d8087005603b4658853b07f21034689856d2142042c95b934b0cd24e447f1901b0ad6507c270845495e314f430180450082343c66883d306c22bc27f3c5a50b32419c7f3835f082a4d2c12f8d0aa0fb341c68b86070c06128c327867320353f9e7f38d071a2e181c30184631a2219cc327901b04aa342a833cd171fce341c303860308b63444339864f2036414e23382eaa03715ac27b4fe7a5720b7c6854efd881a4dba75fc047007616942cc853d07b2116c0a983991d7e10522a1c5431a312f4617292d6859314fc12282c9152d08561fc8d17079e14ec06e84550f261bdc084922d025604dc668807d1a0e0d8410a854b1461150e00386070a76180c7f3854317a20f6c77e4bd19fce32fa2a1c00717a23f9c2cf80070c0e169429e84f507320f4c24c84311b2e36746d384210a852f467f38529197e0f6c29e83992036181c3018bd0a03716942cc92a6a02314fc29e8047010e00ac6d4c60b0312061c0804bd18a762f44338858097a314f41ed839904462cb41958bd0966314ec5988b26997f19b46d48cbf1ffb336c56d41b187a606c27f3c45b08c645241af4efd9ffa45643384d9389de0e626c5c12d241d0a8e04082a29b1332142158c8a9b0f167c2d284369b0b04b4a4046ef8e6a1bba387c4890e1d35fe1ba8c8e8f1f14ec83f435f8a7a180c1af83988dcf034429d85570836113c373878e8fc71f8c6d4454388fe14442a14ce3890a4bd227dc4fb01a92f46301839708e205249b281128adb180c23844fb8ada169426880b3000e167c2d2853b086e155c27d84270846364a27dc00708b614ec2ab8607093206142b08bd117a6150c27d856717a913ee003845b0c0e14ec2ab849917a2136c29e8d7f07b613ec5ec861719c535fe6d285111b35338e2db9010997f369c2888d9c8a87001c22d84db179e149465f85428ac3338c2b0847f090233722b0cd8f0912337a2a1c53b17a22f4c5ec85b70c2e1a1c401910b0a8615942b385690cda15822b6cd47007e02cc00386070b3e169429d8d15196200bc21b855701a2109c6878efd28ee136c22d8d112602126409c847f179e2f445e985311a161a3c5ec85b70c2e45f4401910b0a86159c2b69100851714f4044840d23124e1a07ec04901fa0a2a6b4c6650b01356629e860307b62bc26a3c0070b4a119c26846e98dd2027a69fc71102ad349e3038049009a127a686c047234533d627886c499b714ec9744cc1859a4af2651c6070c1646ba003c5a5000e1342641c50f02f204bc0cf47f58c0611b206ac6070c16180c21d40bb808e34fa007ca75013a2e62003c00f1b12001c66085110175003e0038cc101aa34340a48607001e33d48158185277d003e0038cc11b1200dc0aa845f1b0e1fd4007879b21c61bfc6938cdb009203dc6419075010e01fc9918ca29a4f03cc84e8118990700dc02480f7031244fa3fac133027e336c6ac800719820a7e18e92bc81ab001c66080d5027a02ea06ac0db000e33040d2871f21ce003c05dc45f1b0d003e6c480071982) (ReplayFast.packedGroup 6 0x33dc67e842326350ab6078933484ef041c09a8007013e0f6464e8c951932324c1038361194a01141e0881483cb041c09a8049009a0ab4003809f08b6118c1af83f9020e337464983c1059100f6073853f2356001c0ec809f07b2041c01d81e504ee432c06d8049007a33641cbc107055b04d412ac255245900f6026804b007a012408380db000e027c22d83b7000e027c22d81070a360f046968ce11a7607f46c24277820e001c04f845b04ee0a2e28d85151b3d09de08380db000e027c0f281d9020e04d429f91ab08c64c2c08682558dea4dca0f2c007013e118c29f91ab042a039c0ec845b07b2041c01d8cc70a36036c0f28049028e0d84865807d198632e40fd8045078204ec87841e5800e027c2318cad25a2041c0978007013e118c22d8cc70a36039c0ec835f07f20f6401d93912196013466183c1072d0766003809f08b6118c08392c7024e544c65e8007013e116c08381771ae5049e003809f08b6118c2bc8106813f001ca3b853d013e0f6c6c9409f820e14fc04f81271a8e07646cd81e5041a08246a491ab04aa0ab20eccd47024e07ec04f800728ee318c083859f0b4e166429d853f0a7a09dc104828b081a0e641e9845303f20bd424192b903b246ac16f9406890732cc6698d290a3a03bc67144538a7e34cc8d58d1a8517049c13b82031a8e027c08384530a3a0a2a229c1071a8e049c13b8209013e07ec106848304aa015417a845284ab4c2412a8d251965120e2d385990a7e347452992b888a714ec29f81f904da44b41568cb318ee334c64c95151ffe4c62156d32114650a2e02c805503f614fc65a8c791a364ae40ec82cd048a05d414542779a8e049c04f9477020e4c0c665827725720b7c6bc428ba43a4dca13bc055020e001c68d84fb1a5e09b410282f51a9e3394896931919521c148ab86ed19fa54541458c8c83cb366c1048d2a824f001ca3b8467024e33140839313013e07942ba800728ee036c631881519f209dc1458c8684ef049c0839313198a036c0f2802f1b36363c91f871f102e217a0f2c817020e001ca3b812701b6027c1858c630a7614f42ab83d308360e6423384f507f210349898cc5089e321c3fb81750f2620c436a4127820e147409341b1855a0282093c09f000e51dc63181e50aea06c4083813d0616119c2b681270fee1b5c13b8cc308fe332213bc575027a0c2c3fb90d30dae09dc0ba8c8508fe322a13bc64b1465049ea3b800718c6027c0f2853d024e0fe4233856d073201d42ba81b1020e04f4185859f0b4a0a2c9b780ad086a01fc13b802f102a1b5467b8c950dd64c4213bc13d198632bc648842326661bac37890e70daa1e2425584b1006223ac22984830c9a4a22093c10701b651dc0038c630362079413b812711a2119c66148d188ce10846644127a8ee001c631809f036207942ba8107027a00bc02f86d50f121c7c468892d081a434c32584550ade049a496c4550bde323c1b88c7a91a3041c42fc175034d20ee0b5937e8fef00bc018802d0fee31ba2bac6fb05ea4b8213bc107027a001c01d856d089e1e4c3c486f721ce12c42ba883b08ce330c017925900be33dc01f92e104ee329241dc773247e000c1d28569125a13d4468481582d225e22b6c0db020d079600381070a7614f42ab83d31016106c1cc847707f2205c06d813d0e4d06c6083813d000e14ec29e930301b606c42ab83d31016106c1cc847707f21c9a0d8c107027a51dc98181e5191a06c406d8c631b2a011401690f083cb36540228107000e51dc06d9303027a318c2338ccb005e079204fc00728ee318c083853d0ada20ec04f88151b36323498180db08ce10346658399005e0f4c6ca804503cb1b5c36881e50dea03f492c8cfc902b001ca3b883b013e041c2b68c630a7a119c40a8d5d18fa32e428e80db081a00bc1cc83d31ab6011436b86d1090a1bd466a925901fa33ba40ac00728ee119c40a883b013e041c2b68c6312b651dc0038467020e258c6628c8701b60a2c42f86d11b1a4c9a4b1c1070a3a258a4bcc0f12141258ea3b800708ce041c06d885e902b181c30186730a7600bc662864f1029256e00394771076027c30386030ce614ec01f895b0c9e258c6b7897892b7321c77e8ca690bf51dc08380070da2017c37a8797273633146439259051633e241dc83b041a083c1048d4120a6347a41dcd610416081c6a790531a5d027e40b810701a6001ca3b8c63013e06c42339353199506c6083800702ea119c665409fa8ee041c003809f036205d42338cb88363001ca3b809f102e041c069802d0c0e180c339856d18c6217c9cb8d5a813f205c08386070c0619cc2b6800728ee318c04f81b108ce33120d8c10701a600b4003853d0c9e2b6c0d8846721a60114661409f902e041c069802d0c0e180c339856d000e51dc631817510be027c327883b21e1027e04f8d8e90bf14f41e9839909ea4baa40bcd99020d027e107810702ea034c016853f008a48fc36886e10dea496c086935100160b3469593ab013d20564ba8d6f12bd1fde63b930518f915e62bc8cfb02d2331a2bcc16d02ee32ba2bac03d0af215a42ba881500bd15e601e853b12b6205c2bc805e8f1f186ca554727879a113c86784aa8df701140218d388ccf100c9d2456d827a150e09d8d5c89f707ec8438d1a872f324466182c98846440a10ac02f0062)) (q (ReplayFast.packedGroup 6 0x1fc6035806900da01bc2bb896c8e4719344c7843f120a404c22389508dd300dc01d84748d2b00dc01d86230d291b9e29990e88cef13a4823464d8c9a19da34ac4f108e919de80b806b00de519c266803700764eb48d0464d8d76451a2c3c60108e915e62e382648aeb36f4737816b1cc913ee06293d127c912c604080cb0dd25452241c61313390c56a1e831486bf17546c1431586be01f400d831502521f6482883b5090612c218ac31506be01f400d942d27de13ec2b6c56d11ce13fc474456d8a02140c48544fb806e00ec2b688e711e213a48a485d508ea411c46588250c4e188c47d887f08a613ec47f456d806e00ec28185db122e13a48a48475208e233441486270c4624844418913124a13ee2b493f32a910c561af807d006e00d400d8039007650b448284fb27de0ecc494898109fa0e844a8909b20f613a433b859b0b52059423a86270c46524c2c3896b06b60c547c944fb86be01f401b801b007604a4324933b09420ed4258c58b2475120e91d81f70cd60bfa229c96d0a0623b221ad1170d690ede3d9917108e50ec63139226873313a41cbc037007612cc237438785760c74aa143618096011c2d485a105210d7e025804700920a1c17f836f03290c26071948285930f4c1c34091818e009c01280910126156ca2483b4855b1194306428d87e20ec47eb42778a064eca0e4c4e90a59049e21384231f5d008e13b812700460724164803520210a2e14580068393008c13b8127006a182c29f860320220ab48d5837506d20bb498582ad0a7607142c081c901a232a2131c5990c060dd41b48694804709dc093828d0b321694003838d01920c2401180ad081e406429d811108be13d41af826306ea07142c092dd15b6113427b42639fc6181c2cf85a70b32180c13192d70ce61acca47435f8c0e14ec301836d0ce2160465f43098292182c29f8603042a044c15691ab06d20ba2146c277024e0a3410a82c986de0ab606e80d119350a369828277024e03242d3802306ca0dbc3f8427781b6181c305827685170e34301847484ef034406e8c971a0a44b41844215806a14fc29e8d0c824f035c09341e5800e0e343fa41d98902043a093c127190a036c63a86070a7614f410a849d03b20f541da81e518da033c6bf8c7a83cb013406d8c750a7e14f46d480c3018a00ac03681e4842b181c2cf85a50c1614ec29e86030776450421b84c100f607968438b2a83b314ec0938c850a7a181c24e83d5076a036c63a80530b3e169422f8c8903b2061c21b41d98a7614f4303849d07aa0ed420d8477191631c463980f302321c243b893a2824f31c40938c6f01de322c2448007070a0e6c06d8c750c0e182c301803d1b1231b40c3843a83634c7c003412781b631d40938c6d019e31ec1b792d0824f181c3058603017610ea083c1b300aa4cfa01ec05300ae00f408c41018a1e068201ec7050f0a0e8a003c007020200f204fd0dd0dea06c201ec03d000e027c22d846306be16942cc84150ada085413b81071a9e07641058d60820f09dc01e83cf020e083c1068d40820f049c2b681e526a6041a093c2150ada1664003809f08b6118c1af85a5082a041c0f28135005e00f41fc812702ee03f41e78d4b1a8a338410684550082433213bc599007a08542b68007013e116c231835f0b4a105408381e5026a00bc1fc853b04ee0a340ec83cf1ffa0a2c2598177101635142ba90d083b30794003809f08b6041c6d081d902ee01141e082ac851b00f404f80070b3e169c29d853f03f634cc75f828d03f10ab608381e5026a20546c28cfd01fa3392145c277146507660f28007013e116c1ec81071b4236541b081d884ef14ec003809f096e202c33484c3007a08543f18c07186224fc50f810703ca04d4017803d000e027c22d803b02ee48d46a58d91041a0e843fc4215813e001c10a866b165908562b68599000e027c22d846306be169420a810703ca04d401783d90a76160463285850cca12dc62c81fb043a202c37d8215024e05dc9dc8d5f1a5a34ec6c88245059e0f0486a4215820e079409a81a726a61c741e086f503ca001c04f845b020e36446948d5b02ee4d420f2c007013e14ec0f2880b096e1604003809f0a76079440584b70966041c22d8463198e33242878adb19b6332a0f2c107000e027c231859908b60d7c2d28cc3082a085409380fd195a04bc1fc803d196e03641e08cc70a36079422a87890e46069210ac007013e116c231835f07f2041c01e8cb701b2330c1e08cc70a36079422a87890e4606820f2c03d000e027c2318cb70a7617bc6668d69199500f6003809f08b6118c1af85a50b3200f420a41d99b4a4dc4672403d807a001c080c09f08b60a2c083403d820e036c01e9513000e076404f845b08c60d7c1fc810703ca32bc0808c91042a1bc487187890e36067c02d844f0dce108c6614215800e027c231853b266647dc6358cc2820314fc8d58007013e118c0f28cb3007a544c10a81d907b2041c01d860b008e021c896939120ea32d465c8101008607f409d836119860f0487841e5800e0764083803b03ca011c043907501da4cd20f2c03d2a26039c29f91ab000e076404f83d9020e00ec0f290cb072e09dc1568ccf0a7e46ac003809f08c6039c01d83d9219600f4a898ceb0c16180c176859f0b4a14ec0a3836100fa10d4110821319da) (ReplayFast.packedGroup 6 0x231c3ed876186ba1a822c5c1230b151ba6091898b08a609ec0348035007201b4374829305620daca198761132e21064b3812324fe1fd61ae87dda02a231a3b0c123131600d401d86c31296111c47085c708251ba6091898b08a600dc01d86e90e770a54432943106a60d3c44f8555918e15542b689970c664cec49246e98246262c229869d0dd2265c36287610fba1f6c39d8fd31cae0d74463901510822194125945711c11d863b081231316114c2ee88e70be11d86091898b0b6616d44708865286208d42aa88c68dd3048c361894b0246262c01a803b088e1fd4470461d859e37c2307c387113d162e0e389668adb0ad490245558c56114c0919205056a0d4c44f445384f6048c34a8874876f187435f9004846b00d401c8235069e4aaa1cccff127b2092a161c35d0ec109861a7826082470b0c13d803700760e6409184530ff63f4c1db8869119e2794466933b11ba395c1ae904b11510ede27783b688a70edc26d928b0585048e09184470585048e1db84db07321a7401b803b08a6048c99d8555101a1b2c8be892e8aab0e64485863304f621ac16190a320c615b41ae885088a70e6413d886b076e136c161861129961fec7e98e5706ba412c45943b787320b0c33f869d00d601a4036806f076e183c362858b1322111c22985548c1f00dc01d861f08e90ede1cc83b7119e0b0c2208ff51195114e2bb8930876f00ec01a841087331ba430f82c3006e00ec274901308de0e5c25184530ff60e647e983b688a7183caa843b7924241b447d43998ff63f4c40087b305861a74035806900da01bc31594b92526114a161c3b7112a186413d887105860e6449d913d0ff625cc42f904b117d1fe6319888287331fe41cc891c8ff30b0c319901310ae23d21dbc6270dd2442427b86110c56189c13d88710bba0b0c34e893b227a0edc3fd8fd30d3e23444ae84ff0ff223d220bc63309fe4a7a161c3870586236444a885d12ba16dc29984168ec308ac60442c3870e0b0c3b085bf04f621c427b85dd22460afc9d947618c22186444c42c38586185c44642c384f600dc01d887105864cec2ee863d064a1fec48e87611fa618cc49d888389fe1a7a42fc35d0fad105e13d88710bba19ec01a803b202a171c45f822b06ba1f5c4a2876709b61efc1ef8416858709ec438803922463fc445f82c31129214e8518677a0ae532a1fec3fd0f7d193609482fe8af3189c195866e862b173c2f8423b8476503a13dc27b0c9a00dc01d86952676214c4928633062a20443da88830cee252c45c88650462262c2e785af0af215942b3885e8af300d401c85f1088e0a4c2bc88e091732044885827b2212227c35a8565247625f42b3898a9107214c4b3431580da01ac034806f062a193434f85cf1315214e13d861f007600dc99d9109110622e44ae85b110a611d426d8687111b186444648b9910609ec01d8037267616dc88f885380da01ac034806f062a193440187fb0f6a3f4c85d88d31226173c45c8853046242fa489d48710b9234e489864c910709ec01d8037267601b4035806900de0c54326888311a642ec489c917117225c2469c27b2212234a441c27b221201b4035806900de0c54326923b0aca220c469c80d0d963fc488f888c9107234c4c188951172220a469c95d1172244a457c0411b09114e22989128cef19dc13d4851a0ba22ca13dc0350072234c34a8851048a256c313827b12c6259c0e3896b115e0d6c6ee48af813a210213dc27b09d2214446985c112b6183c4b586810ff63f4c13d83972026193433d89810bb60f8483688af122608a440449818c9a01ac034801b00da01bc18a93ef217623c24b5c95b0c0a41224adc6e904f5239e4b385771315215e28186e90c1e176c2de929e90a31934473862b04f6256c42e88570aee404c274896b10a20e5c836885292b700d401c8231054e099449ac59b2135239e13d84e912c2239c34a899691cf234c2dc827b0c9a185c1cb89210c66404c47d85db11af140c94f48d391a6452446e48d384f6235c47388d28dd313a437448e7806a00ec27a841091af09ec8a4864d0c56235c25184b311ce1fb494988d891cf23343268fd320da404c46548d7806e00ec274846e84f701b4037858b0fee24d4473895b0c261934315806b00d200dc01d806d00de0c5491d88d70ad242ec40789810f662384328862304f524d649a88e712b615dc2b485650c9a1a7491d926e933b234482b918c932300d401d8e0f08023eca49ac935088e26424b5c9810d2a25ac432499180da01ac034806f062a19344ad862b11ce1a742c5923b0d2a49bc4c58981217524d6473895b0c261934315806b00d201b40378695129624d47fa84db22261fec7e98315214624ea49ac8e9133a24d4a27864d0d2a252c315806b00d201b40378990933b193434a894b0c5601ac034806d00de15a44c8c981062a2b9a4c0c613006e00ec407880d0f661b2c328917d0946136c237496b9022203c88587b30c2600dc01d86b50ca2128c23989638c4e188c44f495b8fee2b6c46e8959888e13da496c1c71bc5239e473892e876f18ac01b803b0c2246341db880091cf1fdc469844712b923462808ae690bf48ec4be48298a0220962ed929e902f15bc4ac47f98aca15dc2b4891d238649ba3fbc03500761fd627784108e47184416789908c9b1934391914911c9))) (q (q (ReplayFast.packedGroup 6 0xcca1448e5806200cc470c6170a912376018804325820ff20b3c13110d24ce48144015802a059a46cc0151281160e00a858291a700545bb48cf802a4162466c0151441232e00a8a92919300548c248c7802a547245fc015241922e600a900e916700549fc48a9802a525a452c01521d5227e00a94149133005484f43ed802a0fb244ac0152791223600a92be910f00548ed4883802a452a43fc015226d21de00a905490eb005484643e9802a0fa2439c01520e921c600a902480570054015407d802a01f2197c015065d1a9e4a190770d4d21be00a94a490d717a42f081f890d304c408b4867884e14342278fdd26ed17fe2dd85fe806b0f3401a409f81a6027a432c0d31905202633c880890bb184ca9f478f8b761e3a21ac22908690e262d0838890af184494c430985020c22428c1fd2741211e32193be86b30aec1ac484189d2501241dc0cb2a29205e313919485d3189c17442a9855207b414346758c4e19d22ffc6150bfd17f633e85fc8fef08c4a0447f58c2a530a3f8c61523211f7633c94508fb719eca1347c18c361f023c2c613135d1d3e30d874e8ec318649ef473b8b364c32391c61325111ba6019935a8daf00541ee822121b51abe99185152881001620093d70dc20284002800d00311ab631382ee84af095c9ea4695825a03bc24483a325fd00d62888034866f1b2c3b282b524ee163c19b46378c86400a307d0350559179e25b82788bbf1afca88458b89c6444a2c4c13d0276195204bc04d0092025a2c2c04b008e012417f8371050d155615d91e28a8309bc0ff924a85db189c176446f802a48348484453826e05d484b903c87471bb43c280b7001a0e8a1fec20504de4e821ccc3c70066036c09d86d0872f00b406586c8864f0c9c8ff438780ea01cc2c4427b85fe46dc18142798c3e11c2134c0d310750986017802d1b71092631784a5252508de06e86d6846b0c64093d3390235048e0918c4309be290a091c4dd09c62892037c229056a071c30d85bb100620043fd910b0e7e1d444b98fe5049254d41268d5505aa0cf41e5820b02de04dc4bc406d9d2205d4700406b8b8e08dc053826480d3005430488c1298e00aa01dc133023100e6223843f16a100de00a807d2196088433740358272120425590f90dbd006e0b79346803300cc20083c722c900561c38014802f165c2d18268802b048c2a0869504f600dc01c803b002e1ab40358035002a21d443785b1003621cc3168e9b0e463caa00ac06b003201b413d803b02461ab40fc8069002901ae01d81230d5a01b4037858480d33eb413a8f42806b00ec09186ad002e114c00d89770ace258200dc03b0c6e048a00ac01500d209ec03580c71c960064036827b0076048c35681f9002a01a403580c70a8200dc01c8e331c5a386413782cf1c72390c1b18e3e802f005c4ae812300761ab413c863709ed005e4ae8019002a005c035801b0bce09ec43885df006900ee13d8261072e21c42ef839912ba00d601d8035024e236420884db0d2a262c33c827b10e2150487e81c710ba08d42e388bf082608ac1ef88088733048c1cb86b909ee257431f8278872f098409186bb024e1fdc22088ce84c301ac0918127006a00ec46584191f99049e091806b024e23d413086bb088e23a2130c06b024e23d422388e90246547c035812711e223d4037806d0b0a23b42b38990824f09ec093843f10e1049e130839700d201bc0358123002a09ec0638035003600ec31f83b5024e10046da84211b650e5e091806b04f6006400d806d00de109c21182750c7e07e41da8f3c84c300d401d8261084e380c2008fa484c30054034827b00d6031c01a803b1c8e10046d8412380d6048c4c7890504c211044a842618246263c2a0826110021ecc34a8123133618642748123006e00ec823839708de266449484a30fe218bc32842618246263c34a899b276a1502035c12304f64a6c43b806b119208ac34a899b0a820ad44c785b124ee1fec4b9833d044f05547eb406b82464a6c4c7806b024609ec43b8293052a0984433406b8d2a048c94d899b04f621dc2a0806b00d200d401d806d00de0e6447282350822219c26d8227234e4f9c4b6439982464a6c4c7854107324054091898f0d2a266c2d8867904f621dc2e9854100d200d401d806d0562219c1138ff11a863d3c6f583fd10050e6634a8123133609ec43b834f10ce0e644234261806a00e41304541912a048c45285550a82221c94b844110fd15062a085558246190c452454182461abc452445384f2205a093c1271ca2108472742798aee15a44b841238d2a0e1c091889f0aaa150413d8069007201b413c82b10b1509e60918279132e15544c5884108a509e6229806904f601b430782b10dd2048c4c589670b5e15542ee863d202a231c115856d0fae481c3188767218a25f413c88130bc6548c20f88fe8dd3048c3fa460f8aaa150401c858b9e2a3c4401a80391bb600dc73c812306da446476945558246262c229803700760a4c14a886528620d3c2aa45418246262c229803700761504149873a8a83048c307812308a6162c432854104561f722a0c1231316162c43289670b5e1ba401b803b10a21d843ed83150a823a541678f8f06c63dea3b0c4530bba048c80a8761118d2146091898b0b1621944b385af0dd2114c2ee8039007650c425e834f0be2) (ReplayFast.packedGroup 6 0x1a0e71582471b5d151e3418547151a15fe35f91768a8f1a6c547878b14ae1a0c2bf8a870a8e422c40687650d960cdc3f58a4d02aa47a47eb953b03c229a43538a768a8f1a6c547878b134a19fc341876906b6550453b861b14fe138454487e10a8d1da6341881d0d060c9433f863d149a3ee43e187690c0a44a418190310f6d1da63c58a570d362a3c1ae8a470afe2a1c2ea86310d0621646c08a7f0fc24a7c20b85010ed229da3e1ca4d0d061a6c547878b14ae0c941ae8a470afe2a1c42c856524e64ff43db82ff03c21f543e386cb231e136c46547b78cfe29347dc8683064a1a6c547857f150e175495e8129223a29dc36187e1082e29fa2bfc67f0d061e2c52b869b151e21643db835d148e0c940fb923b23d20bfc2be857f06b6047c441807d03560dda3dbc78b14ae1a0c34d8a8f064a1edc52387e105851ede3c5867f0d0607dc91d91e905fe49cc526835b257a1a5e78d8f6d059e3a22341c7c314d21a0c8098a7e8d0726943c58a570d2e2a3454586110d362a3c31584e10d06208440087fb14ee1ecc7e984ff201a177c85d85650f6e291a3e1c9a50d2e2a3454586110d362a3c3e18a7f09c2478446847c3934a1a5c5468a8b0c2254648a48a7714be138c417469795161f0c526862706aa1a5a3e1cb5f14fe1a6c547862b0f16295c30a856d148e2a243e18aab14d2234440787b3201a19444c38a76906b2dbc744482f8d362a3c34187fb20263f4c8368a689043184434d8a8f0c562164aa08a4d056a48143418a470ff621bc7e988d114d120768f4903123691f461fa83f700551a6e924869b0d7629fa34dca890d3629dc9be844114d11a6e92486b7151a1ae4545869b151212945a3863f150d1a6e92486b70d362a3219dc22b06ba0cea3e1c5650ade1ede91d8a868f1b1834236838d000d1e2e42c88988d3713844d246978d36297c544844714fe13b436086968ed321bc534447b8ace1ad21a2c62f0f921ecc8dc854d08f619420aec2cb02ba0d122a2c6130f5a1ecc2a2865303860c2c17447559d1a0b3c790475382ea37c23a7c21d04460bb23a1c3c9072519de33b89e48dcf0ad4373423d83ee08f216fd4e708e1075e16f81d6860b03c418245418a824d323a0c1a521c221a239ec59b0b42102c04593848e2f03cc0ab471585760ba2389c0cb288220ea11ec5e323e60eb40628291047a08e445f802b024a472a2efc35d23ad170635d8c308b7304fc9a245ad817e06ac0ca458f842251122a4c357135913e65a284bf018622fa214d545117d101e08d8fff26ed03060948fcf03ee17948e583af117e030421443b7835606a403e4351852a5062126c4d5049a00cc00392a4849b177c1a883b7049a0d4c20384f910f615248cc880322161d0c45b45498b6e22da27cc5df06a20edc1268353080e152440e861928ba13e22a4c5df06a20edc1268353080e53c4016802f03021c5c38a910b0ea21d0c27c888a880f00b4017883f118a227415a94f10302101c38b858f221615244b24407805a00bc3b4424d86a200b4018802f080e20fc4628863045226242da824d0e821c6447f4407880e00cc0188c5710a9164e2d88547a3ca2792203c0330062101c1148c57116d101e2df802d0062151a1dbc5df06a200b401883b706a6101c46f884f114e16fc2d64407805a00c401985b90b7a315c34288030f161cfc2038593049a21522dcc02d006200bc41f88c510c608a42e0824d0e821c643c6818111ce05547eb88fc8b5b08a42a3c73d0d090ede2ef8351076e151c2d68447131116b62de86851006442c2dc85ac89f3186427c4547929222144588547105d16b641a85ad116d16e63a185b90a9222722d6c9651116151e30c95490eaa13e21dbc031005e237c43e88e9114d0d460168031005e1afc1db835506a249f427895110b3616b42a387130e9e08a412687410e324a3c0c0474f914e22c422388bc8e8700c401985b711c11cf69ec824c8e731fa483b906c8d7b1b0c355c1af0a61135630d84d512bd1a6635d947089ab186c26a46258cd60e0230dc6c3098646b227cc031005e52c226ac5df09aa23944ca44d5805a00c401986c10c36257c26a88db09f248e48358699112e0d444308fe5118616ec3e182290e85135630d895f0d8216e4276869910c21b0427686250d562f8c09084d48c371b0427695032a21151e018802f10962154426861b056a1d4c2a444d5805e1c4c39c84d50d7a228c4c6854712d11ce601788ad122222042a3891a8e2700bc41c8821103a20d42a3c567056a1e3a26ac5d50cf614d401886bd04523fa439e87390f5a25cc3e883e109aa15242a3889289ab222c47582b5287213522a3c0310066159c2a346bd90f622dc45e85490ace1eec3ca90130fd222aa2efc8f112f6177c49984ed0e2625d435e89352a211c4e2ef893311e225ec36087b712fe25bc31588f112f6177c49984ed0066255c3c284a30a51177e41b88f112f600bc2ef84db09be235483889ad02aa0d5c91c835110b622440f5874f12ad177e3db897f11e225ec47a88d50b8613cc47d88ef120a1c4c7e988d10bbe25d2482c8f511aa20dc016802f11ff41c40aa818091f723c4555897a91eb111c4b747b792de23c44bd86ab12661edc22388d48a9300c4019861b0a9123c64ab88e58b6e185c47287ad11db200434048e98c320ad44c248e7805a)) (q (ReplayFast.packedGroup 6 0x63c29086b905720dc44c8845d115e06e4354824f099e064215cc8b10571264645883750571262e03d924e91630dac4584985800e330c65c813b0dd122c61a9818f08ba148435c8985099a01ec4584985831e117403b88b18c861acc49988b092933bd4683896519610ab615682db13091fbe1108328831f4a6c35c818e85730ae47e6458782764102130d3f5229253ca0c7c18f029a098435d84cd00f645a42c3837312891ee6a758bdd29d610fc5d345878322211c81544158b32169c13342df829a40ec91082ac84c3457c95e418f84c21aec14782df0b0e05440a3818f132210520c7c41526d6063a20ac98d0fde10543db45878d76098416f84cd07b2161c4a489910f71252635d84cd07b2161c23a8261051e0b7c3dc936b12920dcc81781970d6606e49e64949851e4dac0c947b985721aca130c4d304c245a44c5426186ea0a4c35d828f05be49444cc838d07b213340a9814726d6098404792ef2186031a130c7ef131209844a48adb143628742e687b89333161c4cb8089132a168435949978fde10443db4995a76202b24c8c28b26de238469e86a90b0e10248d8498f8bde3b5a4c6c59b23150ae62cb82b89317459c9fa83b284c309843f7c98d13151f9630a87e50fdd2636775817702f236f24c5cdd327ee39ba48ec5770ade2ec2199c33312391ede3db87c3088227aa4c4d2f31455261e1ea83b8930b05348a842df8d760a3c16f936b09a50b7e1a98a830d760d4c1b3836b130a0b7c2668077028e190c31f91a104f5261630086b30b2e168c13282ef03720bfa20ac5c70829260e15d82ec9303225417648b18b2e4442379c8b10de525fe2998535189525f62d7861322e64a4a4bdc5cf18a90e5618188bf072a11d24bccf111e8a0b3c73f49779602111c59142cb859600aa4bac59b28952516a16894492e31f0456d496f805e04d4856490b826a242a4b6cd2f199633f41828d6092d7199447c490b8276242a0dcc147099a01ec17781db03722ae24b4c8e712cf40fc92c4965826e42824b1c5150a363e6a4b0c2cf0219257e2d885b514c925766298c5f1891256e4ad82950a8e15dc527495b953a15dc550495782764dd24a8c02f006600b46df493383b6488c499491d923a397c0988e6c8ccf51f42208af884c3199c130492f926a24ba4a5c04300823a72489c0dd1225252628a851b1f8911d63028474928b190c13d49418d7e2134266493b8c864a6c470c0df010e238201ec48901e600f20dec1bd005524169be86410c7e24ea199c135120906760978333033924ee2ab84a0926b0834102820b11463c62497c8a3125d24ce29f860c91470bbc4514931878e0f3c7ad492f840e083c78949299cd617bc73a490b9cfa17bc74248df9daa17bc77040b9872e438c05c482190422e9a457d20104324892371c04b042601f2130c6e31ce609847088e5f1b7239b44858e748dc7034406d8e108ccf244446f922d0df21b8c49488af1dbe37443338e2492533c0c71386671bad237e48888df1c39249628a925291fb23f456d4921896a01f248ec137026a04b474f491b9aa2183241cc3c707250ca6023883885cf075419482e6922f0f3c1e08fbc915f0f3c10788ae9227036c06b8dce9223036c06b80d11b5515e631e857891bf00fc0178dc31d4e3a9474f93a7026e237a485c667079e0104098820f21e5241609d812f1cc123fe02380df00f923f62b7948a91f7086410f82ec91f30f7426648f58b6218446ab48f1a23e185c8fe431b84160c6a477c5e528990c6e09b925f063523ae55887d58faa2ad2474c04d07a601f2473c13503391506097854091cb091c2a344b184e612c2470d1a1018d205613782731c250e6637a839882cf03cc0b3410d826e4984086477b84561b3a004c13524b2205437c80090ef60e3a46fc89d0dc1236e266847711ab1b7c462d1dd2459230e1ea8493117b051c26648b7890a2462458c6ff263122b62cc85a5082522ae211933324d24dea364c0d70d921b5487186e126ee10f405048a7808600fc71148a39146229c10681ff1e69229e4518f2d04063d22451c201041e082c798489d841e514a44bc207267a1d5c3ac86ff0e4a4c5408b489395e62c6c1ae8a98912304b49a19318868f0d1c015488b9e8e17bc7c047c189ee111c2208b928ec70ad421a94af0f8115d63b18574910b05ac0b48dc08d2b0f0421086949103220470583ff1c11220620084031f6121f659084270842395243dc07304f5218e103820b1e2900161e380048fb70e5401545f98a02176c2de82290fe61a142fc87db1005132e0c58883050d132626484ca90c3552c015438b871600aa42dc2d9204d2166313853b0c8e489a3d4c229056d01be401910b00de1ad23d3c5bf185912be0998485095d003627287a90f4e1de4385838f001a055a087c3cd021d215609b82cf11f11e7e09e879e850706d4141804b07b640c412783e9156d213e1fa83f7117d213603b94c88997132c441912480f301e408982de909713c4826859b09ad20e6071807c906f0384071837e906b0124417c04b05fd20862b38ba8903b012c10b807c8fd7061c1be47e1906a3b923eacad9087e2afa3e1c447087a28123dbca1f0f1727bc21f89fe8ed337f474681751dd91afe03a807b05611a9e31d90c8807300e48e38b6c807300e45a18441167d1a6e76085ef1da1) (ReplayFast.packedGroup 6 0x3f3409485e1128905be7678e0d02de3a62053c0a707d1149e29380d916612d0e3e189f495f72ebc04e8a8494bb2bec52e928d168532665e3843d17f93256106820503fe3c32604cc0904de09cc6d64c09981236c240ac8151cf609c470b4c9387fe001a16ac80f0ea2204488581c71fca543416a4c918b7e08a43674c8d9cd209bc73843cb800e0f2c1df8d94991704a40f6c1ed05fd32262d2888d09b13216023804d086510a60fa802a860710a41814c7b89c2463a151c273054531567f585de8ed71dac56e4a8382aa1b3a4cccb6d06ba2b624c0cb8306ba2ba2061ca831d0d027e061809f06d645da41bc1292a0912e6023899887df31ec0e88441172d0ca62d882c28187027c41b84b9096a0da41b18c552466030c194887704323fd422f845b07de22644c0835a906f027c1b58363190a20dc02384b50972220c063808f01261362642c09f06d2519263ec5151d3205d47064b819702143428d8f088e7b1814180409f8e7a31f404f868f0c0e167c3598c83896e1b1263ec73d0fc61cf429d84b70b01318e1678f148e7b1cf41ee8c6302a206ac40e83650c9931ee22381d098f33cec13782731c6931de7a58eab11223a02638ce931c0e05bc7644c638e7a027c25b8c630d1e50bc3624c638e7a318c92b837e98c7027c22e8c630c8a04a425088c102c60ebc4694c6f83e20bfa635c89f0941318e0948190985b0fdc0634a8382ea37d2454ca831d0121ae1fb88a88e7b04a404f8c6b096e21ac5298c2d18c61cf4a5984d898c74dbc0ca4c2d813e117c515812d01de11dc36f87010dea042c1668705097212d446d804108b6291c52f80d718c64e7c616486b813e12dc34786c506ce0db49be94670c7e21aa636cfbd0bde3d8234dc16f0d3531ae277809e98cb4d2c9dc819698c70d944514c5f9c1205d474a408d811a136262bc0f325c5315687d843282b7056c81e476b98862dc4591876b1869314e45f8302989303340cf4b6f8c2241a2002c0d700091abe06d86ae890718b42414a578c0a2dba478c5b711e112be1e184ae849b192c1264a21825e046a1a8c5b506a10e5e01f8396932304b493242e786a60b9a46cc1fd2289075e10d81d68d53084435443ef87de531a43dc2451be5006606b801885a716dc7d342538c320b4a0e8cbe7087e2eba0b5c16d02d63222045c08b04a5027e0e8809f26aa134a04fc1d106ca074491b81d110f60d9c510809f0ffb1ff49b7409f945626440bb8913148e239c38e8403013d21ee0e8836518910746269887b0ffa0744a59837e83a31ff443d84b709a216949fa84b903a2118c8158465055a220417288d90c8a125448e858114ad074643d84d10b52166c3fe8ff502be314c62a8265097206ac828804d0b0607444594c55a2ee5014aa0835a91b3013424888d898a72a243db487b98a6062c047887b096e12e4629808f008e1a2c362835520560a2c9fa88d290f7190494b91a10c7e21ec0634c5386da312687d90509147228c0c7483b8dbe1c0438290dd0dda028c14a883a985b3ecc2f78f5c8e2f021438b4c1d81b2255e1058956981309c46f34bc38c3e19ba5dec0db26692ed628d90ec97633c240bc8e0c974f061c83d425384a640625bbcfcb1ed12dbe30582ac950f0bfc40e910c923b24745434b6ba0c6419418a4b458a7a14ec2d2859f16d52cc69e581a4965b173c2e885069657165c2ce828896533c1c2f78ed8964f22fca2f4b2181b6037476c4af9826a042254eca230b622a72578cf510bde3e7a55cd00922f60d2a55bc6330d3e423c2464ab584324abc8b691288d171a2c32f86c48fa31f4426b4ab18c6615b2165c89506b608fc16541bd809a4d641d681bc954316bc2da8546953b28944db8a230586278254bd03506052a4e60e8f051c1605ac7664a8796522ed252bca8714ad2a3e1ee8fe0951b034406e8e3a95132f0c74b4017802e4922036c06d1de1297e5448990910b3af44428a5f1ccd2a2e7078f0b02ea3a6a544ca4702ea28aa543c8631f0929fe53f837a950705d46f74a7faa260dfa129c5c704a616aa0adc15b04d129de231841094d305bc7004a658b8e099a52fc1751b95295e7c28f6b1f7a3ecc75d813101ba1ba2529cebb0bde3aaa527c81d05fd00de0738036949b11941564a479bde17bc7074a3380ce018c2664a2b9d0217bc74d4a219eca17bc7e449af90ee0d6a25ec4bd1ed526968578156933708748b6499981c600da4cbce8102d23b024c8d0231db5005e94d801692830a0417f4935875a22fa497ced71cfe05d46f541bb858a06ec8ff40178d7624bc00b86b9051e4524058492fa2be24bc22f8a82849f093c777492f8d7624ba435c86b28b524be49a892f0d720a3c4a08153099a50b47e683d90b3e265c22e921b28b5250649a892f0d72005c1bb942d128124d635c8373126a263e0c29410926b490c8b4898b128924be00b86b7283a0d6a458c30905fd103e2cc85a5081d1f6e4c78eee87d30fa43ed838a868f0d0c0ae8346915f058c45f486b80e62512354c1b510d50ae612e8f86831f24bc49a8f0f04123d2200bc18f0a421ae414780170d52063c27782b88d5313bc90942b9831e148435c8017051e06e6a7f80ac8047008c970800721561ba44c2875d1a52356c66e82cf2679005e458818f08be46fc45881b9002e3f32127cdff02ea3a3a0dcc8b1247a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24c192863d03764a9407541bba46601dc18c40eb812a2d1431e83250132024c919857f287a183c0758a9d064a46f41f8816302be50f45a2863d0afe192c2628ff5229244bc43b845b27aa0b1455a838b12a2093c12181bd0b92165c216882112220f3ca3181bb0412093401f90ef0ea63a0a126ce3d1c2a114c6d741bb9bba100478e40eb8c7a0dac5e14095864a18f45e180950cbe024c31e8660818f023c06340bf898a21da04ac63d0132024c919857f1132057c0b1888d018e12fc05f860f06f629fc2bc89af06b60f541ec825d054e218454e802924d617b404a84cf1511031e071818b1282031a05fc099012648cc44688990c7a15fc25f860f017e15fc31e860f06d613140dc914911062a743b49135119e16c40e840bf86d6039c15582af22922a743b49135119e2a840e8409981260264332866b06fd02661928099012606ec05f85ad019203ac9ff839b294e2d140c9841b06fe19641bb868b246615fc325889922923fd495a912f055a500c26d845b0aaa172c2f182fb048a093445185970ed62edc34d829b0d0a242c40187fb034a1f2c7e9871b0e3e1c8440a872f0e96010c28285070daa18cc498931d20c106ee049837f0cb20ddc345866101260dfc32c8377246615fc3258899229222342aa912f06b60acc16281bb130e228ca4383e3180e30f456c8cdd16d90f8e14d8bb7226a074601c81d1058623aa181d23306050c660a383e309f10a6e590888b165204ec18c90a90349026626380932466131403e81b90132024c1bf865906ee1a2c919865b055a3fd422d895109b650f420d866102c6057c489860d229222640fd857f0c9631142aa81bb06b62a741cd81bd048a1dac669868510061fec3e58fd30b2e0a6c0c5833305fe078440a81a511be3bdc82189532a3624da40ac71b0e3e1cbc3ad831911162cb428285070c6646ec42790608537065417d829a8133024c1bf83770d161964263866102c648cc32d82ad03722264262807d03f615fc32584a3188a155446581bb06b6116c1cd8987048a521c63781f1018e2a7408a829b119e026214dc95112261a6c48581a50e3e1c843ad874b06320a6c6f481751cf90a6e14d881502ea302234dc92911be229c77b91208cc348cc32d82ca89f3051c27c827b075a157a2cbcc07187a49bc5b68ad9163e18d42b6409381260dcc92481510b2e23e4049828f06e60dbc1b29177037219847eb84d319c2117c66d869b119d19860a888f9051e28cc4c58187030a231c52341b9a292484c0dc465b8c16223421d4597864a024a165c63d09b221ac89740b9807e02e20bfc27304ea3cba04ccc07187a2b642ee8ab68127026404983dd02a223e40d5866112d605fc0c28a8682ff026404983dd02a223e40d5865b0cc225ac40d86d700fa08740d5857f10360de426c843b0b4a0fdc1fa8cf712ea0b2a04cd29b234a490c1ec83d51316005c31f8c31180e06ac5f083a1013206144a24099813213641b68bac813341c45d584d90b4a33dc7c584011bf1024e0498c851132024c64281ab0132262c46381871fad026604c836d221d0266887857f012632145a281ab06ea196404c8187030a231c0c392b50b2e3fd422d91492966178c2d184db287a10cc1cd815503320ec417f8a9d0ed640b40f0821119a623943428803100a1f2c38c817f15f646ec427c1eb06ba2b5a04ccfd7012702640c281870126213c92183d5171a45dc56d887d179e2f9c5f08be50c5e531430885b1253e3e542448eb2971b1b145a8c4f129f5213e2628099030a06ac0a8883505fe339403e81bb03e2261a131d13519b6331c2718b990a062e3204cc09904c6536436246bf8a062d441618abe8b3b140c5a842638132197c32c881b09b2213c21d409981260de4887924318da098c84089ad0c46165c2cd859d0b8a44c435f91df247602640c492ef05fd026640d81970522026445f82fd0c1931b656d8ce1119e41c43dc85771f45024e1b4836d0126061c0c2910f148f490c1ea887d179e2f845298b77091231b2467cc3d180e140c5f041bb82c6057c465845b10c1024e40d81bb119e024a0ddc36d1095024e1b683690356024c0c4910f118621f45f38b5117c22f942d882c309b2503455f40939036065c269845f09b2024c1fa82ff275206ec06348e591ca3d32515c875071523f656d88fd27311a6e515869b148d0d2e1a5835a99ef166c2d083eb283522b6003838d115933be10d82fe924b180c305878c8c3b36f430e8ddc8e2f33bc492871699df24947804ced8c06181c33948e59b923c6c4728df6837707cc0154095812a16ac0dd802a99cb0b149504ce385fe18f4950881d0c0a19ca13cd08904f11c5e2888f088e231c5c38891f699b7336c5124ce18d8a3e8266ec6332409336e506850313fd336607792f499ab531434f4cd38b6e51ba667c31d03a61c52665c1791de132de18e94a30e290df61bb8cb706f933263178c0c998f048c5d74cc58c7a4eda661c32506ed2a7654e8a1e9983186415a86ce997f26b4a8480b08a8f54ac2a3433f86ba0cfa65ec7b7168532de19286c4996b18049de4cb38b6216d44d44cb18f4e268213cc2790d8932be0fb82fe995b3f44362432386460c8403e46e78cfa1b9a654c3ef1879328e26f8ba2994328344ff8a1b0c66176c2db929e993716f41614b319d3238340ba8f088bc3) (ReplayFast.packedGroup 6 0x531431184f108da0e3456d826320c2165c408910b0f964a1ca818adb13620d9c17f81e1288630a2117c8bb0c4613c4236838d000e11c47e786470c1a40ec81a915303522134117837e846f15fc036422f8c462aac27894c504f224943069061206a40ec15982c5101a018c19c87d083ef41c42779187115e183204ac633223e16dc4018801253e1f2c3d9809483a3191c0fb949c8303140c1d08bf881332a0c7eb40958ad20264a9c40938ade23d2036c06d15b6098c04a8c0d129e254c5b98c43187a19f430885b10d02200c40087cb0f6a1ecc0498c370ade1734a219423287e0d142a680b58ca207fc09f82b5073e1572049c09500da30f4049818110b2310c56d86110b621a044018be70ba22c943da910b016a30ba0c0c9550479024e04a8c4316e601b456d8611187a16c456f822b10b2024c0aa8fd720e2074204ac06d15b6098c04a818118762db493786110baa08bc161929f15b250f4467422f8b6e30aa0c0c09500da2b6c131818116ba2dc40f5811f8b6218442e79551253e200c40087cb0f66047a0c0c09500da2b6c0c08c0b186a15bc39c8be51fae0554117943d15b908be1ae94b7067506062e7809500da2b6c13186110b620b0c94f8681100620043e587b50f6606041178909121a30142b7943f2886508c3e78651040204fc1e18236845f18442d8868110021ecc40187cb0b9e4a7c281811f287a2f7a0c0cad71596047e2b787cf013311fc328409580da2b6c04a8c071876047c42c893f013208f4a62948715024eca08fcc07127e233c11e8859013102560368adb023e2dc432385b10c2222d42e78263276655440dd88010bc60fc47eb87b302be02542b28653061610dc464942a823f01b456d811f10b225341318013164618542b68add24763f3c11e856522d644d47cb830b286a401c657411f80da1b1456d86112aa2200c2d882c30b9e4ecc42c811f121e2b2c11e9487179e0d6c53a8d7b083e53ba08fc5b10b9e4ecc28182c3023e2a6c444823d160d047e32386112aa220043d985b10586173c13193b3023e178ca26823d15aa4a4c23c86e6823f16c42e793b30a061844aa8880322161afc5ee94870aee1ad453340b5a47642fc2b28231062501b6192806d106a18f415d8627041244ba036c11f00da004c05a8c3d24de301c31e861f0ce6159439c822f17c102d600980b51816060461a8c430aca1ce45f2822f818a12fc1548c4110e210ca05ac8350c7a02d404d82cb229244bc0b188bf07ea13041f740b5845e20d431e861f0aca16c40098e5d016a554440187b5062a0a4ca53820922924d7423987b9071a23c2117c0130301047e31e8013023e1884a4e82bb18ce478a08fc83500da004c2cb876b023e026c5b98adf164a08ac30c809302aa0b2a08fc597067e047c0c0c61f2089047e2b284530b6202d4aa8916f253e200c40087cb0f6a0c5408f8b69155254840f5411f88a60b0c5658ad515ae2a6c3e784870dcd02d630c8617163901b60368325106a14ec1654099987a2db456c8ab1163d02569ac855f03ea0eb445c40938b620b0ca4f86ce80db0c9431c80130c3e19cc2be806d106a32bc0fb811f099501b6192883500da301c6058c0d16ba2b2c8a48bb7058501b630f81550a76058c8a491e310b20acc45f83f527ea136c21882ab00da4314a46803880db201c4098099188644d419f8b7a8027004c0368017143d004e009947f00d9004e009941100d9004e04a8a33113201b400b8095051e2b6c0499149037218fc6038c3b17564944618861119a6138c343880310021fec40287cb12e61c6400980b502aa040c231845f030210047c640b5a5ce093a009c63f186214d461d8b6d0c2219e43178939127a0554283824506a6141458f82b50fce0cf422b84590b2208ac117822d00262b649738749054e3d9c14e80b48a0f457c1ad45058a6a0d4c58f82b50fce0cf424385910456154c56c81e1218513e629a90848573184492a91d284c718ac6644261856a1dea03cccbf06ae4ee2036c07929b201b203cc06d02be13c43118b5106aa4aa403c826080db0254519889900da27840368a1f144616c451285cf012a2b6c9d982c319b650f44db406d80da02545198898849b0bd4143406d812a1b1414780930372093404a9149051e06e404982631fea117426d8fd708be058c5a2943d07e21b141478a3313163bcc218925100da266461e406d8d8a2b6c0368a5f05260ac415c83530b9623f45b7876a8863191c2f1860d126a10c2131c09515b6128c467913504c616c430891d3168e20043d983ef03a218ac328856524762ea421f8bde89773a4477881691d8d114e319863118090f8e1ae8c550fad0e2e8998eda867f173c8e741ef83de499a155cad915ba0aac56543198c66176c836929f101a17dca4843099c02332c7ce42af855a223493842ad8bbe3fac19f42ab95be2afca5f84ba812b469404a429b8eaa3dca126cb311762117c7e342098c0e196a0ded4731fd60cea075c8a91db50266669917d23322c7204ac0950cca19ac04c81c5098e03aa0ddcb5d0b3a2dca075c093012a19941ee8099246621dc335837b113215fc2aa835a812b026404980eb0326025480483090f79025604a809301d6064c0628099064a18f40dd923301c618f4192857f098a2f0c43b86e306d64d2c89490350aea2a72075c095168a)) (q (ReplayFast.packedGroup 6 0x2c5a19cc6470abe4d641d68428862b55248d38a5a8627479c8e991c914c506360078013062606bc0c688988627059400942cba57a40ac038945a85572a249548a92852315dc4be4013801e2d7c009428992ba508211ec6110ca102d632380b4845b17342b794430a9a07841cd84fa8027003c809801283c71d3c62640c783c247a205ac8ef04790256573905723a5004e0078b7d001e004c04a80b51842309c5b3892712562f6c60d897b018e186c61240c78a6a19e42d886110ade18b4aa888f5100620043e587b328861534a1f865103fe0e74221841d027e1b4c3df8735045608b40f140b5812a02d460f8bd9229210fc5d140b5812a004c007861b016a2d845a781eb16c625ec308856f04f2162c8a48b40816b02d460a84f70a6a18445ea9149173e42140638acc84f31fec7e990bb10061f2c31884210a9902d62d882c3229202d4063843f156502d60638abc812b025405a8c0318d2452421f8bcc816b003c0098095016a186c5c284f70c222ff462e853522922f1c84280c715d502d605a8b5b03d6186c5c4861129b61f1c36591490b162d3205ac61b04f202d483d815521360f7c14880c7835e426c83d815f03ee16842d480c703e60c541b88288852316c433c8291100655442fb8611290a2bba148c7cb2876536c1158aee84f316c4630862f0c221a0440087b3035e13a4a698577189502d62d8897b0cf22fdc4838903180218d4308856f11ea1a0440188010f961ecc1a294430a9a02d4a1f40958026025413c829109ee2fec62d941f0e710a460078bfb18b60e8428182ca84f30254009800f0c360a445ac81eb04f22e1a148c00f002602544bd861b05220c4c155431589d214ba189c95d0e710aae4bd8291229210fc5df429197fe2fd415583132972203c3d9829106160c74a1f861516210c4e29a856f0c6619ec243847f06262c4418e8291920241ec274909b2292232c1ef85a90b422e542d980c7158e0d741158fd4818f07cc14480c705210c4e15a87e4855715bc480863323de15341ae87c9158e1f7c274909b2292232c2d485a1172a07cc2d982890526508a04ac313002602541558b5509ee41b4308880d0d96162c51c42ab83d60c5439c856f05550c560f58633023e2d5a04ac633062a13dc30880950bb6140c83693b3101e20342df85bd0f661b2c8e984db27ea0eec18c83a11f763e441b5836d06ce3d7c77d8f7d0b12149a18cd149177502563088bf10baa02545f54315801e18cc4bd85b1062a140c83693b3253e2044407880d09aa17d430b87cb0f321b2c94584db27ea0eec62383a10e72546c2458fbb091e3e442b9857106d604cc1b68f5f21a6036477d43158b620b0c31983150a6a047c56281af246613a484d914911960f7c2d485a1172607cc14484e323920a9c40194ef14dd0c562d882c317e62b04308955110061fec4b981af246641ec274909b02aa232c1ef85a90b4207cc2fe8289054e29aa165c1af0d860b2c7dd43138c36003a165c9870a61004e009800e855713dc5ab906d101a1b2c8a48b4909c64a2a14ecb3b07c62bb2131cb0d0ada2b0a009c1af0c8e426c2749233071207d4465400f801e4a6c007947f046e0a74506800f0026287c50e89ff04c6288c2d88adb0c22536c3e386cb0d010a7631f800e846f08dca3f800e846f412c11b915f001d098e35c91ac846f003c8d28adb285a452411b929b28f908de31f914925364924a0881550faa185411b8b6d18762eac5f084f90b8108de01c82b5291a1d9c86287cb100e4ed46058be529b630d2007c237201608dc154800f13c2273415a8237144a2834319857f15b6185431188bb155613c44d18cdb19aa0b5450d423784c60af411b4263801e098c4d189e1144628943d389b70b7e08a45068633287a336c66a82ab1022055414e42ab941a289466d831913fd0a7683889ff144a287c2e78a2313de1f742998a1a84c7003c4f08263143d06f61ae81bc84c7003c5118a250b620b0c4db800f144628948d98cdb1436185c6504237846e41c40078a25141a288c4e682370c3218cc4f78fd70b7a336c41289fe846f05940aa800f1446273430c89e1056a08dc64889a2846f003c5118a1f0b62003c5128a0d1446273430c8633143e2a742e791b319b64a7a117c5770d6907de1fb83f506c200aa0ddc8a52549003e825800e80db3e6475984811f41003e0078b7300da2aac0dd84f116ba18cc311857f15b62db4a5c8811101e442c3d994ed16d1003e0368237001e22ec5428aab09e2004c311847102062b6c1548b25056a07dc61b87f5185d07de4aa846d071a001c32381f71951003e03688bb09e2004c311847108da2aac8b5823715b60aa495e822f06ba098c14e82ab109623f42c0910528063ef475d8e0f1f86121400742ab89e2540c2c284f113620d9c17f81f311950a7656c8ad715962afc13cc56f0e71098e009846d071a001c8b58fcf0c8e2b6443681f711d508be03684f10026188c23882a9257a11b4555916b046e2b6c131822f053a09e44d6910520e2461c1b3858502be058c01581f305fd0aa6278835529f50a7603684f1117651ec009862308e211b4555916b046e2b6c13192bd045e09e48bb8aab298a22ec31184f108da2b6c1319061101a1d9452e950309e226c41b381ed1fbe23f47d484031c0909e627880130c4611c495e91771556) (ReplayFast.packedGroup 6 0x5541f085b32909071e037809901520cfc0c6844120962d8463d82b50ff625cca1694112a9a2b32054c06f0152071c8d2863f073a063462d84f70742175c2528483189d071e0c6806f015231ec40087b30f32200c3e5861909fa469431f844109ee18bc252843d0caa0c6418583a11286158c24640a9813202a419c818c815301bc04c818d18f61fec4b9904b01522d5415a942d28d65534a0840a9831a45248d2863f18f620043d984e1015212941248b4717d102a62238b9280df02640c6806f015206ee5828441162902a68a4806f015206345808447166d02a68a4809900de063427080a9037641b440686cb22fa2bf427091c883772c0c054843d031902a60c68b1309c2164c586406f81320634054806f03762f62037c09900de02a482581c72292063463d87fb1fa61384125850111a242ec5b18ba1055a305c2fc948714f5092e0c682419716111c5ea41c7831a2f6c2208c20815302640c6824b015201bc0e38241229241b440787b310221f2c2ed84ff0c660a7430a84a5201a10f432a856516960c2c1f18abb24762efc1d089430ac62ada14ec959179109060c68bff053a2fea0e3c099031a02a403781c720de09820e3c18d17fe1294837818d172a137c80a824102ca08fc538809d17da07744968a71013a2fb40ee81c727d637846ef8dc706da117c6e681691b750a7625284ff2a562fb2125c099031a02a418a8c02815301bc04c818d09c21864054863309fe19dc63d88010ff61ecc7e9906d21761a7c2ee84f717e2092c56140a98c3202640c684e100de142c3628c7b100220143d986cd20960a7405484fd075a0eec27b8aeb0c5e129432a843d0a3e0c2c5e3819906fe13bc15390b50aa23c9a1ddc099031a01bc22080a8875b31ec3fd82b512e652340aa844120e23262054cc7b10021ecc054429d970a11045ad40a998022ff41248bee80df02a4037809917b206340ddc441183d01be04c818d053a31ec05487fb1fa60cfc03785012176110460a406f8132063414e8c7b037602a41d6833f0776110448f8c0f290e01bc53c43bb98f61fec4b9844108390eb604c818d067e11045b0433f97aa06348a48447171502a604c818d03760a74054833f073a45240c6843d17890e76220818c867f02640c681bb053a02a419ccbfb2292111c5ca40a989c2186433b8c7b0c6613fc3fd8fd30d3e177485d906d16aa23dc0548ac3290e29b40378bea862b1104634429d853a0634220843d22922f1a157c3ef17f90a7604c8bfd01320634285914907dd098621e94f6812b138404a424ba47615948064243894a2d1a04cd29b15560a7412180992292092a04ccb1b184e186453e85bf20962d9c15a82290131090e55582428337066c8a7424384c20a74121904b06b6063427f850b19c1098612191491556412ca1e8260855b2d8c6118ba119362b3a14ed1491556063482e82af04863f5c0aa91b3053a0ab4315831516c206f45664315888e2e8c559832916810ab627b8b6318460ca4567429d831a142c7eb816302be05547fa84db053a0ab42c98976855b0fd459b429d89fe18cc285839d055a279440787b3053a129430a900d0ade2cd42238565177e28cc19c429d853a2e1a157caab202a090c8d98261831a3f5c0aa815f02c60abc613833f163630845b38ad30b620982157c2af075a31a2157c2af1672111c58142af89c2463c30c88010ff61ecc4b982af056a5234577887915d612948068b470aca0ce457242af970a111c5a64243a292090c157857f049706347eb815502ca500ca1e83bb062a173c4af824b14962c6457988930f510c5653c8acd183e1e9c5b0424b92be092c2238ba28497138430c831510061cfc12582b505861b3c1148a44849729545a0824b154d0eee1dd843108522cda218c9e510221cfc2188a511602092c551443189c2164a1ddc4ff0c660e7415689e520e60d6c1dd856d1bfa292404e8aba87772d2c52c824b155d0abe2bf8243031a3f5c0b291b307760abc58c8b1515e60ca454c42af9fae05940aa863309fe10a45518af711420aba214c4e107eb18cc2c98af5037a2a7a1ddc243031a0eec1fa8ba3088e307a1fac243031a3f5c0b283bb236613848c787fb12e60fd420ecacd10be2d821fac4e1231e1fec4b991b307ea217c2238ab287eb05942238b40877706347eb815502ca46cc1ce863309fe0eec156cb8315d20ad415643bb831a3f5c0aa816523660e7431983bb0ada111c55d43bb9fae05942238b4a873f128c822439d89fe18cc2708619231e19dc3fd8fd312e61a7c2c885dd23022ab2121c39d0afe412c1218b67184e2c6c53e82b5045218642df8098848750f40c69149064a20d42bf904b01363f5c0af81631fea478c26d82b3058a090c2e48887073d0e762bf839c872b318c7a5406b80ee20d417f8a97042201ac1ca439da02a0e745b38b1b23662b4c1158c270c320ad461085b101310e7680a818d1fae45241928835073a058c0af91b301363fd48f184db05660b141cfc155073d0e762f18639289a0e721cfc39f170a31a459c8aeb18a218643bd439f976e0e7c1d6c44717990e7e0aa868510061fec88587cb12e60e7c30b83ad0c6a17342b3854d25020e6c1c68860875b07aca468ae4873f2de4a468ae0873b058c1f8809b0c3e10c21c4cdf127c63b721b0c6350c5e318219fc6110c32))) (q (q (ReplayFast.packedGroup 6 0x7020fcc647288a0bb20d2c1272051066e1a9801882c3182452b414f9f3a145c7cc4105a0e24dba075c20b040a3c5a034c07300ee4b7a00cc019035601a2037c34702c200aa034c069029e01bc09486490642023e250858309390066047801922ed023e124806f00d2094c07584b3011d03ae0a9821f02520654071858320a1023e03781290032094c04782ab011e1ff40ca408f832a094c034801900de117c0c887eb04c6412c190835b10fe192412287eb013e023c22d804708ba13dc30680ff05e20b1408280eb24ae2a2a075c649094251c423b846f07060ebc075856924dd03ae48980eb03f220e43be87750eda1d3437f871d054a0a840cd805918fa0692131c06f04a60654034804701be12d41914249864a01a20fccc5f1df1057e3248c528187036c9cf40998132030ca898f768187030c77140999d863b8a034c06900de02640d481ab0252192417f9001096a1b8a04cc06900de04a482d82ff058a0b1caa2819504260a0408281f880d70b3c7544069803245dc0378019220e0abc0b2806f00320de41248069013206ac0d4806b06b501a612482af030e01bc0d581a900d20a1c02582d080d300641bc8249055e061c0c281af00de51c404c81ab02be058c0dc84cf04f64524251809f096a116c27b905b106a0bfc82882c5076e0784108889f00d207ec125926f0a6a18b415182bf05aa0d7c1318c2a85ab2ce45758c69178e2ff430a908484c7140413142a39f56396c1518e0c80d704a4324905b20021924250847500d6160a157c81b049206ac0d4806f055e0b46324900119162482157c06f02520aba165c5ef1f850abe12481ab037d0266037809904910ab67408edb02ee3d9213dd1490936077c164847284cf31e47ab8f3304ea38ea127cf611c763d744558ec0849731dc1ca8e80849300641bf406b80d60b22120c78d08da537424d42358c9e08d20e3c4010e4d06fe7eb84d9185a065a0ddc4d9191233da07dc64904f5026607d92ac812f3ba4288824880eb14546a6401980de01d4268859b09a6092c00c80972a1e0db42f38cac812f01d4268859b012e3f44037807527ea06ea04bc06f00ea13441fb85a504964fd400c86c5012e1f6432f88d280eb01bc03a824b0032206c1298c830d12233203ac4f100ea0614125806f0032071a03ac0750d121a34157816302be01bc1b89233191204a4324830320a20bfc0ca8099075e4bba04cc60d094209040df842c80eb0abc1568267049601bc00c84770d8a0dc4325863b00ea094c332824f0712083c0948389066608d404c42af89e20ab412580190d8a094c3348376855b092c03780190d1e1ac4362429d8b4a33da133c267051303940dc426780de099c31d828926de41c40c590c88513519403742678496006467a42538fb201ba125c12100dd06ee1b381ba848f0f5c24f4241aa2e00aa0efc6010939071e35386c4837704a432483028337066c646826f0dbe3a8a0cdce9d0dbe39a204cc0991d4104163228c6a8133398c0ba8dc4812314740874075a57a117c24e401980de519c094929b1f9a412c85e863f0b46167c31b86b7003201d40c8946528b654140aa82cb127601cc1c3949b0fb21784482836708321174133824f125e51e4144895b0566464ca348a9f165e2bd497d8afe80eb0064037929b0d323f342d190bd025206ac1b9836d0bc20bfc816890518ca106404c947c803301bc35b86371f9a167c2d1863f217a4a6c094946701220644a32945b2a0a0b2c49d807500e603241c3949b0fb241442f0890509b60ed4185836708321174014838304ce1f84127892f03be51e4a098289192a0acc8c78619232620041298751020a0b4400c81751bca0f3c46e40199dce374c4a5801881234a6ca3394c10c6e1a647e685a30c7e42f409486410d3a11dc0d5837306ea0db42f082ff152e1aa48168217120a12844bc8c65083202444b8861d0536066c18781bb084e390c3418a91087e24720ddc5090f5e1ec438186ed02364ddc70f419b9ede38f47568e831e2e3dd4200883b048e2a42054c6f3132102662858667233501e62708ca280e342ac382886880df0634285807900de0264038809d848211048ea407980f20634285809d00de01c4a74407980de51fc037900b00de02640c6850b00e215fc3e0806f031a142c038809d00f210f42208bc680f3063404c806f0a1601c4054819a80e313c42bf907102be01e4038828f0226422203cd0710b8613c403c94608337142c01c40a98c5e0634252809d0bb613f434f806f09e222ec3119149056a10f430a80a905aa11045d940a98a8e298204ec06f28fe01bc2bf818d013202745898b0f09fe1294586952b16110276037857f031a026404e84df22922e5c5c98b9109fe12940cd409da29201bc054818d013202748bb806e813b06ec252862f0a1622ec278947b055e13fc04e8b91033754ac5c7409d888e23dc4798b5514da15b404e8dfb06d60db41b38449088a37b46ea887b0416066a0ddc57f0f8102a6805806f8132063405481bb015201bc04c818d038e18fc5888b33074213f48d28b371676005c252856f1f6a491c7df41c7815206340e38441087a452457f42498a3a3bb20e3c099031a1384054806f0c7e2c2c8d28b0d04862c3a054c09900de02a419f81c7209618fc5b28c1f18320ad47e6942d0b422b448a484d91746) (ReplayFast.packedGroup 6 0x1584491890f122a24642b493030a95001600280150cd2436464440159912005486c400584a632240028373259633b200ac00506ca35f2003c20b0b71001619290d9000e0c94305801500d20ba436d80050046053405f406980464af41574023851615fc26d8325000e0bac00a930b0c160bb4011829301aa1ae404d853b139e27444eb92cd13a617544c94023800e0c940e240078046001c1c6840f00460fe400a800501aa001c1c6860b0a7614fc29e82ab115a117c99d8b5302d601a481780750cca228c052930b03ba446c17780a70df603b44a49507130901a600280d50cd219ac3f1932100d1029606a864b000e00cc966881f1ac2161c68b4069800e0e345bf8a288047001403a86650a7614f425b8b530796131c26280230516005433486c301aa192c30582ab00d20b341748111014a509469986fb0176324c4fa89ef0a3615aa05dc007006602f2052c41503aa4c1c03e80a510e501a6011828b002a14fc05d81dd03b601a420a40bb800a01d4011828b002a19a405d40bd9a26161c6af4023800a117c00280750cca001c1c682ab002a19a406a860b0a7614fc29e902f11464cec5a980bd03b6084437d8007071a445468580070066008a05ec00500ea19a400a860b205e1b0c06a930b138e274c22389cc817742e40a6860b058d01d603a86070c06435a03ac0150c4a001200ad477000a117c00a4023804642b200ac3250c0e180c05d866f06d60052011c1350179005600a860b0046084419340238c0e14fc3018ffb1265005608283250c160bb405d818f0556166429d853d000a181c301866f096e2d4c3478007071a445406a80330b4e00541ad826501fa0ccc970819526de08541fc80ed0046252200ac0050c0e180c337852100ea011c00a40758c160bb4155859f01aa192c29d905f103230e496192cd256e153c03a827312ae3272082c60b0c0e180c19280bb0cde169c176868f069600142d3859904ca12dc082860b05da063c155853b0a7a00145a98007071a445406a864b0066078c4b692cd19d64adc4b490ef197102f609d8cb8817700141ee866503ca02f405d9513000a181c30184c7097206c205dc005064a199405d81e58a760b4205ec0d5064a001433280bd0a7614f425b8b530546001c68c8d31199a33fc6b1820707324d1a0d8c0071a32369c6558c8f078e10049e940bd864a001433280bb81aa192c303860b0c06246c6668d631a460c6a002c1b1000a02ec13180d505e24c0418140bb83ca180c30383250ce21a3c26d81b1000a02ec07c8ced0aca082413180d5000e0e342d2859905e2104c4889301057e27bc13d82a0800b079400280bd05010a8e0f1912d0df50a0614085a70c1600141a483250412098c15282a2857f286c87e8a22854b33b4149856501aa182c29d853f2356286c50e89e1143e0ba42d785cd139a17c421a82d313463f8c5114281998600163018607064a19c41b5800484f7081c97240058c06181c19286710d1e06c46768bd10412098c06a80070b4e182c155828104f60d2c15281110542001416a42a181aa20c441982a100fe21ca152c60b0c06181c19286710b4e06c4347827b06960b346768bd105020aac0b5820901aa192c003803326960c3c15f803f21561d74152816b000e00cc01f90ac861f182c3018607064a19c42d381b10d1e09ec1a582cd19da2f4414082ab02d6082413180d50c96001c019883121561d74152883102d60c3a152c3171a0d09ee1a9816b055606c41928ced17a20a04152864b0a7614f495e83151a223344020827b08ee12149c48d0e862b4af40b580d5000e00cc9af851d19bd0a960d88353000e00cc192820904c6035441890ab0f4214ec676864b0a7a4af41878d11054a4ebc23b9388861f001c01990f08607001c1c685a50b32104c13180d5154a27ba178d219260220ca16ad32b18e90afe64b851d194d0aae06d80dd1a090a966888cd1095e343a151c007071a342c5528c8125da33ca150c16b01aa192c00380330da2434c86e9381190d0a06150876f040a347a104c2a30a8634420f1c045007e32920b5c3c7000d03560f1816b01aa182c104866906ea00641408415284a44a2140c0d5041219a430581e300320ba40b58007071a0a0420791df260e0754262938a8503182c22f902e83c703542d2923103c5082630582bf18b244a20f1c16b01aa181c305853b0c060db41b2801903c619ba0b5c0d50c0605ac33490d9041105ae00c857901aa19941408007071a16942cc82a505aa08dc155845f082605aca88888d1b46324c27088e285ab0354332866b220d0aae00c80d505560a92168c21d18990aae003838d0b4a117c088840f22ea135a152c0d50c1614ec0f1801881ab03543038603054a0aac33942a581aa180c30382a50ce20064305836d06ea0ba410e865722510a9615280d4857f0c7c00c40d583620a0406a80bb057e33b430393011b0e30fc24c8236857f06c415f80d4858f0ba481542bf863e409a13dc007006612b409e827a855f0c9496842ab86e619b2152c3730c0e465c00c42a3827e04f468342a18ede3502140c4c304c509ee0998cd084c71b0c12941d784be075a129c6070c06437a0b5c16b18ea344c0b98ce884930c7438a421f80ce01942f9416b82d633ec0bc8c7283f30aec81b81f905fd059e7658eb71efe059c7b141c185fa)) (q (ReplayFast.packedGroup 6 0x38ec1668f571e960de41728f1510c60bf41888f330eae09d40ee4327830a136c269431f81f23b6a043c4e9010e14ba18dcd3f016d021e27480871d560c660c284d284470fe4201822285d308741358f14844308841bf41ef83de1baa16fc5831ec109062338f5c82db1a5418c9360810f021c274816c810f142c1208ec101e6021c2918f691ec612041e692f4810f021c29441efa1ce12aa043c2df1d0205247b282411d8203cc2858f69014237bc07282e91ec20f542c181ef063611dc18f808726dd0c7e7608e3b151a0634388408787aa0f9c0438463132907be072841b084e38ec043936f269634f411881ef0aae2b8c9d8431b81e64e8c3d787b10e061e1c376811900b6014c8fb844f063338ec1fc936e85d303cc1e0842109124e8c3d787b10e061e1c17481191c76014c9ca936e85bf3d9409682411d8203cc0b881090dfa1eac2858f692452139424483f907fe3d84156c2c91eb909061208f5d030e38ec54682ad20260b7c7408f690a521a547b084b322d50b7e15682411eba118c29442ad84823d74285852308ce3da47b18e8109020f3466c4241830e0ab412083c70a1638ec5469368855b061c71d84271ed105ee0bd91d1274d09061fc8401044752cc6f7416d9db603e40b6403180623daa0b6cec101e63b6c0b58f651ed205b46f78865010626920b6c4eb0a163b6c0b58ec121ee3b6c066936f1c75028606b81730106100c90480a081f33d9418f819902d60f940b682230a5e2734007862708ee03e47408d8b1d56125415d81e481f3054c07c874710b647142319257097a286a111c16d07ca05ac7b281991ec614641118eab1ed214b424089cd001e0b7c3138e8110b63fd412042239eca3d8c28c816d07ca05ac0cc82230c4e0aaa111c52d139905b61f2816b04423aac1f282cd02d9088617a818b1eae3ccc71d828704ea0c120b6d0271d024c6474088c502d73d947a9816d1d8205e46f78199055a4d547a5816b1c76033409d8019059a0b944318f690a1e34da0b5cfef269600640c58f15048a0b340b58eaa836703c487a41a789de52ca018c3f9044200c47ae8405036500c611083f9034e118c0188f6283674dbc6f740318a3208841118f4b0276087478a8031042e3ccc02181fb26de37bc0bc80d30635069e1fc822104463d2c09d821d1e2a085c79981b30332136c1568e8106324d4493686f5048a1c748ec8def01a60c7c0d34319842e0884799804304463d2c10e8f1503f61ca437c872d0f2e04ec01882c91ec24d44740846306323d8c02b8519095611fc7b4431988c63d8c28c8318863f143c7b4431b86320b247b04319878643c218bc40325d902fe040803f01a600b405f90f08487128c11e41bd809244e2049c5cd0125000e001850b031a27b203cc4e90a55000e5cc89ed037a2e8c03c800304862e948d2863f173e2e845ce809d8a222d1a001c00302aa3f5c5c58b9908822e7a001c9ed00320c5c4f68019057a2d0404e8a5b045206f45d18b9900f2479c3fd800312e62e2c19e85db0bf61fca04ec9ed003206f45d182bd16822e6403c8b9f25161fec4b9809d23662acc19d8317a2be2e920dec57f174206f45d2862b173e090c85188110f6a22ec52d89ed00320c5c5a0903915660d442bb8b9a862f2e64001809c848727b45cc85011716006415e8003168106f64f683590031000e19880030a16004c4f6400393da006415d929b174a0a8c7eb8aab174205545d1862b037a2acc8d98a5b001e006427091e70ff63f4c40087b310061ed43e5800310b20c5c5e38bcb04862f0218bc4ff0b260c5685d926e80070aec16684e1174a2e7c151885917422e7400194b8861f12941484305937a0c547e9830f13860c144db89e5136a41443ec839b062e12dc4df43179fa60c3c4e18305136e27944da879511a253444d9828d13750c563dd87ed0ff64a144e0830f138615fc4df862b0c4613c44de94ed13710b6e16d92bc861f190c18289b7137a4a5c22089b2860b0c14a8c89b4860b0c145be89c2860b1a447fb8633137a16c42e7901311ae26ca181c20900310bc663c8f5685db16fc34042eb83b628643178a40823f18b408f42e981a2108c1d142df826648aa16ac61125390b4e0aa8cc083470a9c0d142d18a16094c0c64005800a183a163c00507610afe0028a4c8117001404542af800a0b7a141c00505050aae002921a854b00149b342a3800a478a150c00508d509fe002827e8517001432e4285800a125a140c0051ff109ee002828484cb00148d84263800a16aa0f2c0050c19000e30885b1168e215ca68951b03ca508ca1f81ff0786000c06e85b884a7550400c41e5968e0794a1180dd111d087e34f90bb0c66284210ac5b10b7a27d2104c0050aa901be1a1806e83cb18b42e694ba83c705540de41dd8db221420edc62b2a5107160029294836300141a0418f8b9e176c502415f906a057a0b5c12f112d041609787408177100c05d40fd81b2150206ac353199d02fe01f86c8817b1b0c26440bb81ae219a052c3bd071d026e59587f680eb20d459340698b7e1ea2011c20710a900561038304800b51dc00286071912019c00a80230a462304921402380460054644837321b1005664484e90029008e6448d27000a087c026804b009214ec6ce8ce7182622dc6cb4015800a087c026804b0092181c29d88c11466) (ReplayFast.packedGroup 6 0x259c760403f807e01c4760801b00ee0884755407780e23b0400d8edb01f201dc22f8e81007e4c5a03bcf6900363b6c7b1813d007e021c2898c490e3e439c1e684ab08ee003a01fc03f1d563da400d8edb010e14540948236807f0064313801b1db605ac0668087007e3d2c03b8f6308be3a047a982d71ed21a5428a81e51ec2124411b407780363b6c04380b0807f006c76d812f00320b340b580cd007e01dc22f8f631ea60b9443193e126620902058c12f0a3a0f3411b847701174b6c08d407780320b340548e8080e3006c0aa80b3032500b609791f880373da40a18eab0012006c7b18151005a3b0407980711c76011c070858300fa3d841ec84891eba4db43bb8709023901c601681430166065a016c01b1ec605440048087030e38ec213802d1d02117c7b28463044614347ae800f078e11dc25a80bb0f0637bc7b0804d0f2100b60c38e3b084e2a3400d8f6302863aac004812d01de1a547b0804d07aa4e2c6f791f526ed006e0a18eab0902006c0d48ec101e600ec38487970266002404381ab0a2200b200dc01b2a1e021c2888030805b128c00784ab037a0ef403e401b82863aac01a8e80801307ec190830b00363d8c09f80090676050c7558f690902092c11a824e8013006c7b180091d8201dc0168edb205601c42898f6880e3021c018d541001d00b6190801b1ec604fc0048ec103f6050ca878eab1ed20b3424081270621006e00d83210616021c1bc8f69005a3a0422f82bf1eca1244286800e805b01dc043833b02863aac19081fb00f603bc448802d059a192c00c88da8013021c0048edb02863aac038800f08ee00c40878f628063002476d8143010e01c4007803102aa022c00d407180123b6c0a1803102aa006c0388f690a223d8c045c49106420c2c0fd819706f23fbc15f824a80e3002476d81431d5603cc03b807306420c2c0fd807b00e200b4527914280e3002476d81431d5603cc043832103f601ec921864b005b3aac0989378801301c471d80cd0ab20c8409d8031005a05540fd808701160fe40fd851b0a3a3d947b1840d1eba0f1c22f80091d01022e0078477011605ac4cb840d007a117c3d08f631eb212aa045c0850d5e3da2038c32102760664018802d00360c2c0fd80732696171c05880711a7a10bc04583808163036c043840b08123d940b58f5d0a3600cc1e3883121e101c6062801b06420c2c03d826504f6179432683b8807b10340618f5c806300b41fc8155064237bc0188edb071604ec0ad40319bde020c19081fb02863aac09880f302ad00b600d83210062156471d802d1db6033409d815503f601cc03d803d016201c420d91f70dd6438c36a871b005e00cc19382411d0102c676d8def071602fa038cedb0276021405880ad004e0ecc23b80711d56124c7b48f630e2e07bc9914071819a03cc9718705060e3d4c12f8f14805b00c471d855900360c840fd807300f6050c755813101e600b46f780ad004e2a3403883b308ee0464382939f055901c6546832102863aac0988e3b08364f12016c0cb005a0c840a18eab0262006c0fd8071007b0f1c156403182aa0c840fd936f1bde00b406b80311db6050c7558041026203cc43487010e0a1c349cf90ab03ba3d741e68f6508b63d8a018c01b06420ccc9b7813b1bde4bb420082ac803700f40ce8ec100363b6c0a180311bde4dbc19c403186423d8400d8edb033a3b040a18eab02623da40b980311ec905ce04181730e1d00c60ce8ec1005a0c847b0801b1db6050c75580f300621c1409880d7008a07ec1a390aa8063050c4348eaa803707ec1908f61033a3b040dd8def226600c4069802d008a3da418f8f6b043a3c541a380d3005a04ec87890ab0a261be47b1801b05b50c7e190813b008a07ec1e290ac80630674190813b1d823d847b28031063e38ea018c1bb1bde034c016819d22660c8409d8ec11ec201140fd8f690a1e42b497683c500610c7e19390e5266506ee0ce807300ca06ea0cec03d1ec20c841a08eab0262067418f8eab2966061c6f78e3b1ed210ac2448406833b0d0401e8f6100e6484c6f7819d1db60cfc1a3c3c3077e3d8c22d8f5c833b37bc75580d3033a12147b1845f1d0222a498b419d86423aac09881fb1442067438380190ebe4e3a19dc32106160f9476d403d86420c2c19d803c86830c84185833b82860dfa19cc155032d00f61908eab026200f47b28f611ed2122408d87090ee20ce20eecec102e6020c0ee433986764e8a01ecf61008a0c840fd803d1bde00b419c8edb02863aac09880d7078242ac19f87051d8203cc434433f8642050c755813103f6061c71d8f6901960e5c215924c867300f46f783f9064207ec09d80d3005a3d8402283c10676505c199c5151ed100f61fc8f61064210347ae803d06723b6a01ecf61070a0c840a18eab02620cec1998a8d030e3da401e8ec086773d842108f68867304ec06d833383f61ba2193cf6502d62ed2190c3211e950ba62408f6882af045c38387010ebe1c3418882cd0032055a16dc45f1d010a7e1668018849f08747b541dd82ae3b020a1c1dd1d023d4c1b28f4b026e0614760802f028601240d581891ed2156471d8a8d084e47dc375875b113a3dac174807d216221c41ee824f1ec211fc7b141dd853e077416d837883bb0a7c7a580f7064e3d9422f92ad08d23d8c0f2813f0312)))) (q (q (q (ReplayFast.packedGroup 6 0x30606084db20962784114801d139a287c2d88cc102d7055426940c1a096278411489cd056a007430c919f0ff625cc19e815502d22894032800f018254ea0b4c64302aa287c94b90710f15056e3d987ad0c4e53b205ec0bd0d7904860ad843f02424924505415b887e048450583f90d761eda090c169087e056c4fe954107f21edc21f816902b604844fe4169887e28241fc8b5f0f6d056e21f816b02b6281c0b488110c22532c9f88a0082d71fec7e98169887e056c503863307f21edc2d99063035e210403c89dd09460d74182816907fe1e145004169968e0b54a278a0282b70fe430d87b682af02c44ff401d803a288a02dd14913f50136509804d141a001c50c801702d901360038a19253605ca003ca13000e272c4ef804d060a016c50b856d0afe076a02dc04d060a0ca44ef4007809a0c144ef815b000e32c450b404d809a05ac50a404d80b605a44e58157141a01344ef81af033a285c36081a313421d8c507419d9396055c506862b276a20043d9824300f105a60ab8a0d009a18ac2e7815b000e285c6598611063a1a0447a81af10020a4c1bf87b301f2534a02dc16900b640544d0405ba072272c02d8a170c56173c7f8880310021f2c3d9804d0c2223d411e86530526128c1858079216e08ec0c28a1128da0bfa02dc05b17c628320b6c6bb0d5501be0ae806e809b15942b7923b1421001e0b58a150d3a0bac1a982bb141e16bc0038577009905ae0ab861b1419001e0ad8a170b620b342e7869d104e20ac50a82eb0aee205c2f881c301ba0a4439183cd000d05a60ab8a0c82b7055c13e801c82af05a440686cb02ae0c1402d8a1702b64ed44e5415b82ae0c1402d8a170b62173c15d816d276605aa0abc15b13be055c22394750005055e50b8169101a1b2c0ad89df10221ed480a89a106a23fc44e58627038a055c4c4415b8b9e0d74115815b142e16c415b415b86ba05a440887b50e8a15fc50a815b134216d414a87c506a21104a1181e10aca27f49178a1082b715240ad416982d2418c0ed819d0afe285a0ced04b13be0674194830482d306740b48304833b173c0b6821f016a05ce22089fc82db1404a1e89fc82d70a8c50a416986ba412c4ef405b82d2284422380030a92016c4d0416982d2056e223800280b716d433d8631088227f42f5805b02b505a62e185e507d613cc13182390165056e2bf8a1482b315dc47a41578c8e0a020a9c5eb054e53920a8c361061d050e1088cee824f16bc2bb862b0576092433a81c329721444148411989fe40348f690ba821f190ca4e410593f6276c4cf87a713f103f64fc947f13f503e6292852100f101761158cc08023004402e40c180220302037c01100dd037e00883b681af004451540a78022029a066c011064500de0088036818b00441f440bd802202f2061c011271502fe00886d68167004446540b1802221ba056c011118d0296008873a81430044459409180220fb2043c0110f2101f600890b080ef004443a402b802200aa038c01100f9019e008832e80c7457c00c404d8a8a1f7a008c011063a20d2008c0190021012e27f869d13ca0c52023cfc10d4a3eea008d23300ce0134025804720a220d41b9836f064a018c0088009050e09c41824067835e48ca031c82d107a018c0258067106613342528f3e80cb16fc161830480c318ac9488e5680bb189c44a81e480b708b43e487df018a016ca1182252a4d016e29a85cd045a1f1c3e983df0981012635681e4807b00644ea40218936077ca6f846c803b00745a8401f8c92079200ec00f143e027c3ec401b85ba0a82008ce45003a00447208365003638a200ec0111c8239141b2805b1c51006e0258e350042006c0088e4103ae38bc0fe80491c42007c9ab8e1b025a018c033806500c22cf412d8009003a02b41fc804d1caa03640bb8e59270e1ba4729401b803638a46db8063003e00f40898e1b02ea391402dc0111c82012c71a80491c420d8c72680fd001100f6008831d1c81006e0088e4106ca3912008c049061620ba004c0091ec60f3400d8edb0a3a00f46f780d300223aac0438f69007f1204058879e807b00f40048f6300220ba4755403d807e38ec9b780091ec6006c76d80111d5600f40488ec0807b016c38487970e0a00247b1801b1db60044755812f008203e47b4803d0a260174255405b80123d8c00d8edb00223aac09782e902350026004801b06663b6a004c01b1db60044755812f007e38ec00480db00b63a040778f69020a3d2c0a980710dbe1c1437f87870e36067c45480df02da0b7a038c0111d56016c740801b1db6036c097808708ee08dc12a405b9ed2006c76d805b1d82117c07c405b829a006c76d80111d5604bc02d8def25da10042318f5c80b70044755803f1c76006c76d800901be23fc2c183d91ec23d74244936d0872315a008c03f1c76006c76d80091ed201c4740814100ee036c28a845f1eca004406f88ff0b060ef41ec8f611eba10841c283ff089e1e4c3bc80a4802300fc71d8f6903163b0400d80711d0201dc76d851508be3d9406d8f571bde0e2c18b84030142016c13480110dc21b7437284630ef21c2c3c487ab1eba056422784e707220cd4212841f101101de7b18f6900363b6c28980870252003a038c01b1db6036c038803f1c76062c760801b1db605a4473407180363b6c01f8e3b0316) (ReplayFast.packedGroup 6 0xbe0148d6d0046359c22d8d710036335c2318cbb01de013c0bd8187193d00b60148d6d0046359c2318cbb005e0f6400d8cd70082013c0618187296610240fd8c9f01a200b46b583c12726015a016d16b1016178c21b40298046359c01a8cbb08ce00a46848035197605241e6801b19ae013c6b88517007e00040798cf12a1e0b340248517079a008c6b3801b19ae0104027879b0f3a1e843c090dd0f0e00b46b583d30086021c4748c7f019203a407084032156350c64f8455052e028a021c7a30e561e5c00d8cd70082013c29c853303f6017c0e680dd1a4208646a1403f9ae2145c1e6801b19ae4bd400d804319ad00d66ba801b006a335a014c0290a3a0f340118d670036335c01f8477090a35ac809916a807f006c66b804f011500b629b8535090a0e9a014c51d01b60f3400d8cd7007e35d2011c053078e008c68487750dfe1df4395801b19ae00a40648055005900a602c8cbb00661dfc0288d6d0036335c020804f00be00a46a1820b03fe08146a98d351a421ab417b82ae8053006c66b8041009e1dfc019805f03f601446b68059197605343ba87810052327c07185831ad64db46ba402d805a33c2014c0511ada016465d814d004634243bc86e10eea1e0401980571ad600a40738c7f01024e0422f81791ae1015e29b853500ad01663ba86ff00364c6466b405788460e9202ac5390a66015406c80d31a8631fc9dc8257048a072c690405180461db43ce8d090036335c027851d009312ac021c4811ae9008e1e3802280531dfc3be801b19ae0104027853507aa160c0fd805f01ba350c37182191a6a041c69040238efe1bf400d8cd7004632ec916829f1321008e3ba86ff0036335c027802301da045a011c1490efa1cac08980231ada117c6b8802919e2010c63f81871aea02ec64f4043859a14e429980e5277652cc12281cf1a4207540e98583014d00a63ba86ff0036335c02791f8804735d43ba86ff0036335c240801b19ae013c08d401b809e01446b680231a6a006c0a28d650052359c0248cbb008607ec10181ff1aee350c03e80e901c6039c6848c9f18fe14740ba82750e25010e0248cbb005e008c69a804300a235b402785390a6a079c39a83cd0da6036c0688d090312327a024c0291ace006c17c82f3054100a600d8d65028a008c69a80511ada14e429b85350a660f24024820303fe35dc6a183930efa1dd439a878103d209d464f87ef07ae35ac1d3847f1ae9006e6a980231a6a080429c853503ce1cc40288d6d0e6e1e9402b8d77003632ec8de872500b2348496a8029004a14cc00c8075144d016629c8533059e073200dc0511ada354c29c8535004634d410081e70e6e1e9402b8d7701ee05040248d6702260f6c38a801b043a18f49c640498a7214d40118d3503ce1cc43b680511ada14dc299874280470bec17e804905ea008c0a080f70e2a044a011c2f51aa601446b68cbb237a008c3ac87cd00ae35dca7a826b1a41015e29a85330c9e083c1e8857a804732ec6a985330dea1c9401182ef1a4101460288cbb0a7214d402c8d0900ae118422d82ab1ae2354c8de8177017e04341678d2100fe079c0608d3529ea35da03fc1770db21c6c0808d7480af359c02b807f00b234240288cbb1aa602fc04186010c0a11746b8817706020bbc4b08d208107359c05f85390a6a020c29b85330e621db441c40bf8402081c69a8d2105f60bf4024405780fe006402c8d0900a232ec29c85370a6a14cc17a8d651a6a02fc0f387310e661bd43b686eb24b22be41c98cf10016015c0c5934f193d02fe0ff8d4306e235ea03fc05100fd0166028805900ff189c15591bc80b3014465d804f0a7214cc03f8d77017e350c08e877f00a6359c2308059055634840758d53059e0734a929028823b014408e8cba80ff01fc0288cbb0182359c029877f023b1bf408e818519e1047602780f100320422060c5390a6a11841558d53041e020e0f38d3505f60bf40f2407f80a232ec02787310dea1db40298d6708b635c40c28cf101e24f6a02cc3d9017e4b54939821d005206dc0618a652339014e29b85331071014602882a51aa6051c100805280a34af40a385390a6a014436c81e700a734d417e800480a30a941668d53209e013e0278d09026a04f409d812f197635b46a982a519ad013e02c85390a6a14cc0278d6d027204cc09f8cbb19ae354c17a8d3503ce1cc439292bd059a0b8c0ab404f8182335c0988d53025a32ec095804f1a6a0bdc002404f8262354c028804f00b204ac29c85370a6a14cc0f387310e661cd439286eb0e0e014c64f80e1030e35d467880f30d8e047403f8083091231fc6b593830b06091410d88d91a41014e39281311aa604b465d80590a7214cc0298085010233c463f950f20420b340abc1cd1a41014e029934f1ac9030602980590a7214d40c2818919e2359464f8085018234d40f386ef269d030609582f505fa354c09b8005197500c6031801d8062412c4f0801d143e16c4060830502ae0b0c5124157a09627840608305045605a2060c9cd003a287c0ab93b510061ed43e5816d0b2203044d182310b62405c8618adb03c2510c85f8a1c82af05b42c880c1134600744e68a1f144a4ed4a438a1d001e055c961827882db03044d1801d139a412c4f08a1f0b6233040aa94872a76003a0b4c9cd003a287c2d881691981)) (q (ReplayFast.packedGroup 6 0x20c0338022810706140d7812928220bd47ec8125010607c40fa80df10b2003c00c806d257a013404284ff09fa5254505802b0bc60ea41f9408585de0a6a041c2f50252163c38a806d257a0a6c00c804d001e01fe27f84fd1fae282a01dc03b00320c7401d801900fe06bc01a8083021e47a45c6408380760064040c2fd058d00ee03f818501020dcc01d812505fa0b1c03692bd01061a5c0da80a509b1020e03692bd255e1a5a01dc185035e06240148287060a00eca08904b003a3f5c094804d09fe535a040c029031201fc040830505e20bd401a4081806a0624014824c80ff020c0408019005206241b2836d00da4af41ab8f791d260b3c79292af050e01fa041c029030a06241b2836d0102006495e806d20960d6c12280091ef23b247268e93059e03c40678f252416097c703408186da06240d781ab224e0a74040801d07e23eac7268e07084e1f0c9084081a24e06ac14e83f70b5206141b68091292a189c21d8c7102220b940e0802a80ff0bc4182407da946260a03ac17f1c6209bc71b4071a29226a426e899e80db00640224067858a526202fcf8916ee13da02ccf7f0a223e0a02bc98925b213da02ad1492965014e09491610031013e362800080930824022c9d300a6007402280550c22013c4ec862b0092015c7fa828d09b6274404e885280af014c00e8045009e27644e584a509fe54ac4e7405593ae2aac0244045809201147fa4053a0260122022c049202600f42bf89d713a616c400e84ef138e011440686cb24e9011600e804f13b201244f289cb051a2744022908a80a3546400e404f809e49244e986bb003a136c7fa84411391013e92486bb003a013c4e586b9007a1294317947f13ae274c2d882d50aee273a027d37d0093274c0909149138d011682e89c506ba0c1405891b30afe0c944e5835b13ae00d436189d3003a553c2c9404393f2048451d404190b228c201fc35b0001005678f8e8b1ee20054762403b9e723d541388e48806f184c3ff403586f200a41bd403380ce338a016c4c5098e01c2014c37506d20002011c1f709b10086a7e8a4080233b3c74c8f83002a3ca2006c6010e79002e1ee881c800b40d48a6400180023a440028eb3001600047488005262e3aca005c019059a02a2000c01108be3e747d0850d00023b1c0028eb301e6002c2318f8f078e0ffc0c6800c80230044005802309d2003a008c14f001614a4007400180223e747d0850d0002002c00781870a5206b472284631f1e0f1c05d81b91c010046005845f1f320044010800e80230014759800108be3e6409984671f1e2e9c27a8fa100da3914a59802d1c01002e000802900160044a87862708da069c70080051d663e640998f8f08ee061c7d08e45005b032c2888427038d00a60058f8f00223e641e480051d663b1c7d081d90022008e7cc80218a223e82008c00100423b1c00881871c89004622f8f9d00163e3c0108ec707fe0f1c000950f1f4211dc21380bb0f0638047ca80890021008622f816a8017118c23380051fea0082000cef11f4200d4000845f0016006418484d10372452405780b30b36039c8bc401189224fd4008400b803a00cc000c1c9000a01b47cc8eb31de23e84097800f0936077c00084671f1e0f2404540019de23e6400e80051d6604bc020830908da0f4c06d83cd09561e6c3d090e30dfe00ec000800b21564c8c0fd80231c8a052c47f4005805a04a4021800500520074002802d039100a60e48236800b010c0248129005a3bc401b8005117a036c0d080291d2200ce22f852e80531c7437a871b21c6010c024803f005a3bc499a925900163b1c05b818b1c8900160218049028e00b477883bd07b20f541ee8f8f1f2a3e8c019804501b600a4878813b026a3ddc0028e90806f131401b8663055500de31e864b008601240168ef11eee04ec60e8f530c3e010c0248147005a3bc47d084b9006e391470080810d5d00a6107820300510126094818c807f3e8401f818b084e391201fc03f1d223b1c078802d097601242858bbd1de10126094800f008700b477885151f4100fe01f8465005a0aac1bd403f807e00b409481c9001d00fe0168ef11f4200d628785131f3a117c7cc402d9f4200b421381891c8900b601f81851d8e03dc0168f99079a3e84288803508ee062472280d123ee1bac378877321ce1dc49d18f9d08d24ab42338f8f09564dec09f8f951eee0b64142403f805a3e647d08e91027200fc0c48e4501a2109c0c280191d8e0b3407891f70dd61bdc085402980523dda01fc02d006a11dc7cc83cd1f421444748818503663b1a01ac18520f63e840168f990a22003a016c02d0a460c62016c129030a06240168e91005f117c269402d85123b1c0788e45010a3f647d08e0114d2032c00e804d09fa0c6a002c2f90009008e7bb82071e463ddc100820b041e3cdc7a980231f4500a617a8f36804753d414182c1022240ba00dc02f1976008c00d8d70804700a46b6802308b6359a00dc01b19ae03bc0168d0901b6146c99b402f805235b401184631acd00b60148d6d0046359c0168463197500b60118d67005235b422d8d710036335c0168cf101e6013c0b881090dfa1eac0178d750a1a12242728d6b07f20b22017c01b2452335a016c0291ada008c6b383d90036335c2318cbb005e31fc06193bb005a11dc173801911a9) (ReplayFast.packedGroup 6 0xd7493f8082810f0a542e980a102b228ba042c121088e01a6809801c8083029c4d385bf057a279c02082bb00d228f41ae83052a820c7442c8a1314621754042801d147a28c42ea80a7017a13dc9d9850320262812042c0a709fe4ecc15184f680d34a6c5be8a05003a10f48a489f480830214a4d8a3d057a279c05380690baa0102042c085249228f47d5809509ee1ac40434095810a412c4f38fab249228f405386110c5602542c68044812b492451e9541010f284c27f84e90039021626d80f92096279c00e80a7010a032ca16915f060a1d840224085814e1ae431e86b1147a284c27f8085058e0112042c337101a47ec8608fec80c70c74423801106ed00e650a803900ab0af400c403996c6004c0318acf00aa1fec0428c25253600e45eb408584560d742ee86a08073004c00c915f184a140401c4063802602140318038810b004ca168c250a0250f45eb4039803203042708085101a1b2c01c4085984a42ec42c8c1680ab03042708039a2fa3042017cfc106da3bfa010c209004255041754021947a00e4182802114820d4c16680a10b6e212442281d1102e0aec51b81c30a8a17340174039804229041a982cd014216dc42488450ba6205c15d81c30a8a00be14887230fbe04fc1e690c68007276c18180851692184401c8b4d010e000c02a8b3f005e3fd426d867680ab021c0018039169a41b440887cb29b607ac42c8054810f550402a40718a02025202ac01913b500e64ed825300aa4a6c01c40558a1600be00989da802f06ac0d78055005e128c0a48071002e4a6c04384cd22d2284c27b8a051462217451440878d72021c01a407180e20154027407180aa052404380710069021e195828b022501c60a4801106e6196454b405588be01c402a84d280e300bc014846300e21044a53802a80e300bc1b68305003a118c20882bf0c5201c4440904b09a6276c0f189fa80e3005c94d8b42805f00a4017845f14ee01547f9402f805e52cc9b78011032d00be017801908be13444c68011196d00be0d7845f0022058403892a106da00bc06f8055001e118c0a4802900320b94266898b11f229dc1ea80ad1102114443e84e1010d037e0088197005f061c017407185c20062019c03300e1013e019804e807f00cc01f40438066010a06ec03302090366019826081a700cc1be40d180662602067c03302450336019883e819700cc36240c980662f62061c033147d03060198c22817f00cc4d440bb806627a205bc033146902be0198a08815300cc4fc40a7806628ea052c0331085028e0198b36814300cc521409d8066307a04dc03317f502460198ae8811f00cc634408d80662e0a045c03318b50226019835a810f00cc5ca408580662d2a041c03314590206547925706ed01fe4f58121140901ee8a4899e80eb019c27b406b87562a52033c12113ed015e18e8034807b0b1407f80a0807716dc5144033855200648a48057006627d401d857713e100ee019803b00ae27d401e83050c5622ec4cf82950b6a2dac1ae904b13b500f602b803b00662d7c00e9149007a267c1ab85c5290e0a9c0a9809b13e627ac0f089f50ade251c468403da292015c4fa914900ae00cc01d8b5f003a019c02288232166276c4f882b50fe215dc01e85ff061a1e3c07a844d08962592033cb5f2a020d54019803b003a015c4fa812713e1015e311900b1556015c00e803b024200cc0c78a051452279c4688533102252f445d89a680af1b0427695030d2500ee033806b0076015a035c06728fe28f2002c0050025019e154801880af51fc8a48bb928fe19fc8a480fd003245245e380330afe0d5413e8baf063a1c54aa0885903860544001403d856a08bc11494a080674524019857f09ee27dc01dcaab024100ce2bf829f055200f2005c0050c76002c1b98011035206ac30f84b70ce618ec1238032805732f400e400580160dcc00881a90356001490b909303da160a002c1a9035e001400583732a8200641828011005206ac01581bf030e058ca8784cf00da0064326921702be44c417789790d2e09cc70f88db1c2900ae0058373002206ac0df93f502c6057a005c005006a06a4005807b002206ac324808e801706ac066400586ca00441b686a7005611dc0d481ab2a821f643268005212601b40058583028607c401d88d500d63aba01dc0571d3500ae1b28052804704c40d24011825206240148011050e00ec0158075060a0064011818504920db40048f411cb63b3c79480cf265e1bbc1fe402b931e06bc0c28067003206240148011050e003c03f802301020922011c1af030a008c015898f00cf019c007402b804604940d7800f031200a400882870076061400c92bb021e52748f48647005601fa040c36d04cd00ae00c81c3292a13647eb83df07ee0fac01582330102000c041835d0a022d3a041c43d17b5020627f84fd12fe2fbc5fb8b5b18022e5c53985bb0bb215a433e822b0b2a538a03fcfd700fe2b4c27e8ac880ff13fc2808abc804706bc0c4802900220a1c01d818500ea0c1400c91e900460b9408794d9009d008e008818900520a1c01d8075060a00640c281ab237e0db40b7808d203d004604092bd0032008c1b68365007606240c28029001201fc72d8011255e097c12284b11c1901fe00c81af0252003c924818500cf412c03f804c8047061409282fd05ea))) (q (q (ReplayFast.packedGroup 6 0x142c0c68026805b006401240279082001a012d04b000d007ea33937d28e204a4a2d8073003e0d9c2f0400d801a094c053400d804e029c012808f013a13fc2858633001a024402a808d01a20f8c05182bb0546032c7d54025a2be0092015c31d057644a40c682ff0a1600440658016801b029c01684f7004a00ac04e8013001a50b4047400d894a142c18e869d09fe032c00b805703320034017402d813a00940e8808b0056405c8f4808f03c2029c00984ff17f20e6c1d08b75013500ae81c8024804f063405340258032029a00fd1a5004a025c013801f28ca110427b84a30c824df40c588e1087a110432086b30c7e241420c80d9177600dc5d9402796fa00c49be86410d6617a441b937d012e18fc8d2808109460ddc18580271dda1f6c28684f717e2026c316861123e1009e4b180db0a2a117c5788e8d1f3e3d4447b820d079e094c4b7401f832204a40c98027005624ec00f402b832218fca168643257a52742c78248804f190c8aa4001a096000494d8029000e519c41b40019fb6001ca8c8fdb000e000435880ca802f00d400b837e804b2df401840218016001a00fc575000d005e014801f032a005c01083631161007e00b8021003e0dac1b18029004a1c5c0c59513028e2e04013845f00320aec47d8209051e230c47c891718fa0264158887d1bb239dc7148f0b04da04dc10780b8804f05940034021869e0082012c029003e005c1b58027047e00945c080ab0e2e117c4428006804f0494014819309b2166c2d0807703ee09fa010c19b000d007e007801782520d8c00b84d9292a0fdc0af401782520d8c17f8cb522c21924109801f0362128401e8089099e0a9c12e82510ab603ea00ac00b001b003400380150022331200ac017001a001c0d7828f24860f6400a834f004213bc208847527762ae2010c00720ba00aa00ac3d507b201bc0ae8343004e031406b802a801b003400b8019002206bc00a8021131607e2010c01124f2006200ac011003249e40088019002e06bc006898b237a260c17f81f31ff500360d78015001a0d94027401583560cb4016400d86e64922003c04d000e005403c8021002a00348d9830500f2001c0508a3d0b62000c0198044804300845174033844e0172006c00700f228f4090805a800f18cc00a8003000e0c94006803305660aec0229205060a0a9c8d9803b0d86449201dc18f0c32007401d841680670a8c003400d800600cc00a8007008a0c94319804105fe003408a80430ada0c12021c0a70b9e46cca4380af016e140c39c83a10aca0e7c55b4041808a0ad431981e1240a0c148d99487015e060405b40338412001e0198015000e0d4c06a831d006a03e405940078c66000c00383050ada0112019c01d09fe18cc0038305002a01e4065801b00060f8c022401b86a6015a003c01b003a00548d98079031e032c3fc880d0d9600cc0228041290e001a020c03b24ed00ce12c8014803743fc00d4007814e001c061401b802a46cc0c7804300ea01fc10a8276802b005400d91490151006e00a801b014d005601980490006005402485bf0452010483d82d30089005600a80030f4e0c140198477202613a487f93f50c364fbc04a80668037006c0194049934e01ec00dd0130241005603c8a3d0066186c0018079135608a4019850b0cfa29040438305002a136c00d944f0142290430882ed10021ecc23b82eb047a194c251830b03a2500465792bd2131006e0508a410c220bb440087b310061f2c3fd847705d616fc4248845186628dc11e86530fd2024ca2193c30952129c100829907f6505a00ac07913560284520861105da20043d98087060a11dc1758849108a000c33e8015186628dc11e86530b9a024c42b84a9094e08041a28299056a4d1200ac0791356028430882ed10021ecc00182290b7e00cc33e81d124765004022803f011215944cd82b3198203e400d823d0ca605543f3847d0616005495e8eb0806701e423b801d0066012417580cb007e018405080ad148228f4252808705720c140e88c3280c30124019801d00060194030861109ee01a42c9406580f20124065803f0066030c053800703a20212024c01d00f2012405080a713ca20443e5874522160294066864b0066000c04186a300ca011405b91e903a20784182835d0f890126024803300f2000c0308a3d003a1104505822719220acc15140658c6a11ec83c80c70089018617687fb1fa616fc00e863300ca20a44f2804b016a2812024c061000600cc03c80a1014e0334325801d13ca029404186a3009100ce00e8079017e269c4d580330b2501a68a48068815b033c02d4079a2924a6c5be802a807716c401d406989ba27da001c079000601a201bd11f22b600da03cd14913b604844f340038006279a030c6190091000e22391490005001e05b8061000e412c05d40618c26020a003c3310ade01e400e8119000e110405780b1060a1f641ae84a300c101e603c85af010501e619881af015a1f7c4079423295a0a4c18294a700f202bc259906d009902b62b7862b0f6613a4a694095866218ac2d88611012a0b0c18280ad287a280a056c6810ff63f4c836882900a2001a04ac5b10c2223b430887b3287e0c2c3e4944303c20cc417f8129023e0132042c3050c56091404a80bb010a037427789e327d215dc4e2835102b61f7a04ac2950f4e) (ReplayFast.packedGroup 3 0x32a003c2bb22be001a000c34d0001005e01295410003412c000400b8016011c75a84811f6d003ea8c8026801b0c7400b40078546032a000c019000e00043ec84b3013e000a000c019000e00040288019000e003400c8021003d003600c80210a16034a005c39b0d4a49140234005800a0082001c00f0006002c00f4003aa324524825800d2a821ac4129806d09ee032c51e800313ea0074a54899d007e5384182400f805a009c007831d05760af400688590546457c163800709ee032c01584e10036005c17e9149062606643fd88051fa61c64017810300f900be00684e1030605f4035815500e2012c7eb8bd4804f)) (q (ReplayFast.packedGroup 2 0x140048011035206ac17f801b02ce0164001821710e2002c01185111d71000e00980028037000c000836500320d3400a91ad030e004417f81e1277e191c0298005059a00a402c8013113610cc43e800b01922f4c01c84e110ad004e004805f14a60b2c240802280030c0c000836700a6004c285801922be) (ReplayFast.packedGroup 1 0x5c0008019063a000c01481af0022018c01a92790195000e1688019000e0032000c0010006003c0068018800700641a682cd000200548d683650052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28856 : (runProg 6 (evenMask 217) (s28856,get4 s28856 0) p28856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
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
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h40 h64 h78 h79 h91 h96 h106 h109 h111 h114 h120
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s28856 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z978 4),(R (R Z4853 u78 78) u114 114),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u40 Z1937 40),Z5751,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2930 121),(R (R Z6847 u30 30) u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4277,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1161,(R Z5174 u120 120),Z1161,Z1161⟩,⟨Z2196,(R Z5990 u30 30),Z2196,Z2196⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7117 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z436 u105 105),Z4548,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R (R u91 Z1389 91) u95 95),Z5361,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2409,Z6294,Z2409,Z2409⟩,⟨Z3424,(R Z7482 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R Z677 u30 30),Z4706,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u96 Z1658 96),(R Z5581 u120 120),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z6582 u95 95),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,⟨Z3642,(R Z7730 u111 111),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3993 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1015 68),(R Z4886 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u40 Z1982 40),(R Z5813 u120 120),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u121 Z2976 121),(R Z6916 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z250,Z4308,Z250,Z250⟩,⟨(R Z1206 u32 32),Z5205,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R (R Z2241 u105 105) u111 111),(R Z6062 u30 30),(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨(R Z3233 u64 64),(R Z7192 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4610,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5400,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2492,(R Z6361 u30 30),Z2492,Z2492⟩,⟨Z3472,(R (R Z7528 u30 30) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4759 u78 78),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1782,Z5677,Z1782,Z1782⟩,⟨(R u117 Z2744 117),Z6694,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4042 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1069 117),(R Z4902 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u40 Z2038 40),Z5851,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u121 Z3037 121),(R Z6991 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4408 u120 120),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u121 Z1271 121),Z5263,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2278,Z6138,Z2278,Z2278⟩,⟨(R u96 Z3306 96),(R Z7342 u64 64),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨(R u68 Z574 68),Z4661,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1479,Z5523,Z1479,Z1479⟩,⟨Z2576,Z6450,Z2576,Z2576⟩,⟨Z3533,(R (R Z7631 u64 64) u111 111),Z3533,Z3533⟩⟩,⟨⟨Z859,(R Z4782 u78 78),Z859,Z859⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5701,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u53 Z2763 53),(R Z6747 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3780,(R (R Z7847 u64 64) u111 111),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4177,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1123,(R Z5134 u120 120),Z1123,Z1123⟩,⟨(R u106 Z2176 106),Z5867,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3092,Z7042,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z365 68),Z4506,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,(R Z5302 u114 114),Z1326,Z1326⟩,⟨Z2364,Z6218,Z2364,Z2364⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z639 79),(R Z4682 u114 114),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),(R Z5555 u120 120),(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2661,Z6526,Z2661,Z2661⟩,⟨Z3587,(R Z7672 u64 64),Z3587,Z3587⟩⟩,⟨⟨Z917,(R Z4819 u78 78),Z917,Z917⟩,⟨(R u53 Z1874 53),(R Z5734 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2843 117),Z6802,(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3880,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z986 4),(R Z4857 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1957,Z5799,Z1957,Z1957⟩,⟨(R u121 Z2938 121),(R Z6862 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4288,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1177 u95 95),(R (R Z5179 u114 114) u120 120),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2207,Z6014,Z2207,Z2207⟩,⟨Z3196,(R (R Z7128 u30 30) u95 95),Z3196,Z3196⟩⟩,⟨⟨(R Z462 u42 42),Z4593,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5367 u114 114),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R (R Z2427 u15 15) u45 45),(R Z6309 u30 30),(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,⟨Z3430,(R (R Z7487 u64 64) u111 111),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z736 79),(R Z4713 u120 120),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u65 Z1698 65),Z5585,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2717 u120 120),(R Z6618 u111 111),(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3651,(R (R Z7739 u30 30) u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4014 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1032 53),(R (R (R Z4890 u78 78) u114 114) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1988,(R Z5838 u114 114),Z1988,Z1988⟩,⟨Z2999,(R Z6945 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z270,Z4374,Z270,Z270⟩,⟨(R u96 Z1213 96),Z5228,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2252,Z6094,Z2252,Z2252⟩,⟨Z3242,(R Z7214 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4618,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R u96 Z1431 96),(R (R Z5404 u114 114) u120 120),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R (R Z2501 u104 104) u111 111),Z6374,(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,⟨Z3493,(R (R Z7565 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z4766 u78 78),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1797,Z5688,Z1797,Z1797⟩,⟨(R u117 Z2751 117),(R Z6710 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3745,(R Z7792 u95 95),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4047 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1098 u30 30),Z5071,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z2045 40),(R Z5855 u114 114),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7006 u95 95) u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z334,Z4418,Z334,Z334⟩,⟨(R u121 Z1279 121),Z5267,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2285,(R Z6158 u111 111),Z2285,Z2285⟩,⟨Z3321,(R (R Z7369 u64 64) u95 95),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z583 68),Z4665,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1498 u125 125),Z5529,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2585,Z6474,Z2585,Z2585⟩,⟨Z3547,Z7641,Z3547,Z3547⟩⟩,⟨⟨Z885,(R Z4788 u78 78),Z885,Z885⟩,⟨(R u4 Z1833 4),Z5705,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2805 u114 114) u120 120),(R Z6769 u30 30),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩,⟨Z3787,(R Z7851 u64 64),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4206,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1127,(R Z5142 u114 114),Z1127,Z1127⟩,⟨(R u106 Z2181 106),(R Z5871 u120 120),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3097,Z7069,Z3097,Z3097⟩⟩,⟨⟨(R u68 Z377 68),Z4526,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1336,(R Z5308 u120 120),Z1336,Z1336⟩,⟨(R u109 (R u106 Z2375 106) 109),Z6234,(R u109 (R u106 Z2375 106) 109),(R u109 (R u106 Z2375 106) 109)⟩,⟨Z3384,(R Z7448 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z653,(R Z4689 u114 114),Z653,Z653⟩,⟨(R u96 Z1646 96),(R Z5566 u114 114),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2668,(R Z6538 u30 30),Z2668,Z2668⟩,⟨Z3595,(R (R Z7686 u64 64) u111 111),Z3595,Z3595⟩⟩,⟨⟨(R Z943 u27 27),(R Z4824 u78 78),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u117 Z1903 117),(R Z5738 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2847 117),Z6818,(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3884,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z999 68),(R Z4871 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1972 u104 104),(R Z5804 u114 114),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2947 57),Z6886,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4293,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1181 u95 95),(R Z5183 u120 120),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2223,Z6030,Z2223,Z2223⟩,⟨Z3204,(R (R Z7136 u30 30) u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u106 Z476 106),(R Z4597 u114 114),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5371,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u40 Z2459 40),Z6330,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3446,(R Z7502 u30 30),Z3446,Z3446⟩⟩,⟨⟨(R (R (R u79 Z754 79) u95 95) u111 111),(R Z4719 u120 120),(R (R (R u79 Z754 79) u95 95) u111 111),(R (R (R u79 Z754 79) u95 95) u111 111)⟩,⟨Z1735,(R Z5659 u120 120),Z1735,Z1735⟩,⟨(R u53 Z2729 53),Z6638,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3690,(R (R Z7751 u30 30) u111 111),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4023 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z4894 u78 78) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5843 u120 120),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 Z3010 57),(R Z6968 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4393,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1231 u120 120),Z5247,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R Z2268 u42 42),Z6110,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R (R (R Z3261 u95 95) u111 111) u125 125),(R Z7253 u30 30),(R (R (R Z3261 u95 95) u111 111) u125 125),(R (R (R Z3261 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4652 u114 114),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,Z5409,Z1447,Z1447⟩,⟨(R (R Z2505 u104 104) u111 111),(R Z6398 u64 64),(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,⟨Z3500,Z7576,Z3500,Z3500⟩⟩,⟨⟨(R u96 Z804 96),(R Z4772 u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1808,(R Z5693 u114 114),Z1808,Z1808⟩,⟨(R u53 Z2755 53),(R Z6722 u95 95),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3754,(R Z7814 u64 64),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4146,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1104,Z5086,Z1104,Z1104⟩,⟨(R u40 Z2053 40),(R (R Z5859 u114 114) u120 120),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R Z3073 u64 64),(R Z7013 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),(R Z4489 u114 114),(R u40 (R u4 Z341 4) 40),(R u40 (R u4 Z341 4) 40)⟩,⟨(R Z1310 u30 30),Z5283,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),Z6174,(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨Z3351,(R Z7397 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),Z4670,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1530 96),Z5535,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2636,(R Z6490 u64 64),Z2636,Z2636⟩,⟨Z3566,(R (R Z7649 u30 30) u111 111),Z3566,Z3566⟩⟩,⟨⟨Z891,(R Z4794 u78 78),Z891,Z891⟩,⟨(R u4 Z1838 4),(R Z5719 u114 114),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2809 53),Z6782,(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4238 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1135,Z5146,Z1135,Z1135⟩,⟨(R u106 (R Z2185 u105 105) 106),Z5962,(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3101,(R Z7073 u95 95),Z3101,Z3101⟩⟩,⟨⟨(R u1 Z392 1),Z4534,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1369 91),Z5312,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u109 (R u106 Z2380 106) 109),(R Z6253 u30 30),(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3390,(R (R Z7452 u30 30) u64 64),Z3390,Z3390⟩⟩,⟨⟨Z659,(R Z4694 u120 120),Z659,Z659⟩,⟨(R u96 Z1650 96),Z5570,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2672,(R Z6553 u30 30),Z2672,Z2672⟩,⟨Z3613,(R Z7693 u30 30),Z3613,Z3613⟩⟩,⟨⟨(R u91 Z952 91),(R (R Z4843 u78 78) u114 114),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u117 (R u109 Z1911 109) 117),(R Z5743 u120 120),(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R Z2881 u64 64),(R Z6829 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3982 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1008 68),(R Z4875 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1976 u104 104),Z5809,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2953 57),Z6899,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z225,Z4302,Z225,Z225⟩,⟨Z1198,Z5199,Z1198,Z1198⟩,⟨(R (R Z2236 u105 105) u111 111),Z6046,(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨(R Z3208 u125 125),(R (R Z7171 u64 64) u111 111),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R Z515 u15 15),Z4604,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5388,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2467,(R Z6346 u64 64),Z2467,Z2467⟩,⟨Z3456,Z7520,Z3456,Z3456⟩⟩,⟨⟨Z758,Z4726,Z758,Z758⟩,⟨(R Z1761 u114 114),Z5673,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u117 Z2738 117),(R Z6678 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3719,(R (R Z7762 u30 30) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4033 u78 78) u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z4898 u78 78) u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5847 u120 120),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u121 Z3027 121),Z6980,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z304,Z4402,Z304,Z304⟩,⟨(R u57 Z1254 57),Z5255,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2272 106),Z6126,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u96 Z3297 96),(R (R Z7291 u64 64) u111 111),(R u96 Z3297 96),(R u96 Z3297 96)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4657 u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1470 u30 30),(R Z5414 u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6422,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3527,(R (R Z7602 u95 95) u111 111),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4778 u78 78) u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1816,(R Z5697 u114 114),Z1816,Z1816⟩,⟨(R u53 Z2759 53),Z6733,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3763,(R Z7827 u111 111),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4168 u114 114),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,Z5113,Z1115,Z1115⟩,⟨(R u57 Z2099 57),(R Z5863 u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3084,(R Z7033 u64 64),Z3084,Z3084⟩⟩,⟨⟨(R u4 Z351 4),(R Z4498 u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1317,(R Z5294 u120 120),Z1317,Z1317⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R Z6194 u30 30),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨Z3357,(R Z7431 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R (R Z622 u15 15) u45 45),(R Z4674 u114 114),(R (R Z622 u15 15) u45 45),(R (R Z622 u15 15) u45 45)⟩,⟨Z1544,Z5540,Z1544,Z1544⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z3582,Z7662,Z3582,Z3582⟩⟩,⟨⟨(R Z913 u114 114),(R Z4798 u78 78),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u68 Z1859 68),Z5723,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2819 53),(R Z6792 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4252,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1151,(R Z5161 u120 120),Z1151,Z1151⟩,⟨Z2190,Z5978,Z2190,Z2190⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7083,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4540 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1377 91),Z5352,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2388,Z6274,Z2388,Z2388⟩,⟨Z3417,(R Z7467 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z667,Z4699,Z667,Z667⟩,⟨(R u96 (R Z1654 u95 95) 96),(R Z5576 u114 114),(R u96 (R Z1654 u95 95) 96),(R u96 (R Z1654 u95 95) 96)⟩,⟨Z2681,(R Z6562 u30 30),Z2681,Z2681⟩,⟨Z3635,(R (R Z7704 u64 64) u95 95),Z3635,Z3635⟩⟩,⟨⟨Z966,(R Z4847 u78 78),Z966,Z966⟩,⟨Z1924,(R Z5747 u120 120),Z1924,Z1924⟩,⟨(R u57 Z2920 57),(R Z6841 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z980 4),(R Z4854 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u40 Z1939 40),Z5752,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u121 Z2932 121),(R (R Z6853 u95 95) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z180 1),Z4278,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1162,Z5175,Z1162,Z1162⟩,⟨Z2197,Z5998,Z2197,Z2197⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7118 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z440,Z4549,Z440,Z440⟩,⟨(R (R u91 Z1390 91) u95 95),Z5362,(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2418,Z6298,Z2418,Z2418⟩,⟨Z3425,Z7484,Z3425,Z3425⟩⟩,⟨⟨(R Z678 u30 30),Z4707,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1659,(R Z5582 u120 120),Z1659,Z1659⟩,⟨(R (R Z2714 u114 114) u120 120),(R Z6594 u95 95),(R (R Z2714 u114 114) u120 120),(R (R Z2714 u114 114) u120 120)⟩,⟨Z3644,(R (R Z7731 u64 64) u111 111),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4003 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1016 68),(R Z4887 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u40 Z1984 40),Z5814,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6933,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨Z251,Z4309,Z251,Z251⟩,⟨(R Z1207 u32 32),Z5206,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,Z6070,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7193 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u91 Z529 91),Z4612,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5401,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2493,(R Z6362 u30 30),Z2493,Z2493⟩,⟨Z3475,(R (R Z7530 u30 30) u64 64),Z3475,Z3475⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4761 u78 78),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1787,Z5678,Z1787,Z1787⟩,⟨(R u117 Z2745 117),(R Z6698 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3730,(R (R Z7768 u30 30) u64 64),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4043 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1070,(R Z4903 u78 78),Z1070,Z1070⟩,⟨(R u40 Z2040 40),Z5852,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6999 u30 30),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u79 Z322 79),Z4409,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5264 u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u106 Z2280 106),Z6142,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u96 Z3309 96),(R Z7352 u64 64),(R u96 Z3309 96),(R u96 Z3309 96)⟩⟩,⟨⟨(R u68 Z577 68),Z4662,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1495 u95 95) u125 125),Z5525,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨Z2581,(R Z6453 u30 30),Z2581,Z2581⟩,⟨Z3534,(R Z7632 u64 64),Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z4783 u78 78),Z864,Z864⟩,⟨(R u4 Z1827 4),(R Z5702 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),Z6749,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3783,(R Z7848 u64 64),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4181,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1124,Z5135,Z1124,Z1124⟩,⟨(R u106 Z2177 106),Z5868,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3094,(R Z7043 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z366 68),Z4508,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1328,(R Z5303 u120 120),Z1328,Z1328⟩,⟨Z2368,(R Z6222 u111 111),Z2368,Z2368⟩,⟨Z3376,(R Z7443 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u109 (R u79 Z640 79) 109),(R Z4683 u114 114),(R u109 (R u79 Z640 79) 109),(R u109 (R u79 Z640 79) 109)⟩,⟨(R u96 Z1643 96),Z5556,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2665,(R Z6530 u64 64),Z2665,Z2665⟩,⟨Z3589,(R Z7681 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z938 u27 27),(R (R Z4820 u78 78) u114 114),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1883 53),Z5735,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2844 117),(R Z6805 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z987 4),(R Z4858 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1959,Z5800,Z1959,Z1959⟩,⟨(R u121 Z2943 121),(R Z6880 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4289 u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,(R Z5180 u114 114),Z1178,Z1178⟩,⟨Z2210,(R Z6018 u111 111),Z2210,Z2210⟩,⟨Z3197,(R Z7133 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R Z464 u42 42),Z4594,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1394,Z5368,Z1394,Z1394⟩,⟨Z2454,(R Z6310 u30 30),Z2454,Z2454⟩,⟨Z3441,(R Z7488 u64 64),Z3441,Z3441⟩⟩,⟨⟨(R u79 Z742 79),(R Z4714 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1706 u105 105),Z5654,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨(R (R Z2718 u114 114) u120 120),Z6622,(R (R Z2718 u114 114) u120 120),(R (R Z2718 u114 114) u120 120)⟩,⟨Z3675,(R Z7741 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4015 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R (R Z4891 u78 78) u114 114),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,(R (R Z5839 u114 114) u120 120),Z1995,Z1995⟩,⟨(R u57 Z3000 57),(R Z6949 u30 30),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4377,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 Z1216 96),Z5230,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2264 u42 42),(R Z6098 u64 64),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z7237 u64 64),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z546,Z4619,Z546,Z546⟩,⟨(R u96 Z1433 96),(R Z5405 u114 114),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6382,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,⟨Z3495,(R Z7566 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4767 u78 78),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1802,(R Z5689 u120 120),Z1802,Z1802⟩,⟨(R (R u117 Z2752 117) u125 125),Z6716,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,⟨Z3749,(R (R (R Z7795 u64 64) u95 95) u111 111),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4125,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1100 u30 30),Z5079,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 Z2047 40),(R Z5856 u114 114),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z3052,(R Z7007 u95 95),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z335 4),Z4470,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),Z5278,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2287,Z6162,Z2287,Z2287⟩,⟨Z3331,(R Z7391 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z586 68),Z4666,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1499 u95 95) u125 125),Z5530,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2623,Z6478,Z2623,Z2623⟩,⟨Z3548,(R Z7642 u64 64),Z3548,Z3548⟩⟩,⟨⟨Z887,(R Z4790 u78 78),Z887,Z887⟩,⟨(R u4 Z1834 4),Z5706,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,(R Z6778 u64 64),Z2806,Z2806⟩,⟨Z3789,(R (R Z7852 u64 64) u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4226,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1128,Z5143,Z1128,Z1128⟩,⟨(R u106 Z2182 106),Z5872,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3098,Z7070,Z3098,Z3098⟩⟩,⟨⟨(R Z384 u104 104),(R Z4529 u114 114),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1337,(R Z5309 u120 120),Z1337,Z1337⟩,⟨(R u109 Z2376 109),Z6238,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3385,(R Z7449 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z654,(R Z4690 u114 114),Z654,Z654⟩,⟨(R u96 Z1647 96),Z5567,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2669,(R Z6541 u30 30),Z2669,Z2669⟩,⟨Z3596,(R Z7687 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u91 Z945 91),(R Z4838 u78 78),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 (R u109 Z1905 109) 117),(R (R Z5739 u114 114) u120 120),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2848 117),(R Z6819 u30 30),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1002 68),(R (R Z4872 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1973 u104 104),(R Z5806 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2948 57),Z6888,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4297 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,(R Z5187 u120 120),Z1182,Z1182⟩,⟨Z2224,Z6034,Z2224,Z2224⟩,⟨(R Z3205 u125 125),(R (R Z7144 u64 64) u95 95),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4598 u114 114),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5372,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2461,Z6334,Z2461,Z2461⟩,⟨Z3451,Z7510,Z3451,Z3451⟩⟩,⟨⟨(R (R (R u79 Z755 79) u95 95) u111 111),(R Z4720 u120 120),(R (R (R u79 Z755 79) u95 95) u111 111),(R (R (R u79 Z755 79) u95 95) u111 111)⟩,⟨(R Z1736 u42 42),Z5660,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2735 53),(R Z6642 u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3691,(R Z7752 u30 30),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4024 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1056 117),(R Z4895 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2025 u104 104) u111 111),Z5844,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u57 Z3011 57),Z6969,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z281,Z4394,Z281,Z281⟩,⟨Z1235,Z5249,Z1235,Z1235⟩,⟨(R u106 Z2269 106),Z6114,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R Z7256 u30 30) u64 64),(R (R (R Z3263 u95 95) u111 111) u125 125),(R (R (R Z3263 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z555 4),Z4653,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1458,Z5410,Z1458,Z1458⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3501,(R Z7577 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),(R Z4773 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1813,(R (R Z5694 u114 114) u120 120),Z1813,Z1813⟩,⟨(R u53 Z2756 53),Z6724,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3756,(R Z7817 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4154,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,Z5087,Z1110,Z1110⟩,⟨(R u40 Z2055 40),(R Z5860 u114 114),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R Z3074 u64 64),(R Z7015 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4490 u114 114),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1311 u30 30),Z5284,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),Z6178,(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨Z3352,Z7399,Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),Z4671,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1537 96),Z5537,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2639,(R Z6493 u30 30),Z2639,Z2639⟩,⟨Z3568,(R (R Z7651 u30 30) u64 64),Z3568,Z3568⟩⟩,⟨⟨Z895,(R (R Z4795 u78 78) u120 120),Z895,Z895⟩,⟨(R u68 Z1848 68),Z5720,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2810 53),(R Z6783 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4242,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1137,Z5147,Z1137,Z1137⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5966,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3102,Z7078,Z3102,Z3102⟩⟩,⟨⟨(R u1 Z398 1),(R Z4537 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1370 91),Z5331,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u109 Z2382 109),(R Z6254 u30 30),(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3412,(R (R Z7460 u64 64) u95 95),Z3412,Z3412⟩⟩,⟨⟨Z661,(R Z4696 u120 120),Z661,Z661⟩,⟨(R u96 Z1651 96),Z5571,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2673,(R Z6554 u30 30),Z2673,Z2673⟩,⟨Z3620,(R (R Z7694 u30 30) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u91 Z954 91),(R Z4844 u78 78),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u117 Z1913 117),Z5744,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2914 57),Z6835,(R u57 Z2914 57),(R u57 Z2914 57)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3984 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1010 68),(R (R Z4883 u78 78) u114 114),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,Z5810,Z1977,Z1977⟩,⟨(R u57 Z2955 57),(R Z6900 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z228,Z4303,Z228,Z228⟩,⟨(R Z1203 u32 32),Z5201,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R Z2237 u105 105) u111 111),Z6054,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R Z3209 u125 125),(R Z7172 u64 64),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4605 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R Z1420 u32 32),Z5389,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u40 Z2469 40),Z6350,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3469,(R (R Z7522 u30 30) u95 95),Z3469,Z3469⟩⟩,⟨⟨Z771,Z4730,Z771,Z771⟩,⟨Z1765,(R Z5674 u114 114),Z1765,Z1765⟩,⟨(R u117 Z2740 117),Z6682,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3725,(R (R Z7763 u30 30) u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4039 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z4899 u78 78) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2029 u111 111),(R Z5848 u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z3028 121),(R Z6981 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z306 u15 15),Z4404,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5256,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2274,(R Z6129 u30 30),Z2274,Z2274⟩,⟨(R u96 Z3300 96),(R Z7292 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4658 u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1471 u30 30),Z5415,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3528,(R (R Z7604 u64 64) u95 95),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z849 65),(R Z4779 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,(R Z5698 u120 120),Z1817,Z1817⟩,⟨(R u53 Z2760 53),Z6734,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3775,(R (R Z7831 u64 64) u111 111),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4169,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1116,Z5129,Z1116,Z1116⟩,⟨(R u106 Z2173 106),(R Z5864 u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3086,(R (R Z7035 u64 64) u111 111),Z3086,Z3086⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z4501,(R u40 (R u4 Z352 4) 40),(R u40 (R u4 Z352 4) 40)⟩,⟨Z1320,Z5295,Z1320,Z1320⟩,⟨Z2348,Z6202,Z2348,Z2348⟩,⟨Z3359,(R Z7433 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R Z623 u15 15) u45 45),(R Z4676 u114 114),(R (R Z623 u15 15) u45 45),(R (R Z623 u15 15) u45 45)⟩,⟨(R Z1551 u78 78),Z5541,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3583,Z7665,Z3583,Z3583⟩⟩,⟨⟨(R Z914 u114 114),(R Z4814 u78 78),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u68 Z1860 68),Z5724,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2820 53),Z6794,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4257,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1152,Z5162,Z1152,Z1152⟩,⟨Z2191,Z5982,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7098 u95 95),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4542,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 Z1381 91),Z5356,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2391 106),Z6278,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3418,(R Z7471 u111 111),Z3418,Z3418⟩⟩,⟨⟨Z670,Z4701,Z670,Z670⟩,⟨(R u96 (R Z1655 u95 95) 96),(R Z5577 u120 120),(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨Z2690,(R (R Z6565 u30 30) u64 64),Z2690,Z2690⟩,⟨Z3637,(R Z7711 u64 64),Z3637,Z3637⟩⟩,⟨⟨Z970,(R Z4848 u78 78),Z970,Z970⟩,⟨(R u40 Z1926 40),(R Z5748 u120 120),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u57 Z2922 57),(R Z6844 u30 30),(R u57 Z2922 57),(R u57 Z2922 57)⟩,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3878,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R (R Z4855 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1942,Z5797,Z1942,Z1942⟩,⟨(R u121 Z2934 121),(R Z6854 u95 95),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4285,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,Z5177,Z1174,Z1174⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R (R Z3182 u30 30) u64 64),Z7126,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z452,Z4550,Z452,Z452⟩,⟨(R u91 Z1391 91),Z5364,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6302,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3427,(R Z7485 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u79 Z732 79),(R Z4710 u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u1 Z1663 1),(R Z5583 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2715 u114 114) u120 120),Z6602,(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,⟨Z3645,(R Z7732 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4006 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z4888 u78 78),Z1023,Z1023⟩,⟨(R u40 Z1985 40),Z5815,(R u40 Z1985 40),(R u40 Z1985 40)⟩,⟨(R u121 Z2979 121),Z6935,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z257,Z4310,Z257,Z257⟩,⟨(R Z1208 u32 32),Z5207,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2248,Z6074,Z2248,Z2248⟩,⟨(R Z3235 u64 64),Z7198,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4614,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5402,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2496,(R Z6366 u95 95),Z2496,Z2496⟩,⟨Z3489,(R (R Z7538 u64 64) u95 95),Z3489,Z3489⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4762 u78 78) u114 114),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1788,Z5679,Z1788,Z1788⟩,⟨(R u117 Z2747 117),(R Z6702 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R (R Z7773 u95 95) u111 111),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4045 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1076,Z5064,Z1076,Z1076⟩,⟨(R u40 Z2041 40),(R (R Z5853 u114 114) u120 120),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z3039 121),(R (R Z7000 u30 30) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z327 79),Z4413,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5265,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2282 106),Z6150,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3311 u120 120),(R Z7358 u30 30),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u68 Z580 68),Z4663,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1496 u95 95) u125 125),Z5527,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨Z2582,(R Z6454 u30 30),Z2582,Z2582⟩,⟨Z3540,(R Z7633 u30 30),Z3540,Z3540⟩⟩,⟨⟨Z879,(R Z4785 u78 78),Z879,Z879⟩,⟨(R u4 Z1828 4),(R Z5703 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2788 117),(R Z6754 u30 30),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3784,(R Z7849 u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4182,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1125,Z5136,Z1125,Z1125⟩,⟨(R u106 Z2178 106),(R Z5869 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3095,(R Z7058 u30 30),Z3095,Z3095⟩⟩,⟨⟨(R u68 Z371 68),Z4510,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,Z5306,Z1331,Z1331⟩,⟨(R (R Z2370 u42 42) u45 45),Z6226,(R (R Z2370 u42 42) u45 45),(R (R Z2370 u42 42) u45 45)⟩,⟨Z3380,(R (R Z7444 u30 30) u95 95),Z3380,Z3380⟩⟩,⟨⟨(R u109 (R u79 Z641 79) 109),(R Z4685 u114 114),(R u109 (R u79 Z641 79) 109),(R u109 (R u79 Z641 79) 109)⟩,⟨(R u96 Z1644 96),Z5557,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2666,(R (R Z6533 u30 30) u95 95),Z2666,Z2666⟩,⟨Z3591,(R Z7684 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z940,(R Z4821 u78 78),Z940,Z940⟩,⟨(R u53 Z1887 53),Z5736,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2845 117),(R Z6808 u30 30),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),(R Z4869 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1968,Z5801,Z1968,Z1968⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R Z6882 u64 64) u111 111),(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4290 u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1179 u95 95),(R Z5181 u114 114),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2214,Z6022,Z2214,Z2214⟩,⟨Z3198,(R (R Z7134 u30 30) u111 111),Z3198,Z3198⟩⟩,⟨⟨(R Z466 u42 42),Z4595,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1409,(R Z5369 u120 120),Z1409,Z1409⟩,⟨(R u40 Z2456 40),Z6318,(R u40 Z2456 40),(R u40 Z2456 40)⟩,⟨Z3443,Z7499,Z3443,Z3443⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4717 u120 120),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1712,Z5656,Z1712,Z1712⟩,⟨(R u53 Z2721 53),(R Z6626 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R Z7744 u30 30),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4016 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4892 u78 78) u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2016,(R Z5840 u114 114),Z2016,Z2016⟩,⟨(R u57 Z3001 57),Z6957,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4385,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u96 Z1219 96),(R Z5231 u120 120),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2266 u42 42),Z6102,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R (R Z3259 u95 95) u125 125),(R Z7238 u30 30),(R (R Z3259 u95 95) u125 125),(R (R Z3259 u95 95) u125 125)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4649 u114 114),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1438 96),(R Z5407 u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2503 u111 111),Z6386,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3496,Z7567,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z793 79),(R Z4768 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1803,Z5690,Z1803,Z1803⟩,⟨Z2753,Z6718,Z2753,Z2753⟩,⟨Z3750,(R (R Z7796 u64 64) u95 95),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4133,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1101 u30 30),(R Z5082 u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u40 Z2050 40),(R (R Z5857 u114 114) u120 120),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3066,(R (R Z7008 u64 64) u95 95),Z3066,Z3066⟩⟩,⟨⟨(R u4 Z339 4),Z4478,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1288,(R Z5281 u120 120),Z1288,Z1288⟩,⟨Z2293,(R Z6166 u64 64),Z2293,Z2293⟩,⟨Z3337,(R Z7394 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z587 68),Z4668,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1527 96),Z5531,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2634,(R Z6482 u111 111),Z2634,Z2634⟩,⟨Z3550,(R (R Z7643 u30 30) u95 95),Z3550,Z3550⟩⟩,⟨⟨Z888,(R Z4792 u78 78),Z888,Z888⟩,⟨(R u40 (R u4 Z1836 4) 40),Z5707,(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u53 Z2807 53),Z6779,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4228,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1129,(R Z5144 u120 120),Z1129,Z1129⟩,⟨(R u106 (R Z2183 u105 105) 106),Z5954,(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3099,Z7071,Z3099,Z3099⟩⟩,⟨⟨Z387,(R Z4530 u114 114),Z387,Z387⟩,⟨Z1338,Z5310,Z1338,Z1338⟩,⟨(R u109 Z2377 109),Z6242,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3386,(R (R Z7450 u30 30) u111 111),Z3386,Z3386⟩⟩,⟨⟨Z656,(R Z4692 u114 114),Z656,Z656⟩,⟨(R u96 Z1648 96),(R Z5568 u120 120),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2670,(R Z6549 u30 30),Z2670,Z2670⟩,⟨Z3606,(R (R Z7688 u30 30) u95 95),Z3606,Z3606⟩⟩,⟨⟨(R u91 Z948 91),(R Z4840 u78 78),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1907 117),(R Z5741 u114 114),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2857 u120 120),Z6825,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3950 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z1004 68),(R Z4873 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1974 u104 104),(R Z5807 u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2950 57),(R Z6891 u30 30),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4298 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,(R Z5189 u120 120),Z1186,Z1186⟩,⟨Z2225,Z6038,Z2225,Z2225⟩,⟨(R Z3206 u125 125),(R Z7151 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨Z493,(R Z4600 u114 114),Z493,Z493⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z5386 u120 120),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R u40 Z2463 40),(R Z6338 u111 111),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3454,(R Z7511 u64 64),Z3454,Z3454⟩⟩,⟨⟨(R (R (R u79 Z756 79) u95 95) u111 111),Z4721,(R (R (R u79 Z756 79) u95 95) u111 111),(R (R (R u79 Z756 79) u95 95) u111 111)⟩,⟨(R u106 Z1743 106),Z5661,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2736 53),Z6646,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3692,(R (R Z7753 u30 30) u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4025 u78 78) u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1058 117),(R Z4896 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2026 u104 104),Z5845,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 Z3013 57),(R Z6970 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4396,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),Z5251,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2270 106),Z6118,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3293,(R Z7277 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u4 Z557 4),Z4654,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1461,(R Z5412 u120 120),Z1461,Z1461⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6409 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3505,Z7586,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z840 65),(R Z4775 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,(R Z5695 u114 114),Z1814,Z1814⟩,⟨(R u53 Z2757 53),(R Z6728 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3757,(R Z7824 u111 111),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4165 u114 114),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,Z5106,Z1113,Z1113⟩,⟨(R u40 Z2056 40),(R Z5861 u114 114),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨(R Z3075 u64 64),(R Z7021 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z346 4),Z4493,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1313 u30 30),(R Z5292 u114 114),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z6190,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨Z3353,Z7423,Z3353,Z3353⟩⟩,⟨⟨Z599,Z4672,Z599,Z599⟩,⟨(R u96 Z1539 96),(R Z5538 u120 120),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2645,(R Z6494 u30 30),Z2645,Z2645⟩,⟨Z3570,(R (R Z7657 u95 95) u111 111),Z3570,Z3570⟩⟩,⟨⟨Z901,(R Z4796 u78 78),Z901,Z901⟩,⟨(R u68 Z1853 68),(R Z5721 u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),Z6789,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4246,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z5158,Z1146,Z1146⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5970,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3103,Z7080,Z3103,Z3103⟩⟩,⟨⟨(R u1 Z405 1),(R Z4538 u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 Z1375 91),(R Z5336 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2385 106),Z6262,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3413,Z7461,Z3413,Z3413⟩⟩,⟨⟨Z663,Z4697,Z663,Z663⟩,⟨(R u96 Z1652 96),(R Z5572 u114 114),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2675,(R (R Z6557 u30 30) u111 111),Z2675,Z2675⟩,⟨Z3632,(R Z7695 u30 30),Z3632,Z3632⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z4845 u78 78) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5745,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u57 Z2917 57),(R Z6838 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3985 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1012 68),(R Z4884 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u40 Z1978 40),(R Z5811 u120 120),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u121 Z2973 121),Z6902,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z248,Z4305,Z248,Z248⟩,⟨(R Z1204 u32 32),(R Z5202 u114 114),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R (R Z2238 u105 105) u111 111),Z6058,(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3211,Z7189,Z3211,Z3211⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4606 u120 120),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5397 u114 114),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u40 Z2472 40),Z6354,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3470,(R Z7523 u30 30),Z3470,Z3470⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4751 u78 78),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1771,Z5675,Z1771,Z1771⟩,⟨(R u117 Z2741 117),(R Z6686 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3726,(R (R Z7765 u30 30) u64 64),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z88,(R Z4040 u78 78),Z88,Z88⟩,⟨(R u117 Z1065 117),(R (R Z4900 u78 78) u120 120),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u40 Z2032 40),(R Z5849 u120 120),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6982 u30 30),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4405 u120 120),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R u121 Z1268 121),Z5259,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2275,(R Z6130 u30 30),Z2275,Z2275⟩,⟨Z3302,(R Z7297 u30 30),Z3302,Z3302⟩⟩,⟨⟨(R u4 Z564 4),(R Z4659 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1472 u30 30),Z5417,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6442,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3530,(R Z7615 u111 111),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4780 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5699,Z1818,Z1818⟩,⟨(R u53 Z2761 53),(R Z6738 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3776,(R Z7832 u64 64),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4174 u120 120),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1117,Z5131,Z1117,Z1117⟩,⟨(R u106 Z2174 106),(R Z5865 u120 120),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3088,(R Z7036 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z4502,(R u40 (R u4 Z353 4) 40),(R u40 (R u4 Z353 4) 40)⟩,⟨Z1322,Z5296,Z1322,Z1322⟩,⟨Z2362,Z6206,Z2362,Z2362⟩,⟨Z3372,(R Z7434 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4678 u114 114) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1568,Z5552,Z1568,Z1568⟩,⟨Z2659,Z6514,Z2659,Z2659⟩,⟨Z3585,(R Z7666 u64 64),Z3585,Z3585⟩⟩,⟨⟨(R Z915 u114 114),(R Z4815 u78 78),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u68 Z1864 68),(R Z5732 u114 114),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2821 53),(R Z6796 u30 30),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4265,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1154,Z5164,Z1154,Z1154⟩,⟨Z2193,Z5986,Z2193,Z2193⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7107,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4545,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1387 91),(R Z5357 u114 114),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,Z6286,Z2406,Z2406⟩,⟨Z3420,Z7472,Z3420,Z3420⟩⟩,⟨⟨(R Z675 u30 30),Z4702,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u96 (R Z1656 u95 95) 96),Z5579,(R u96 (R Z1656 u95 95) 96),(R u96 (R Z1656 u95 95) 96)⟩,⟨Z2700,(R (R Z6566 u30 30) u64 64),Z2700,Z2700⟩,⟨Z3639,(R Z7715 u111 111),Z3639,Z3639⟩⟩,⟨⟨(R u4 Z973 4),(R Z4850 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1931,(R Z5749 u120 120),Z1931,Z1931⟩,⟨(R u57 Z2927 57),(R (R Z6845 u30 30) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3879,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z4856 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1949,(R Z5798 u120 120),Z1949,Z1949⟩,⟨(R u121 Z2936 121),(R (R Z6855 u64 64) u95 95),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4286,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1176 u95 95),(R Z5178 u114 114),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2200,Z6010,Z2200,Z2200⟩,⟨(R Z3183 u30 30),(R Z7127 u64 64),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z461,Z4551,Z461,Z461⟩,⟨(R (R u91 Z1392 91) u95 95),Z5366,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R (R Z2425 u15 15) u45 45),Z6306,(R (R Z2425 u15 15) u45 45),(R (R Z2425 u15 15) u45 45)⟩,⟨Z3428,(R Z7486 u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z733 79),(R Z4712 u120 120),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1689 65),Z5584,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2716 u114 114),Z6610,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3647,(R (R Z7733 u30 30) u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4013 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 Z1027 53),(R (R Z4889 u78 78) u114 114),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u40 Z1986 40),Z5816,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6944,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z264,Z4373,Z264,Z264⟩,⟨(R u96 Z1210 96),Z5226,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2250,Z6082,Z2250,Z2250⟩,⟨Z3237,Z7200,Z3237,Z3237⟩⟩,⟨⟨(R u79 Z532 79),Z4617,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1429 91),(R Z5403 u114 114),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2499,Z6370,Z2499,Z2499⟩,⟨Z3491,(R Z7563 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4764 u78 78) u120 120),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1789,(R Z5687 u114 114),Z1789,Z1789⟩,⟨(R u117 Z2748 117),(R (R Z6706 u64 64) u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3742,(R (R Z7779 u95 95) u111 111),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R Z5067 u114 114),Z1088,Z1088⟩,⟨(R u40 Z2044 40),(R Z5854 u114 114),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7001 u95 95),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z330,Z4414,Z330,Z330⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5266,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2284 106),Z6154,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3319,(R (R Z7361 u30 30) u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z581 68),Z4664,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z5528 u120 120),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨Z2583,Z6462,Z2583,Z2583⟩,⟨Z3545,(R Z7640 u111 111),Z3545,Z3545⟩⟩,⟨⟨Z882,(R Z4787 u78 78),Z882,Z882⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5704 u120 120),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2789 117),Z6765,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3786,(R (R Z7850 u64 64) u111 111),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4186,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1126,Z5141,Z1126,Z1126⟩,⟨(R u106 Z2180 106),(R Z5870 u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3096,(R Z7067 u64 64),Z3096,Z3096⟩⟩,⟨⟨(R u68 Z372 68),Z4518,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R Z5307 u120 120),Z1335,Z1335⟩,⟨(R Z2372 u45 45),(R Z6230 u64 64),(R Z2372 u45 45),(R Z2372 u45 45)⟩,⟨Z3382,(R Z7445 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R u109 Z645 109),(R Z4686 u114 114),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u96 Z1645 96),Z5558,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2667,(R Z6537 u30 30),Z2667,Z2667⟩,⟨Z3594,(R Z7685 u111 111),Z3594,Z3594⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z4822 u78 78) u120 120),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 Z1900 117),Z5737,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2846 117),(R Z6809 u95 95),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),(R (R Z4870 u78 78) u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1971 u104 104),(R (R Z5803 u114 114) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2946,(R Z6883 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z212 65),(R Z4291 u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1180 u95 95),(R Z5182 u114 114),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2215,(R Z6026 u64 64),Z2215,Z2215⟩,⟨Z3200,(R Z7135 u30 30),Z3200,Z3200⟩⟩,⟨⟨(R u106 Z470 106),Z4596,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1410,Z5370,Z1410,Z1410⟩,⟨Z2458,Z6322,Z2458,Z2458⟩,⟨Z3445,Z7501,Z3445,Z3445⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R Z4718 u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨(R Z1734 u42 42),(R Z5657 u114 114),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),Z6634,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,(R (R Z7747 u30 30) u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4021 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4893 u78 78) u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2022,(R Z5842 u114 114),Z2022,Z2022⟩,⟨(R u57 Z3002 57),(R Z6958 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4386,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 Z1222 96),Z5233,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2267,Z6106,Z2267,Z2267⟩,⟨(R (R (R Z3260 u95 95) u111 111) u125 125),(R Z7247 u64 64),(R (R (R Z3260 u95 95) u111 111) u125 125),(R (R (R Z3260 u95 95) u111 111) u125 125)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4650 u114 114),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1439 96),(R Z5408 u120 120),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2504 u104 104) u111 111),Z6394,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,⟨Z3498,(R Z7575 u111 111),Z3498,Z3498⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4770 u78 78),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1805,Z5692,Z1805,Z1805⟩,⟨(R u53 Z2754 53),(R Z6721 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3753,(R Z7800 u111 111),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4141,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1103,Z5085,Z1103,Z1103⟩,⟨(R u40 Z2052 40),(R (R Z5858 u114 114) u120 120),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3072,Z7009,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z340 4),Z4486,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1302,Z5282,Z1302,Z1302⟩,⟨(R u109 Z2330 109),Z6170,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3341,(R (R Z7396 u64 64) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),Z4669,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1528 96),Z5533,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2635,Z6486,Z2635,Z2635⟩,⟨Z3563,(R Z7644 u30 30),Z3563,Z3563⟩⟩,⟨⟨Z889,(R (R Z4793 u78 78) u114 114),Z889,Z889⟩,⟨(R u40 (R u4 Z1837 4) 40),Z5718,(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u53 Z2808 53),Z6781,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4234,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1134,Z5145,Z1134,Z1134⟩,⟨(R u106 (R Z2184 u105 105) 106),Z5958,(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3100,(R Z7072 u30 30),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z389 1),Z4533,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1340,Z5311,Z1340,Z1340⟩,⟨(R u109 (R u106 Z2379 106) 109),Z6250,(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨Z3388,(R Z7451 u30 30),Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4693 u120 120),Z657,Z657⟩,⟨(R u96 Z1649 96),Z5569,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2671,(R Z6550 u30 30),Z2671,Z2671⟩,⟨Z3610,(R Z7689 u30 30),Z3610,Z3610⟩⟩,⟨⟨Z950,(R Z4842 u78 78),Z950,Z950⟩,⟨(R u117 Z1909 117),(R Z5742 u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u40 Z2878 40),(R Z6828 u64 64),(R u40 Z2878 40),(R u40 Z2878 40)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3954,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1006 68),(R Z4874 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1975,Z5808,Z1975,Z1975⟩,⟨(R u57 Z2951 57),(R Z6892 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4301,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1195,Z5192,Z1195,Z1195⟩,⟨Z2235,Z6042,Z2235,Z2235⟩,⟨(R Z3207 u125 125),(R Z7169 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4602,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1418 u27 27),Z5387,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u40 Z2465 40),Z6342,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3455,(R Z7512 u30 30),Z3455,Z3455⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z4722,(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R u106 Z1749 106),Z5662,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u117 Z2737 117),(R Z6650 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3696,(R (R Z7760 u30 30) u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4029 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1059 117),(R Z4897 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R Z2027 u104 104) u111 111),Z5846,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u121 Z3026 121),(R Z6979 u111 111),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4397 u114 114),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u57 Z1253 57),Z5253,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u106 Z2271 106),Z6122,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u96 Z3294 96),(R Z7286 u64 64),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨(R u4 Z560 4),Z4655,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1469 u30 30),(R Z5413 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6418,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3506,(R (R Z7596 u30 30) u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z843 65),(R Z4777 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R Z5696 u114 114),Z1815,Z1815⟩,⟨(R u53 Z2758 53),(R Z6730 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3762,(R Z7826 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4166 u114 114),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R Z5109 u114 114),Z1114,Z1114⟩,⟨(R u57 Z2097 57),(R Z5862 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3076,(R Z7030 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z4494,(R u40 (R u4 Z347 4) 40),(R u40 (R u4 Z347 4) 40)⟩,⟨Z1315,Z5293,Z1315,Z1315⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6193 u30 30),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3355,(R Z7424 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),(R Z4673 u114 114),(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R u96 Z1541 96),Z5539,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2646,(R Z6498 u95 95),Z2646,Z2646⟩,⟨Z3581,(R (R Z7659 u64 64) u95 95),Z3581,Z3581⟩⟩,⟨⟨Z911,(R Z4797 u78 78),Z911,Z911⟩,⟨(R u68 Z1854 68),Z5722,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),Z6791,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4250,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1150,(R Z5159 u114 114),Z1150,Z1150⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3104,(R Z7081 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u65 Z415 65),(R Z4539 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1376 91),Z5338,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2386 106),Z6266,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3415,Z7466,Z3415,Z3415⟩⟩,⟨⟨Z665,Z4698,Z665,Z665⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z5573 u114 114) u120 120),(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2677,(R Z6561 u30 30),Z2677,Z2677⟩,⟨Z3633,(R (R Z7696 u30 30) u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u91 Z961 91),(R Z4846 u78 78),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5746,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u57 Z2918 57),(R (R Z6839 u30 30) u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3987 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1013 68),(R (R Z4885 u78 78) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u40 Z1979 40),(R Z5812 u120 120),(R u40 Z1979 40),(R u40 Z1979 40)⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z6907 u30 30),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z249,Z4306,Z249,Z249⟩,⟨Z1205,(R Z5204 u120 120),Z1205,Z1205⟩,⟨(R Z2239 u105 105),(R Z6061 u30 30),(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R Z3232 u64 64),Z7191,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4607 u120 120),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1424 91),(R Z5399 u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2477 u64 64),Z6358,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,(R Z7527 u30 30),Z3471,Z3471⟩⟩,⟨⟨(R Z780 u15 15),(R Z4756 u78 78),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1773,(R Z5676 u120 120),Z1773,Z1773⟩,⟨(R u117 Z2742 117),(R Z6690 u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,(R (R Z7766 u30 30) u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4041 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1067 117),(R Z4901 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z2033 40),Z5850,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u121 Z3036 121),Z6990,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4406 u120 120),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u121 Z1270 121),Z5261,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2276,(R Z6134 u95 95),Z2276,Z2276⟩,⟨(R u96 Z3303 96),(R Z7306 u64 64),(R u96 Z3303 96),(R u96 Z3303 96)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4660 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z5521,Z1473,Z1473⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6446 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3531,(R Z7626 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z854 65),(R Z4781 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1822 4),Z5700,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2762 53),Z6740,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3778,(R Z7846 u111 111),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4175 u120 120),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1119,(R Z5132 u114 114),Z1119,Z1119⟩,⟨(R u106 Z2175 106),Z5866,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3090,Z7038,Z3090,Z3090⟩⟩,⟨⟨(R u68 Z361 68),Z4505,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,Z5297,Z1325,Z1325⟩,⟨Z2363,Z6214,Z2363,Z2363⟩,⟨Z3373,Z7440,Z3373,Z3373⟩⟩,⟨⟨(R u109 (R u79 Z638 79) 109),(R Z4681 u114 114),(R u109 (R u79 Z638 79) 109),(R u109 (R u79 Z638 79) 109)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5554,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2660,Z6518,Z2660,Z2660⟩,⟨Z3586,(R Z7670 u111 111),Z3586,Z3586⟩⟩,⟨⟨(R Z916 u114 114),(R Z4817 u78 78),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1871,Z5733,Z1871,Z1871⟩,⟨(R u53 Z2822 53),Z6801,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3828⟩⟩,⟨⟨⟨Z175,Z4270,Z175,Z175⟩,⟨Z1158,(R Z5172 u114 114),Z1158,Z1158⟩,⟨Z2194,(R Z5989 u30 30),Z2194,Z2194⟩,⟨Z3158,(R Z7108 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z430 65),Z4546,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z5359 u120 120),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2407,(R Z6290 u64 64),Z2407,Z2407⟩,⟨Z3422,(R Z7480 u111 111),Z3422,Z3422⟩⟩,⟨⟨(R Z676 u30 30),Z4705,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u96 (R Z1657 u95 95) 96),Z5580,(R u96 (R Z1657 u95 95) 96),(R u96 (R Z1657 u95 95) 96)⟩,⟨Z2701,(R Z6570 u95 95),Z2701,Z2701⟩,⟨Z3641,(R Z7726 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u4 Z976 4),(R Z4852 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u40 Z1935 40),Z5750,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u57 Z2929 57),(R Z6846 u30 30),(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28856 ok28856)
