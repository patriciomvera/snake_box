import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29410 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 90117) (lf 90117)) (node (lf 87650737709102135901454371) (lf 12080021550) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 35738356260921) (lf 1022408384944848918) (lf 35738356260921) (lf 35738356260921)) (node (lf 811075) (lf 792721501521838112) (lf 811075) (lf 811075))) (node (node (lf 1155085) (lf 3211609) (lf 1155085) (lf 1155085)) (node (lf 11611234443) (lf 7896044233139708969014) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 846773493613166640) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 7969840217733447778360) (lf 1958059) (lf 1958059))) (node (node (lf 14295670937) (lf 126452897726469) (lf 14295670937) (lf 14295670937)) (node (lf 12550824083) (lf 15301640256) (lf 12550824083) (lf 12550824083)) (node (lf 8781587041621250719886) (lf 1044959922079203408) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121131109)) (node (node (lf 12684845197) (lf 8412535039611866890270) (lf 12684845197) (lf 12684845197)) (node (lf 94905178115550791936065562) (lf 14630649946) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691760790363645214744) (lf 8191210130727875624974) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 8523751489))) (node (node (node (lf 1597587) (lf 3227961) (lf 1597587) (lf 1597587)) (node (lf 125905692565667) (lf 139646432968750) (lf 125905692565667) (lf 125905692565667)) (node (lf 35737953509409) (lf 846761398985261082) (lf 35737953509409) (lf 35737953509409)) (node (lf 1062977070778040484) (lf 7674737335355692335136) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 81605370723237347941498886) (lf 3375461) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 95119232770189) (lf 125356540198966) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198019) (lf 1022424879901212728) (lf 13893198019) (lf 13893198019)) (lf 8389500973)) (node (node (lf 6715326495144419672198) (lf 100064618741814) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12685058213) (lf 7896161338824648720460) (lf 12685058213) (lf 12685058213)) (node (lf 6107619411) (lf 6789194529629104635916) (lf 6107619411) (lf 6107619411)) (lf 7986798679)) (node (node (lf 17044242358287) (lf 126454441230366) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311931) (lf 17046683760) (lf 68723839311931) (lf 68723839311931)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 3178761))) (node (node (node (lf 204807) (lf 3260741) (lf 204807) (lf 204807)) (node (lf 819747502366670982) (lf 126451354222638) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 55530505183301) (lf 1022425977802244128) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 8560136018197622521894) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3441003) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 102262098100282) (lf 34637904994319) (lf 34637904994319)) (node (lf 130306155323533) (lf 1022431477239513148) (lf 130306155323533) (lf 130306155323533)) (lf 7449927727)) (node (node (lf 1319065) (lf 1117010363385823237) (lf 1319065) (lf 1319065)) (node (lf 100617327796375) (lf 1144026463994773580) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 5903651735997144842254) (lf 119311307530437) (lf 119311307530437)) (lf 1024123)) (node (node (lf 105014166282391) (lf 9371756731943835041836) (lf 105014166282391) (lf 105014166282391)) (node (lf 16980091061) (lf 1022418279878557708) (lf 16980091061) (lf 16980091061)) (node (lf 68725718556749) (lf 7969849206241004863510) (lf 68725718556749) (lf 68725718556749)) (lf 3326223))) (node (node (node (lf 1384593) (lf 3457359) (lf 1384593) (lf 1384593)) (node (lf 11342766245) (lf 1144013269854847028) (lf 11342766245) (lf 11342766245)) (node (lf 56630687948871) (lf 124805576359972) (lf 56630687948871) (lf 56630687948871)) (node (lf 893027) (lf 8191201142220318539824) (lf 893027) (lf 893027))) (node (node (lf 7674638256168252850316) (lf 3252619) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879678096) (lf 139650460008506) (lf 11879678096) (lf 11879678096)) (node (lf 100949364644900102929465358) (lf 1022431477776384068) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 958563)) (node (node (lf 14698143899) (lf 8412490003615593103390) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297269) (lf 125358553464916) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610110881991) (lf 6936723447322287325198) (lf 122610110881991) (lf 122610110881991)) (lf 139105000063164)) (node (node (lf 8191075032088930599054) (lf 9298077842039919706156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823216705591) (lf 1022413881966198798) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612375) (lf 8191147086930162090010) (lf 140202699612375) (lf 140202699612375)) (lf 3277089)))) (node (node (node (node (lf 155659) (lf 3457327) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1035927976698888238) (lf 11476983971) (lf 11476983971)) (node (lf 35738356228145) (lf 1022424877619511318) (lf 35738356228145) (lf 35738356228145)) (node (lf 1859779) (lf 7010591498306157215776) (lf 1859779) (lf 1859779))) (node (node (lf 9887797121270329483268) (lf 3359067) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1417261) (lf 12214337590) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 1022421580829409328) (lf 5973352521) (lf 5973352521)) (node (lf 2056363) (lf 936852082760745020) (lf 2056363) (lf 2056363))) (node (node (lf 47832447049751) (lf 86870479208478) (lf 47832447049751) (lf 47832447049751)) (node (lf 93091568025198314593337380) (lf 16912449600) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 44535523156041) (lf 127558583386204) (lf 44535523156041) (lf 44535523156041)) (lf 8389566549)) (node (node (lf 1548429) (lf 102265185058846) (lf 1548429) (lf 1548429)) (node (lf 105016045559963) (lf 8486529214475047567450) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691900403601361141784) (lf 999877188910809102) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 8121098305))) (node (node (node (lf 303109) (lf 3359035) (lf 303109) (lf 303109)) (node (lf 810742502202319010) (lf 1035941170838618158) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 96716463925156082222497824) (lf 1022431474957811738) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 65427989127207) (lf 999887084515459104) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 113810124972175) (lf 3539301) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915728511117) (lf 138550679928886) (lf 103915728511117) (lf 103915728511117)) (node (lf 14698504331) (lf 1022435875017654328) (lf 14698504331) (lf 14698504331)) (lf 15906676909)) (node (node (lf 7896026205551422750854) (lf 1105984) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638307581975) (lf 125358016593996) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 792710506405560332) (lf 14295916739) (lf 14295916739)) (lf 8121147497)) (node (node (lf 52228882915343) (lf 139648580960286) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977645) (lf 9150621013826612281444) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584816600607743361050) (lf 7674584207470803320854) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3293449))) (node (node (node (lf 598021) (lf 3211591) (lf 598021) (lf 598021)) (node (lf 1035927981061849222) (lf 8043600170231632674868) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 97926681115941660810297348) (lf 1022439171941974048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 8560289140584953397286) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436088337) (lf 3285391) (lf 5436088337) (lf 5436088337)) (node (lf 91277957943850287122137102) (lf 9298077849736501100602) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027697804) (lf 999902478013808700) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17114718439)) (node (node (lf 14563942553) (lf 15436144742) (lf 14563942553) (lf 14563942553)) (node (lf 828762948696850582) (lf 963883577471844430) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118761551708356) (lf 7231817309306648477710) (lf 118761551708356) (lf 118761551708356)) (lf 2072827)) (node (node (lf 122608365609119) (lf 837764096207568940) (lf 122608365609119) (lf 122608365609119)) (node (lf 35738356244535) (lf 1022424876948422668) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 8191291199919214952470) (lf 69825364451415) (lf 69825364451415)) (lf 3277079))) (node (node (node (lf 1006739467) (lf 3244369) (lf 1006739467) (lf 1006739467)) (node (lf 11879653541) (lf 8412670159695316156468) (lf 11879653541) (lf 11879653541)) (node (lf 118211393151171) (lf 1022418281623388198) (lf 118211393151171) (lf 118211393151171)) (node (lf 909355) (lf 7674728336952530599984) (lf 909355) (lf 909355))) (node (node (lf 1269907) (lf 3375485) (lf 1269907) (lf 1269907)) (node (lf 3691421747) (lf 981896874993221696) (lf 3691421747) (lf 3691421747)) (node (lf 122609573945547) (lf 1044959921273897028) (lf 122609573945547) (lf 122609573945547)) (lf 974947)) (node (node (lf 14698111115) (lf 86865713938462) (lf 14698111115) (lf 14698111115)) (node (lf 136901614280857) (lf 138552693194836) (lf 136901614280857) (lf 136901614280857)) (node (lf 122609976631447) (lf 7010555459613533536270) (lf 122609976631447) (lf 122609976631447)) (lf 115457101795695841518534718)) (node (node (lf 1318945) (lf 117659287601196) (lf 1318945) (lf 1318945)) (node (lf 34638307647519) (lf 1022421578547707918) (lf 34638307647519) (lf 34638307647519)) (node (lf 140202699612319) (lf 7969849208440028119066) (lf 140202699612319) (lf 140202699612319)) (lf 3195173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 12482723886) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 1022435872735952918) (lf 4362592305) (lf 4362592305)) (node (lf 107598678076773038304280644) (lf 7231970441589584003104) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11611021453) (lf 3490139) (lf 11611021453) (lf 11611021453)) (node (lf 33538393350157) (lf 8486421108292781178934) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302231115) (lf 972874283179769904) (lf 5302231115) (lf 5302231115)) (node (lf 7584194661) (lf 8560289153779092930622) (lf 7584194661) (lf 7584194661))) (node (node (lf 84023517546408279848181766) (lf 1135001673158066220) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101716973740197) (lf 1117018059967332416) (lf 101716973740197) (lf 101716973740197)) (node (lf 114912858316945) (lf 7674485122781442850828) (lf 114912858316945) (lf 114912858316945)) (lf 7852433461)) (node (node (lf 18144022454287) (lf 1026907583170478110) (lf 18144022454287) (lf 18144022454287)) (node (lf 9224227824150620029098) (lf 138553766936676) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762026649) (lf 6789095455934860443670) (lf 136903762026649) (lf 136903762026649)) (lf 3227907))) (node (node (node (lf 188423) (lf 3506491) (lf 188423) (lf 188423)) (node (lf 1026919682631073957) (lf 15435874350) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 13624713411) (lf 1022407286104293408) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563297027211302) (lf 7231970443788607258660) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 927820697673220230) (lf 3539303) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 6936768500368374268044) (lf 9150620988537844842550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535388872717) (lf 1044959920468590648) (lf 44535388872717) (lf 44535388872717)) (lf 1135037413527748780)) (node (node (lf 5972893719) (lf 927853682484691020) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 138552156323916) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134419) (lf 5682272792713718054926) (lf 14430134419) (lf 14430134419)) (lf 8120901689)) (node (node (lf 86441664369572614550798350) (lf 1144001175227334686) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 103916399665325) (lf 138001326563388) (lf 103916399665325) (lf 103916399665325)) (node (lf 1126021967331868874) (lf 792716003963699222) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244301))) (node (node (node (lf 335897) (lf 3342663) (lf 335897) (lf 335897)) (node (lf 3825541159) (lf 102266661453876) (lf 3825541159) (lf 3825541159)) (node (lf 125907840311491) (lf 1022418281489170468) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835916005) (lf 7674674293757002055728) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879456911) (lf 3457393) (lf 11879456911) (lf 11879456911)) (node (lf 62125695688749) (lf 117660227125306) (lf 62125695688749) (lf 62125695688749)) (node (lf 44535523139599) (lf 1022424880303865918) (lf 44535523139599) (lf 44535523139599)) (lf 7584211025)) (node (node (lf 50031738707987) (lf 16644104312) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953558581) (lf 126457662455886) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 6789122473134578204686) (lf 48934106488855) (lf 48934106488855)) (lf 2072701)) (node (node (lf 105014032031887) (lf 94565516705836) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738356211759) (lf 124803965747212) (lf 35738356211759) (lf 35738356211759)) (node (lf 69825364451359) (lf 6789122479731647971354) (lf 69825364451359) (lf 69825364451359)) (lf 3195163))) (node (node (node (lf 9597722763) (lf 3473749) (lf 9597722763) (lf 9597722763)) (node (lf 15637815465) (lf 125356405981236) (lf 15637815465) (lf 15637815465)) (node (lf 963883583311200390) (lf 1022424878693253158) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 109412288176133264657432618) (lf 936845485690978352) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3473789) (lf 12013723795) (lf 12013723795)) (node (lf 12282405043) (lf 13825065024) (lf 12282405043) (lf 12282405043)) (node (lf 114912858267791) (lf 1022439174492110918) (lf 114912858267791) (lf 114912858267791)) (lf 679987)) (node (node (lf 120409073868947) (lf 6715425577628246376478) (lf 120409073868947) (lf 120409073868947)) (node (lf 9150418326558640242840) (lf 125358687682646) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 999917878962176150) (lf 8560081961807954444302) (lf 999917878962176150) (lf 999917878962176150)) (lf 140204511576254)) (node (node (lf 1297071879269629976) (lf 11543642156) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 105015911309471) (lf 1022431474152505358) (lf 105015911309471) (lf 105015911309471)) (node (lf 140202699514015) (lf 6493992592248802672672) (lf 140202699514015) (lf 140202699514015)) (lf 3211559)))) (node (node (node (node (lf 1204363) (lf 3424567) (lf 1204363) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 113254932676654) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575929) (lf 1022405086678351898) (lf 4362575929) (lf 4362575929)) (node (lf 130307766132901) (lf 7969849211738563002400) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1171471) (lf 3244383) (lf 1171471) (lf 1171471)) (node (lf 90673421238057828838834188) (lf 8486457137089800208438) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893214411) (lf 1044959919931719728) (lf 13893214411) (lf 13893214411)) (node (lf 8389501029) (lf 8560289163674697580624) (lf 8389501029) (lf 8389501029))) (node (node (lf 118209782161559) (lf 98965106720820) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170917) (lf 1135033558256894016) (lf 12148170917) (lf 12148170917)) (node (lf 14027423888) (lf 6936696424625011425292) (lf 14027423888) (lf 14027423888)) (lf 8121147447)) (node (node (lf 34636831121431) (lf 116558836432926) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227823600260169882) (lf 138553901154406) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136354006220952) (lf 693636812161368086) (lf 136354006220952) (lf 136354006220952)) (lf 3482023))) (node (node (node (lf 1237127) (lf 3547567) (lf 1237127) (lf 1237127)) (node (lf 88859811084653856798556166) (lf 17046683694) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161633475) (lf 846764697520144416) (lf 14161633475) (lf 14161633475)) (node (lf 1071984270166999238) (lf 7010555472807673069606) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 1140973581) (lf 3309929) (lf 1140973581) (lf 1140973581)) (node (lf 8707709974640019669132) (lf 927843783054721082) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 1022424880169648188) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584211023)) (node (node (lf 1253527) (lf 14227767303) (lf 1253527) (lf 1253527)) (node (lf 105015777091735) (lf 9150611993433217990732) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 7010438366023221690382) (lf 1744981) (lf 1744981)) (lf 16712007864)) (node (node (lf 88521357615247) (lf 6862999537914772619308) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100906021037) (lf 1022405085738827788) (lf 139100906021037) (lf 139100906021037)) (node (lf 9224371956382669815962) (lf 7674674279463350894614) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535))) (node (node (node (lf 1187975) (lf 3490125) (lf 1187975) (lf 1187975)) (node (lf 7046766629) (lf 954862082686713908) (lf 7046766629) (lf 7046766629)) (node (lf 125358554259650) (lf 1022424878559035428) (lf 125358554259650) (lf 125358554259650)) (node (lf 128108541542568) (lf 7305757426680649449520) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 14026940557) (lf 3424627) (lf 14026940557) (lf 14026940557)) (node (lf 91880723694654925561987088) (lf 126456320278586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 61028331806735) (lf 972881979761164350) (lf 61028331806735) (lf 61028331806735)) (lf 62129454063665)) (node (node (lf 10404369013426501148682) (lf 1144040758250029158) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 94298575369917379513745432) (lf 139651802185806) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 103367511432038389123694614) (lf 7674566188674247294990) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 114852565098911132447113276)) (node (node (lf 122606218043535) (lf 7896125292435443646508) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823350956079) (lf 1022401787338113038) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825364353055) (lf 720660608948895770) (lf 69825364353055) (lf 69825364353055)) (lf 3522847))) (node (node (node (lf 13624270987) (lf 3473751) (lf 13624270987) (lf 13624270987)) (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 8486466157489704943750) (lf 124805710577702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941707) (lf 8560289146082511536176) (lf 1941707) (lf 1941707))) (node (node (lf 1482899) (lf 3408255) (lf 1482899) (lf 1482899)) (node (lf 12550856883) (lf 1135023662652096576) (lf 12550856883) (lf 12550856883)) (node (lf 122609439694991) (lf 114355853819984) (lf 122609439694991) (lf 122609439694991)) (lf 1859795)) (node (node (lf 10805797005) (lf 810734801861902366) (lf 10805797005) (lf 10805797005)) (node (lf 34638710399003) (lf 139652339056726) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 846754801445732366) (lf 1777753) (lf 1777753)) (lf 8523849841)) (node (node (lf 10805829785) (lf 1026915280557473836) (lf 10805829785) (lf 10805829785)) (node (lf 105015844192414) (lf 1044959917650018318) (lf 105015844192414) (lf 105015844192414)) (node (lf 1144036915530023070) (lf 6936768493214165762080) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3359023) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1026919677798285358) (lf 11208532131) (lf 11208532131)) (node (lf 35738356260913) (lf 1022413882503069718) (lf 35738356260913) (lf 35738356260913)) (node (lf 811043) (lf 8191147090228696973344) (lf 811043) (lf 811043))) (node (node (lf 9887652990688889487364) (lf 3227993) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 102266795671606) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 1022420481317765168) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 8191201146618365050936) (lf 1859787) (lf 1859787))) (node (node (lf 1745077) (lf 774706006386376734) (lf 1745077) (lf 1745077)) (node (lf 6863008549520194945170) (lf 15435874368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8781650092566125297806) (lf 1022439175700070488) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8121131093)) (node (node (lf 1319053) (lf 8486322015906839314462) (lf 1319053) (lf 1319053)) (node (lf 94905178124557991190806554) (lf 136354072559706) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691900403601495457816) (lf 936826793993306126) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 8389599345))) (node (node (node (lf 1597603) (lf 3277113) (lf 1597603) (lf 1597603)) (node (lf 125906229436579) (lf 13690830894) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362543153) (lf 1022421579353014298) (lf 4362543153) (lf 4362543153)) (node (lf 1044961022799544484) (lf 936836689597956128) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 81605370723245044590043142) (lf 3424613) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 103915728511141) (lf 126456051843126) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698537163) (lf 1022425979412856888) (lf 14698537163) (lf 14698537163)) (lf 7315497005)) (node (node (lf 7895918115861830975622) (lf 1144014369970962486) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 846777897163571364) (lf 116561923440716) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107586579) (lf 6936768482219049484300) (lf 6107586579) (lf 6107586579)) (lf 7986798647)) (node (node (lf 34636696870935) (lf 10604118046) (lf 34636696870935) (lf 34636696870935)) (node (lf 33539064504365) (lf 138555109113976) (lf 33539064504365) (lf 33539064504365)) (node (lf 104576584825608357357961290) (lf 7231844335302459260950) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211529))) (node (node (node (lf 139269) (lf 3293509) (lf 139269) (lf 139269)) (node (lf 1035920284480454790) (lf 1117019159478976558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 55531042086981) (lf 1022431475360464928) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 855775194840023078) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3457387) (lf 3288473613) (lf 3288473613)) (node (lf 34637770711055) (lf 1135009369000771642) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697860) (lf 972880880249536572) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 8523735119)) (node (node (lf 1515673) (lf 14630838362) (lf 1515673) (lf 1515673)) (node (lf 105015642742935) (lf 9372062994310682837068) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368595) (lf 6493947546356924235790) (lf 14564368595) (lf 14564368595)) (lf 1040507)) (node (node (lf 122606352326807) (lf 100067101294636) (lf 122606352326807) (lf 122606352326807)) (node (lf 16980091053) (lf 846753702403866636) (lf 16980091053) (lf 16980091053)) (node (lf 1567320846287667276) (lf 855766398747000854) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3162391))) (node (node (node (lf 1384601) (lf 3539279) (lf 1384601) (lf 1384601)) (node (lf 11879653543) (lf 112162266251316) (lf 11879653543) (lf 11879653543)) (node (lf 98530627489893313900199942) (lf 1022439172210409508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007725) (lf 8560136023695180660784) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 11879645328) (lf 8486529196882861523002) (lf 11879645328) (lf 11879645328)) (node (lf 100949364644900102929432590) (lf 1022435875822960708) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 958547)) (node (node (lf 12550627475) (lf 8486276979910565527582) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297257) (lf 126458065109076) (lf 136901614297257) (lf 136901614297257)) (node (lf 122610110881943) (lf 7674593210272011567118) (lf 122610110881943) (lf 122610110881943)) (lf 2089087)) (node (node (lf 8191210140627843104918) (lf 9371864818334892130348) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638576082975) (lf 1022418280012775438) (lf 34638576082975) (lf 34638576082975)) (node (lf 122610245099679) (lf 8560081968405024210970) (lf 122610245099679) (lf 122610245099679)) (lf 3293473)))) (node (node (node (node (lf 286731) (lf 3522863) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1135007169977434158) (lf 12013854883) (lf 12013854883)) (node (lf 35738356228129) (lf 1022425977131155478) (lf 35738356228129) (lf 35738356228129)) (node (lf 1859747) (lf 7674674284960909033504) (lf 1859747) (lf 1859747))) (node (node (lf 9731940491) (lf 3391835) (lf 9731940491) (lf 9731940491)) (node (lf 24741897609229) (lf 1135007169977516086) (lf 24741897609229) (lf 24741897609229)) (node (lf 7047094345) (lf 1022424879364341808) (lf 7047094345) (lf 7047094345)) (node (lf 1663147) (lf 8560226102284798001212) (lf 1663147) (lf 1663147))) (node (node (lf 84022336846697872777953286) (lf 810742499986800684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363716799950966136882) (lf 17046683712) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 62127843434573) (lf 1044959923018727518) (lf 62127843434573) (lf 62127843434573)) (lf 8389566517)) (node (node (lf 103364831690892) (lf 9297996769550045495326) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015911276715) (lf 126459138850916) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762043093) (lf 8560289127390813863950) (lf 136903762043093) (lf 136903762043093)) (lf 1729451534465302592))) (node (node (node (lf 565253) (lf 3391803) (lf 565253) (lf 565253)) (node (lf 1026915284316102818) (lf 14227767342) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1597507) (lf 1022435873004388378) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 6936768495413189017636) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 113810124955787) (lf 3408231) (lf 113810124955787) (lf 113810124955787)) (node (lf 130304812916909) (lf 139650191573046) (lf 130304812916909) (lf 130304812916909)) (node (lf 8043708269824413548682) (lf 972878682836893752) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980484301)) (node (node (lf 1253401) (lf 125353386082368) (lf 1253401) (lf 1253401)) (node (lf 65425170161703) (lf 126457528238156) (lf 65425170161703) (lf 65425170161703)) (node (lf 14295916691) (lf 7674692288364302270476) (lf 14295916691) (lf 14295916691)) (lf 66528440295481)) (node (node (lf 34636696838159) (lf 8486529181489698734110) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723839311925) (lf 9298194966416557129828) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825607806998102042) (lf 6936768487716607623190) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217))) (node (node (node (lf 204817) (lf 3227975) (lf 204817) (lf 204817)) (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1044959918857977888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 6936804530807277813808) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5436219409) (lf 3375473) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943849737030778894) (lf 9371864826031473524794) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1062962225558880396) (lf 1022439173821022268) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16040911055)) (node (node (lf 14564139161) (lf 917509) (lf 14564139161) (lf 14564139161)) (node (lf 855785096552431766) (lf 119860592590926) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 1761367) (lf 7674539167076483022862) (lf 1761367) (lf 1761367)) (lf 2089211)) (node (node (lf 87421577519247) (lf 918828887084367916) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738356244527) (lf 1022425976460066828) (lf 35738356244527) (lf 35738356244527)) (node (lf 52232909938719) (lf 8560226081394077073430) (lf 52232909938719) (lf 52232909938719)) (lf 3293463))) (node (node (node (lf 1812045835) (lf 3342673) (lf 1812045835) (lf 1812045835)) (node (lf 12416524453) (lf 117659824472116) (lf 12416524453) (lf 12416524453)) (node (lf 127007486173379) (lf 846767996055027750) (lf 127007486173379) (lf 127007486173379)) (node (lf 811083) (lf 882802290162434096) (lf 811083) (lf 811083))) (node (node (lf 1466515) (lf 3391869) (lf 1466515) (lf 1466515)) (node (lf 3959857203) (lf 13690830912) (lf 3959857203) (lf 3959857203)) (node (lf 114912858300559) (lf 1022431477910601798) (lf 114912858300559) (lf 114912858300559)) (lf 974899)) (node (node (lf 14698373275) (lf 10603577374) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 139652204838996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 118211661586583) (lf 7674638246268285353998) (lf 118211661586583) (lf 118211661586583)) (lf 140203773386943)) (node (node (lf 35736342749201) (lf 119858310889516) (lf 35736342749201) (lf 35736342749201)) (node (lf 69823216672815) (lf 1022424877082640398) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699579599) (lf 936833391063072794) (lf 140202699579599) (lf 140202699579599)) (lf 3227941)))) (node (node (node (node (lf 1138823) (lf 3473717) (lf 1138823) (lf 1138823)) (node (lf 55528357437477) (lf 1135009369000722478) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592289) (lf 124804636835862) (lf 4362592289) (lf 4362592289)) (node (lf 107598678076773038304280612) (lf 7674692299359418548256) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758505101) (lf 3539291) (lf 13758505101) (lf 13758505101)) (node (lf 33538124849165) (lf 113261912113206) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 1022435874480783408) (lf 6107537483) (lf 6107537483)) (node (lf 8389533805) (lf 936856480807256132) (lf 8389533805) (lf 8389533805))) (node (node (lf 84023517546408279781031942) (lf 100064618266670) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416622771) (lf 1144039658134208576) (lf 12416622771) (lf 12416622771)) (node (lf 14027440332) (lf 6493929530858903093260) (lf 14027440332) (lf 14027440332)) (lf 8523817079)) (node (node (lf 34636831121435) (lf 1144001175226941470) (lf 34636831121435) (lf 34636831121435)) (node (lf 9224227824150620029082) (lf 139653278580836) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 136354006221012) (lf 7010456384819777716246) (lf 136354006221012) (lf 136354006221012)) (lf 3260675))) (node (node (node (lf 319495) (lf 3522875) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 917550) (lf 1368103) (lf 1368103)) (node (lf 14161584323) (lf 1022408385615937568) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 7674692301558441803812) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 927828394321764486) (lf 3178857) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8707709976289488486564) (lf 9371981917422762115126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132727140365) (lf 855787289937690684) (lf 51132727140365) (lf 51132727140365)) (lf 1957999)) (node (node (lf 3825475609) (lf 13691314252) (lf 3825475609) (lf 3825475609)) (node (lf 105015777091763) (lf 139651667968076) (lf 105015777091763) (lf 105015777091763)) (node (lf 14698569923) (lf 5903633721598635327502) (lf 14698569923) (lf 14698569923)) (lf 66527500640313)) (node (node (lf 86441664369572614550765582) (lf 11543101484) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12685107381) (lf 1022395190134030348) (lf 12685107381) (lf 12685107381)) (node (lf 1126021967331868826) (lf 8191147084731138834454) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3260685))) (node (node (node (lf 598041) (lf 3244363) (lf 598041) (lf 598041)) (node (lf 7046766631) (lf 837768494254080052) (lf 7046766631) (lf 7046766631)) (node (lf 125908377247941) (lf 846766896543399972) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 8560118009296671146032) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14026940559) (lf 3482023) (lf 14026940559) (lf 14026940559)) (node (lf 62126769446959) (lf 119859250413626) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232238784583) (lf 1022425979815510078) (lf 52232238784583) (lf 52232238784583)) (lf 7584194641)) (node (node (lf 50031738707979) (lf 16912539772) (lf 50031738707979) (lf 50031738707979)) (node (lf 66524279136309) (lf 13825343566) (lf 66524279136309) (lf 66524279136309)) (node (lf 52232641372183) (lf 6936696425724523053070) (lf 52232641372183) (lf 52232641372183)) (lf 8389566557)) (node (node (lf 122606218076303) (lf 1135001672419377196) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738356211743) (lf 1022439170599796748) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825364418639) (lf 7010483408616565243930) (lf 69825364418639) (lf 69825364418639)) (lf 3244315))) (node (node (node (lf 10403029131) (lf 3490133) (lf 10403029131) (lf 10403029131)) (node (lf 15637881001) (lf 12080513076) (lf 15637881001) (lf 15637881001)) (node (lf 1035941177349128326) (lf 1022425978204897318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958125) (lf 8191291214212866113584) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 3506557) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1135020364117164096) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945487) (lf 1044959921408114758) (lf 122609573945487) (lf 122609573945487)) (lf 111830139851395718072385586)) (node (node (lf 120409073868939) (lf 6862999530218191224862) (lf 120409073868939) (lf 120409073868939)) (node (lf 1116994424628641944) (lf 14362214486) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 972895731106496662) (lf 6936804512115580141582) (lf 972895731106496662) (lf 972895731106496662)) (lf 1148555359906676926)) (node (node (lf 1297071879269629968) (lf 136350985551916) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 140200551866551) (lf 1022435872199081998) (lf 140200551866551) (lf 140200551866551)) (node (lf 1144036915530088654) (lf 7674584212968361459744) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3227943)))) (node (node (node (node (lf 1335435) (lf 3473719) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 524334) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221944865) (lf 1022407285701640218) (lf 35738221944865) (lf 35738221944865)) (node (lf 128108474179749) (lf 855771896305139744) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 43433863667727) (lf 3318163) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318390292645) (lf 117659958689846) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 846777891659677752) (lf 13758980291) (lf 13758980291)) (lf 7315693645)) (node (node (lf 100615985488019) (lf 12080701492) (lf 100615985488019) (lf 100615985488019)) (node (lf 103916265447589) (lf 1144040757645852736) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 7674566187574735667212) (lf 1728595) (lf 1728595)) (lf 8523800679)) (node (node (lf 52229017165847) (lf 117658348077086) (lf 52229017165847) (lf 52229017165847)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (node (lf 136354006204568) (lf 6493974572352735019030) (lf 136354006204568) (lf 136354006204568)) (lf 3514795))) (node (node (node (lf 1368199) (lf 3178821) (lf 1368199) (lf 1368199)) (node (lf 88859811120682653817520134) (lf 1035953265466703918) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8338874188302428700867) (lf 1022420480244023328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999206) (lf 792724800056721446) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 2214731791) (lf 3342697) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488437388) (lf 954865381221597242) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 891816086956720188) (lf 114912724082829) (lf 114912724082829)) (lf 7584210991)) (node (node (lf 10805780631) (lf 14228185172) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 9298185946023162839116) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133264076869) (lf 7231799294908138962958) (lf 51133264076869) (lf 51133264076869)) (lf 16711876792)) (node (node (lf 105014166282395) (lf 810742495222071340) (lf 105014166282395) (lf 105014166282395)) (node (lf 16980091067) (lf 1022407284762116108) (lf 16980091067) (lf 16980091067)) (node (lf 51133398294605) (lf 7969822184643240591382) (lf 51133398294605) (lf 51133398294605)) (lf 3244303))) (node (node (node (lf 1253511) (lf 3359055) (lf 1253511) (lf 1253511)) (node (lf 3825606697) (lf 12080119860) (lf 3825606697) (lf 3825606697)) (node (lf 1026937276964839618) (lf 1022425978070679588) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1117020816129425576) (lf 7674692308155511570480) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11879587985) (lf 3473779) (lf 11879587985) (lf 11879587985)) (node (lf 97318323159184) (lf 12483166266) (lf 97318323159184) (lf 97318323159184)) (node (lf 43435743043599) (lf 1022435875420307518) (lf 43435743043599) (lf 43435743043599)) (lf 7583965233)) (node (node (lf 10671579283) (lf 6715389548831227346974) (lf 10671579283) (lf 10671579283)) (node (lf 94300641405253634983526424) (lf 117661971955796) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122610110882003) (lf 720654011879129102) (lf 122610110882003) (lf 122610110882003)) (lf 16980590828)) (node (node (lf 122608365592727) (lf 8043699245025388494892) (lf 122608365592727) (lf 122608365592727)) (node (lf 69823350956063) (lf 1022405085873045518) (lf 69823350956063) (lf 69823350956063)) (node (lf 12913148743045081579550) (lf 6936768489915630878746) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3178785))) (node (node (node (lf 11476885643) (lf 3490135) (lf 11476885643) (lf 11476885643)) (node (lf 3959808043) (lf 8486529193584326639668) (lf 3959808043) (lf 3959808043)) (node (lf 4899528773) (lf 1022439172344627238) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 7010609525898806263864) (lf 1941675) (lf 1941675))) (node (node (lf 1745043) (lf 3473791) (lf 1745043) (lf 1745043)) (node (lf 12282388643) (lf 14362001472) (lf 12282388643) (lf 12282388643)) (node (lf 122609439662223) (lf 124808529150032) (lf 122609439662223) (lf 122609439662223)) (lf 1859763)) (node (node (lf 12684894363) (lf 9371756724247253647390) (lf 12684894363) (lf 12684894363)) (node (lf 94905178124558541550665770) (lf 8486529212276024311894) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 66526426882133) (lf 8191201123528620867598) (lf 66526426882133) (lf 66526426882133)) (lf 8523849793)) (node (node (lf 10805829777) (lf 1035922479812231212) (lf 10805829777) (lf 10805829777)) (node (lf 139650796044470) (lf 1022401787874983958) (lf 139650796044470) (lf 139650796044470)) (node (lf 1144036915261587614) (lf 7010555469509138186272) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3375405))))) (node (node (node (node (node (lf 90119) (lf 3408175) (lf 90119) (lf 90119)) (node (lf 11476967587) (lf 837769590141796398) (lf 11476967587) (lf 11476967587)) (node (lf 35738356260897) (lf 846759199962005526) (lf 35738356260897) (lf 35738356260897)) (node (lf 1876195) (lf 8560081971703559094304) (lf 1876195) (lf 1876195))) (node (node (lf 9887797105876965343236) (lf 3277145) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 9297996782744185028662) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1130506872374657072) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 936849883737489464) (lf 1859755) (lf 1859755))) (node (node (lf 116560313385106) (lf 10604306462) (lf 116560313385106) (lf 116560313385106)) (node (lf 1482805) (lf 917568) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 1044959922616074328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8121131061)) (node (node (lf 1548449) (lf 9371765731446508404766) (lf 1548449) (lf 1548449)) (node (lf 105016045559987) (lf 138553095848026) (lf 105016045559987) (lf 105016045559987)) (node (lf 103972048106303450790821912) (lf 8560226076996030562318) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 8389599297))) (node (node (node (lf 873787397950750854) (lf 3309881) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 125905692598437) (lf 112157702848558) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362543137) (lf 1022424877887946778) (lf 4362543137) (lf 4362543137)) (node (lf 1062975421309026468) (lf 8191291205416773091360) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81605370723245044522893318) (lf 3457381) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 97318390243469) (lf 12214730806) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 1022431476971077688) (lf 13893197963) (lf 13893197963)) (lf 16980484325)) (node (node (lf 7896026202252887867526) (lf 12483354682) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1499191) (lf 117661435084876) (lf 1499191) (lf 1499191)) (node (lf 14430150867) (lf 7231916387398939181068) (lf 14430150867) (lf 14430150867)) (lf 7986667575)) (node (node (lf 52228882915351) (lf 136350046027806) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723570860085) (lf 139654620758136) (lf 68723570860085) (lf 68723570860085)) (node (lf 104576584825608357357961242) (lf 7674566193072293806102) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227913))) (node (node (node (lf 204805) (lf 3342661) (lf 204805) (lf 204805)) (node (lf 8486322021408760414342) (lf 139646433361966) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926090784102505085681668) (lf 1022435873407041568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 8191210143922015158310) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3506539) (lf 5435957261) (lf 5435957261)) (node (lf 91277957943850287122169894) (lf 1144016568389730362) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 936861435992506508) (lf 103360737542204) (lf 936861435992506508) (lf 936861435992506508)) (lf 8523735087)) (node (node (lf 1777817) (lf 15301927012) (lf 1777817) (lf 1777817)) (node (lf 855785096552530086) (lf 116562057658446) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295916741) (lf 6789095451536813932558) (lf 14295916741) (lf 14295916741)) (lf 1007707)) (node (node (lf 105014166282383) (lf 837764092986343468) (lf 105014166282383) (lf 105014166282383)) (node (lf 1135011022429913260) (lf 1022420478901846028) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1826911) (lf 7674737329858134196246) (lf 1826911) (lf 1826911)) (lf 3211543))) (node (node (node (lf 92369178460294) (lf 3178833) (lf 92369178460294) (lf 92369178460294)) (node (lf 12416524455) (lf 113261777895476) (lf 12416524455) (lf 12416524455)) (node (lf 98531217785703672605851654) (lf 1044959919126413348) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 7674701315354766327856) (lf 893003) (lf 893003))) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 97318323159184) (lf 1144016568390123578) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644899552838074382) (lf 124807723843652) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 958515)) (node (node (lf 14698111123) (lf 774706004842872862) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 14227996756) (lf 136901614297241) (lf 136901614297241)) (node (lf 119311441649815) (lf 747675609643401230) (lf 119311441649815) (lf 119311441649815)) (lf 8523604031)) (node (node (lf 8191210140627843104910) (lf 113261241024556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 69823216705583) (lf 846754801915494414) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612367) (lf 6936804518712649908250) (lf 140202699612367) (lf 140202699612367)) (lf 3359011)))) (node (node (node (node (lf 548875) (lf 3260721) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 1144014369366392878) (lf 12013887651) (lf 12013887651)) (node (lf 4362592313) (lf 936831192509579286) (lf 4362592313) (lf 4362592313)) (node (lf 1876069) (lf 8560118000500578123808) (lf 1876069) (lf 1876069))) (node (node (lf 11610988683) (lf 3440987) (lf 11610988683) (lf 11610988683)) (node (lf 33538393350181) (lf 1144014369366474806) (lf 33538393350181) (lf 33538393350181)) (node (lf 7047159881) (lf 1022425978875985968) (lf 7047159881) (lf 7047159881)) (node (lf 9224444023323630321834) (lf 936853182272372798) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 84023517438318590189256710) (lf 94567060209708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363716799950764785700) (lf 1035953265466703936) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 12396576851988690042896) (lf 5903597691702104670220) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 7852564565)) (node (node (lf 1302559) (lf 9371783745845017919518) (lf 1302559) (lf 1302559)) (node (lf 105015911276699) (lf 15301738596) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441764505) (lf 5903651740395191353366) (lf 119311441764505) (lf 119311441764505)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3440955) (lf 1105927) (lf 1105927)) (node (lf 1026919682362613922) (lf 14630469678) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 4765294659) (lf 124804905271322) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 7674638258362913259556) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 711647915559436422) (lf 3424615) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 130304812884133) (lf 8486529194683838267446) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 124806918537272) (lf 1679437) (lf 1679437)) (lf 16980484269)) (node (node (lf 2214797335) (lf 9060614208) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730989123407855654) (lf 13691125836) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14698602707) (lf 8191201122429109239820) (lf 14698602707) (lf 14698602707)) (lf 8121032793)) (node (node (lf 52228882882575) (lf 1026907583976079390) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311917) (lf 9371981942711529554020) (lf 68723839311917) (lf 68723839311917)) (node (lf 122610245066907) (lf 7010555464011580047382) (lf 122610245066907) (lf 122610245066907)) (lf 3178765))) (node (node (node (lf 335889) (lf 3260743) (lf 335889) (lf 335889)) (node (lf 2751782949) (lf 9371765743541136310324) (lf 2751782949) (lf 2751782949)) (node (lf 97926681115943860034904068) (lf 1022408385884373028) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751456828358694338600) (lf 7010591507102250238000) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956877) (lf 3408241) (lf 9731956877) (lf 9731956877)) (node (lf 1450033) (lf 113262180548666) (lf 1450033) (lf 1450033)) (node (lf 1062963875027648652) (lf 1044938474623098940) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114718415)) (node (node (lf 1269787) (lf 917511) (lf 1269787) (lf 1269787)) (node (lf 855784546461073558) (lf 9298140911126400680014) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 52232775721031) (lf 693632414114856974) (lf 52232775721031) (lf 52232775721031)) (lf 2056411)) (node (node (lf 105014032031895) (lf 927836086473326636) (lf 105014032031895) (lf 105014032031895)) (node (lf 35738356244511) (lf 1022431474018287628) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364451407) (lf 999881586957320214) (lf 69825364451407) (lf 69825364451407)) (lf 3326231))) (node (node (node (lf 1812062219) (lf 3375445) (lf 1812062219) (lf 1812062219)) (node (lf 15637749925) (lf 963869283820683316) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 1022420480646676518) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 7674737344151785357360) (lf 811051) (lf 811051))) (node (node (lf 1728659) (lf 3416479) (lf 1728659) (lf 1728659)) (node (lf 3959873587) (lf 112157702848576) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945543) (lf 1022435875957178438) (lf 122609573945543) (lf 122609573945543)) (lf 811091)) (node (node (lf 102815008776339) (lf 1134993975837835294) (lf 102815008776339) (lf 102815008776339)) (node (lf 1116994424628740264) (lf 1144030862041284692) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 122609976533143) (lf 792711605917188110) (lf 122609976533143) (lf 122609976533143)) (lf 140204511707358)) (node (node (lf 10625612834976808763408) (lf 125355869110316) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823216672799) (lf 1022425976594284558) (lf 69823216672799) (lf 69823216672799)) (node (lf 122609976598687) (lf 8191291202118238208026) (lf 122609976598687) (lf 122609976598687)) (lf 3309861)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 1144016568389681198) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 1022439171270885398) (lf 35738222010417) (lf 35738222010417)) (node (lf 107598678076771388835266596) (lf 846764697050382368) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758734477) (lf 3244381) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651620) (lf 9298086854736732602422) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 124806381666352) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 999913472794525776) (lf 7584194637) (lf 7584194637))) (node (node (lf 100615985504407) (lf 1105966) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996995749) (lf 126451354222656) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912791199888) (lf 7674521151578461880332) (lf 114912791199888) (lf 114912791199888)) (lf 8121147495)) (node (node (lf 52229017165851) (lf 112160789856286) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224227824150619963546) (lf 15435956326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311374647448) (lf 7231817313704694988822) (lf 119311374647448) (lf 119311374647448)) (lf 3293443))) (node (node (node (lf 581639) (lf 3350935) (lf 581639) (lf 581639)) (node (lf 56628540203047) (lf 16643981358) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624729795) (lf 1022413883174158368) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 936838888621211684) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 927828394254614662) (lf 3228009) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8707655931444491223180) (lf 1144014369366868022) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 51132458639373) (lf 1022421581634715708) (lf 51132458639373) (lf 51132458639373)) (lf 7584211047)) (node (node (lf 5972959257) (lf 1144026463994478597) (lf 5972959257) (lf 5972959257)) (node (lf 101717107957911) (lf 8486529206778466173004) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569875) (lf 6493929531958414721038) (lf 14698569875) (lf 14698569875)) (lf 136904835801273)) (node (node (lf 86441664369572064459407374) (lf 1144008871808188460) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021045) (lf 1022399588180606988) (lf 139100906021045) (lf 139100906021045)) (node (lf 1126021967331803290) (lf 8560081966206000955414) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326221))) (node (node (node (lf 598057) (lf 3440973) (lf 598057) (lf 598057)) (node (lf 3288670245) (lf 9371783757939645825076) (lf 3288670245) (lf 3288670245)) (node (lf 116561924366530) (lf 1022420480512458788) (lf 116561924366530) (lf 116561924366530)) (node (lf 136904835899561) (lf 7010609521500759752752) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10805715085) (lf 3359091) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688721) (lf 9298140900131284402234) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523106831) (lf 936853182742134846) (lf 44535523106831) (lf 44535523106831)) (lf 7584161873)) (node (node (lf 10404368998033136959498) (lf 17046757502) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 66524816023607) (lf 136353267253326) (lf 66524816023607) (lf 66524816023607)) (node (lf 103367511432038939215151174) (lf 7010483402019495477262) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8389566525)) (node (node (lf 122608365592731) (lf 1144008871808335916) (lf 122608365592731) (lf 122608365592731)) (node (lf 69823350956087) (lf 1044959917515800588) (lf 69823350956087) (lf 69823350956087)) (node (lf 52232641437727) (lf 7231844337501482516506) (lf 52232641437727) (lf 52232641437727)) (lf 3408159))) (node (node (node (lf 10403045515) (lf 3408215) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 1022431475763118118) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941731) (lf 999895880608481328) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 981901273039798336) (lf 12148170915) (lf 12148170915)) (node (lf 131405666967695) (lf 972891875365814352) (lf 131405666967695) (lf 131405666967695)) (lf 2056419)) (node (node (lf 8043618172539877081226) (lf 810734798640676894) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1116994424494424216) (lf 136353804124246) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 999917878962077846) (lf 7010609502809062080526) (lf 999917878962077846) (lf 999917878962077846)) (lf 1148555359906676926)) (node (node (lf 10625612834976808763408) (lf 138550008840236) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 140200551866527) (lf 124804099964942) (lf 140200551866527) (lf 140200551866527)) (node (lf 1004422578034032798) (lf 7674593220167616217120) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3260711)))) (node (node (node (node (lf 1597579) (lf 3522871) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 7516717102) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362575921) (lf 1022408385213284378) (lf 4362575921) (lf 4362575921)) (node (lf 130307497435301) (lf 7305793446681575456800) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81604190059559036492267526) (lf 3342687) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915728511147) (lf 8486466144289054965814) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698520779) (lf 1022420481854636088) (lf 14698520779) (lf 14698520779)) (lf 7315693613)) (node (node (lf 118209782145171) (lf 12214919222) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685090997) (lf 139646433361984) (lf 12685090997) (lf 12685090997)) (node (lf 5839167571) (lf 720652912367501324) (lf 5839167571) (lf 5839167571)) (lf 8523800663)) (node (node (lf 34636831121423) (lf 119857371365406) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222026805) (lf 16643981424) (lf 35738222026805) (lf 35738222026805)) (node (lf 1794139) (lf 6789122477532624715798) (lf 1794139) (lf 1794139)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3195205) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 125351842578478) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1613893) (lf 1022421579755667488) (lf 1613893) (lf 1613893)) (node (lf 1044962122311188646) (lf 7010609516003201613862) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 3288473615) (lf 3359083) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 981886979388473402) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 1022425979681292348) (lf 130306155323589) (lf 130306155323589)) (lf 8523735143)) (node (node (lf 12416393367) (lf 14362402902) (lf 12416393367) (lf 12416393367)) (node (lf 105015642841255) (lf 1035940071998275660) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 7674521152677973508110) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136904768684216)) (node (node (lf 122606352326811) (lf 98967589650476) (lf 122606352326811) (lf 122606352326811)) (node (lf 12685058221) (lf 1022408384273760268) (lf 12685058221) (lf 12685058221)) (node (lf 68725718605909) (lf 7674692293861860409366) (lf 68725718605909) (lf 68725718605909)) (lf 3260687))) (node (node (node (lf 1384583) (lf 3408207) (lf 1384583) (lf 1384583)) (node (lf 7046832169) (lf 98963563216948) (lf 7046832169) (lf 7046832169)) (node (lf 125358554316997) (lf 1022431475628900388) (lf 125358554316997) (lf 125358554316997)) (node (lf 136355080093864) (lf 7969840213335401267248) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 14027071633) (lf 3506547) (lf 14027071633) (lf 14027071633)) (node (lf 11879678120) (lf 136351925076026) (lf 11879678120) (lf 11879678120)) (node (lf 52232104501263) (lf 1044959920871243838) (lf 52232104501263) (lf 52232104501263)) (lf 111225344864161882050265136)) (node (node (lf 10671579275) (lf 774706001621647390) (lf 10671579275) (lf 10671579275)) (node (lf 94300641436780481776779288) (lf 119860995244116) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 119311441748167) (lf 6493992582353198022670) (lf 119311441748167) (lf 119311441748167)) (lf 139105000063164)) (node (node (lf 122608365592719) (lf 112161729380396) (lf 122608365592719) (lf 122608365592719)) (node (lf 34638576148527) (lf 1022407284896333838) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357382309134366) (lf 7674638252865355120666) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3211553))) (node (node (node (lf 13624369291) (lf 3539287) (lf 13624369291) (lf 13624369291)) (node (lf 11611234467) (lf 9371981916323250487348) (lf 11611234467) (lf 11611234467)) (node (lf 5436416071) (lf 1044959919260631078) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 7231970454783723536440) (lf 1958115) (lf 1958115))) (node (node (lf 14295670931) (lf 3539327) (lf 14295670931) (lf 14295670931)) (node (lf 12282388627) (lf 14630469696) (lf 12282388627) (lf 12282388627)) (node (lf 131406606491791) (lf 999913473130086480) (lf 131406606491791) (lf 131406606491791)) (lf 1728691)) (node (node (lf 1269901) (lf 6863008537417445982238) (lf 1269901) (lf 1269901)) (node (lf 94905178124558541550665754) (lf 125358956118106) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106603545) (lf 7969849201842958352398) (lf 48934106603545) (lf 48934106603545)) (lf 8523817073)) (node (node (lf 88521290481808) (lf 9371981911925203976236) (lf 88521290481808) (lf 88521290481808)) (node (lf 1144019321196298398) (lf 1022405086409916438) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 827491) (lf 7231916398394055458848) (lf 827491) (lf 827491)) (lf 3440941))))) (node (node (node (node (node (lf 548871) (lf 3440943) (lf 548871) (lf 548871)) (node (lf 12013838499) (lf 12214255662) (lf 12013838499) (lf 12013838499)) (node (lf 4362592317) (lf 1022420479572934678) (lf 4362592317) (lf 4362592317)) (node (lf 1892579) (lf 6936804522011184791584) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3342681) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837764100167843978) (lf 963870381587300406) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7047028805) (lf 855780692867924016) (lf 7047028805) (lf 7047028805)) (node (lf 2056395) (lf 7674728343549600366652) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 1035914784774340638) (lf 1237015) (lf 1237015)) (node (lf 33538930286629) (lf 16643981376) (lf 33538930286629) (lf 33538930286629)) (node (lf 1712209) (lf 124809468690524) (lf 1712209) (lf 1712209)) (lf 8389566565)) (node (node (lf 12684894349) (lf 837756396404949022) (lf 12684894349) (lf 12684894349)) (node (lf 105016045559979) (lf 139652607492186) (lf 105016045559979) (lf 105016045559979)) (node (lf 12691900403601495359512) (lf 8191327224318187470862) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8389533761))) (node (node (node (lf 106501) (lf 3326265) (lf 106501) (lf 106501)) (node (lf 125906229502117) (lf 13825065006) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362477601) (lf 1022425977399590938) (lf 4362477601) (lf 4362477601)) (node (lf 1892455) (lf 8560226086891635212320) (lf 1892455) (lf 1892455))) (node (node (lf 87420906365067) (lf 3506533) (lf 87420906365067) (lf 87420906365067)) (node (lf 130304007577765) (lf 136351656640566) (lf 130304007577765) (lf 130304007577765)) (node (lf 14698504387) (lf 972878681226281016) (lf 14698504387) (lf 14698504387)) (lf 15906676941)) (node (node (lf 7896026205551489900678) (lf 524295) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772698647) (lf 119860458373196) (lf 31339772698647) (lf 31339772698647)) (node (lf 14698586323) (lf 7674638245168773726220) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 34636696870927) (lf 138549069316126) (lf 34636696870927) (lf 34636696870927)) (node (lf 68723570860077) (lf 139654889193596) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608357357895706) (lf 720658409925640214) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260681))) (node (node (node (lf 335877) (lf 3162439) (lf 335877) (lf 335877)) (node (lf 1035927981128999046) (lf 1144052852273938478) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 97926681079912863791333380) (lf 124805307924512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642343) (lf 936839988132839462) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3539307) (lf 3288604689) (lf 3288604689)) (node (lf 91277957943850287122169870) (lf 112162668904506) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 124807186972732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7449731119)) (node (node (lf 12416458905) (lf 15435874309) (lf 12416458905) (lf 12416458905)) (node (lf 855785096552530070) (lf 117661569302606) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 14564368581) (lf 7010456380421731205134) (lf 14564368581) (lf 14564368581)) (lf 1007675)) (node (node (lf 122606352326799) (lf 102266124582956) (lf 122606352326799) (lf 122606352326799)) (node (lf 1564735) (lf 1022421578413490188) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 936831192039817238) (lf 52232909938767) (lf 52232909938767)) (lf 3227927))) (node (node (node (lf 1138699) (lf 3211601) (lf 1138699) (lf 1138699)) (node (lf 15637749927) (lf 116560312827956) (lf 15637749927) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 1022413883576811558) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 855780692398161968) (lf 892971) (lf 892971))) (node (node (lf 1237139) (lf 3219847) (lf 1237139) (lf 1237139)) (node (lf 1466419) (lf 954875276826345536) (lf 1466419) (lf 1466419)) (node (lf 114912858300615) (lf 1022439174357893188) (lf 114912858300615) (lf 114912858300615)) (lf 1007735)) (node (node (lf 12550627467) (lf 837756396002197534) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280873) (lf 136353669906516) (lf 136901614280873) (lf 136901614280873)) (node (lf 122609976631495) (lf 6936768483318561112078) (lf 122609976631495) (lf 122609976631495)) (lf 69826975227999)) (node (node (lf 8191210140627843072142) (lf 116559775957036) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823216705567) (lf 1022420479036063758) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245034143) (lf 7674692296060883664922) (lf 122610245034143) (lf 122610245034143)) (lf 3178789)))) (node (node (node (node (lf 286739) (lf 3375413) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 102258876825646) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 35738356162593) (lf 1022431474689376278) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731139018789) (lf 7010609512704666730528) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3473755) (lf 13758472331) (lf 13758472331)) (node (lf 26941055082509) (lf 112162400469046) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 1022431476434206768) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 8191327250706466537534) (lf 1941613) (lf 1941613))) (node (node (lf 84023517546404981246148614) (lf 11543830572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 125351842578496) (lf 103916265447603) (lf 103916265447603)) (node (lf 12396716465226405969936) (lf 6493893502061884063756) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 7852564533)) (node (node (lf 18144022454295) (lf 10603724830) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911211163) (lf 136354743648356) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043033) (lf 6493947550754970746902) (lf 136903762043033) (lf 136903762043033)) (lf 3195139))) (node (node (node (lf 122887) (lf 3473723) (lf 122887) (lf 122887)) (node (lf 1026919682631049378) (lf 15301640238) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13356277955) (lf 1022439171539320858) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 6936804524210208047140) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7600770206283894702214) (lf 3457383) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 9150611981338590085174) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 1022439173552586808) (lf 51132727140421) (lf 51132727140421)) (lf 15906480301)) (node (node (lf 3825410071) (lf 139647037456448) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 136353133035596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134467) (lf 936825694481678348) (lf 14430134467) (lf 14430134467)) (lf 8121032761)) (node (node (lf 52231030431759) (lf 1035914783230836766) (lf 52231030431759) (lf 52231030431759)) (node (lf 68723570810925) (lf 9372081023002843512934) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245001371) (lf 7674638250666331865110) (lf 122610245001371) (lf 122610245001371)) (lf 3195149))) (node (node (node (lf 598033) (lf 3293511) (lf 598033) (lf 598033)) (node (lf 3288670247) (lf 837768491032854580) (lf 3288670247) (lf 3288670247)) (node (lf 117111747289283) (lf 1022413883442593828) (lf 117111747289283) (lf 117111747289283)) (node (lf 108807751488355205487591464) (lf 7231952435987167510576) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10805715087) (lf 3441009) (lf 10805715087) (lf 10805715087)) (node (lf 35737416622125) (lf 116560715481146) (lf 35737416622125) (lf 35737416622125)) (node (lf 1695823) (lf 1044959920737026108) (lf 1695823) (lf 1695823)) (lf 62129856913489)) (node (node (lf 50031738740763) (lf 1106032) (lf 50031738740763) (lf 50031738740763)) (node (lf 1515577) (lf 125358150811726) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 6493974567954688507918) (lf 52232775720983) (lf 52232775720983)) (lf 2056379)) (node (node (lf 122606218076311) (lf 11543248940) (lf 122606218076311) (lf 122606218076311)) (node (lf 69823350956091) (lf 1022435872064864268) (lf 69823350956091) (lf 69823350956091)) (node (lf 52232909873183) (lf 6493974574551758274586) (lf 52232909873183) (lf 52232909873183)) (lf 3162395))) (node (node (node (lf 5033287691) (lf 3424597) (lf 5033287691) (lf 5033287691)) (node (lf 12416589993) (lf 119858847760436) (lf 12416589993) (lf 12416589993)) (node (lf 127008023109831) (lf 1022421580158320678) (lf 127008023109831) (lf 127008023109831)) (node (lf 614443) (lf 891809489417191472) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 3441021) (lf 10403111059) (lf 10403111059)) (node (lf 3959840803) (lf 1135019264605519936) (lf 3959840803) (lf 3959840803)) (node (lf 131405666967751) (lf 124807858061382) (lf 131405666967751) (lf 131405666967751)) (lf 811059)) (node (node (lf 102815008776331) (lf 1144001175226794014) (lf 102815008776331) (lf 102815008776331)) (node (lf 1116994424628740248) (lf 119861129461846) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 999917878962176198) (lf 8191147080333092323342) (lf 999917878962176198) (lf 999917878962176198)) (lf 140204511707326)) (node (node (lf 1297054836638023696) (lf 126455380754476) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823216607263) (lf 936826794463068174) (lf 69823216607263) (lf 69823216607263)) (node (lf 140202699579551) (lf 8560226083593100328986) (lf 140202699579551) (lf 140202699579551)) (lf 3162407)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 112155286831150) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222010401) (lf 1044959918186889238) (lf 35738222010401) (lf 35738222010401)) (node (lf 130307766132933) (lf 8191201133424225517600) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918828891648401546) (lf 3342685) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421238059478307651596) (lf 116560447045686) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 99739700883462732043010058) (lf 1022439173015715888) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194605) (lf 1044949469739319376) (lf 7584194605) (lf 7584194605))) (node (node (lf 118208171548823) (lf 139647037456430) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685058227) (lf 1117019159478976576) (lf 12685058227) (lf 12685058227)) (node (lf 14027440272) (lf 6493974566855176880140) (lf 14027440272) (lf 14027440272)) (lf 8121147479)) (node (node (lf 18144022421519) (lf 113260301500446) (lf 18144022421519) (lf 18144022421519)) (node (lf 9224218816401005428890) (lf 136354877866086) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1117012018962530456) (lf 7674539171474529533974) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3416479))) (node (node (node (lf 1171591) (lf 3375425) (lf 1171591) (lf 1171591)) (node (lf 88858040197222780681601030) (lf 16912449582) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14161600707) (lf 1022418281220735008) (lf 14161600707) (lf 14161600707)) (node (lf 128108608413863) (lf 6936768496512700645414) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486540) (lf 9372062982216054931510) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947140) (lf 882808887701962812) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523751535)) (node (node (lf 5973155865) (lf 1144026463994478599) (lf 5973155865) (lf 5973155865)) (node (lf 105015777091751) (lf 1026932872743518284) (lf 105015777091751) (lf 105015777091751)) (node (lf 8043744303020015894674) (lf 6789077437138304417806) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16712007896)) (node (node (lf 88521357615255) (lf 6715425585324827770924) (lf 88521357615255) (lf 88521357615255)) (node (lf 12685107373) (lf 1022401787203895308) (lf 12685107373) (lf 12685107373)) (node (lf 1126020317460381850) (lf 6936804516513626652694) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162383))) (node (node (node (lf 79791760605869320014184452) (lf 3457357) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 918833285130879028) (lf 3825541157) (lf 3825541157)) (node (lf 125358017388738) (lf 1022421580024102948) (lf 125358017388738) (lf 125358017388738)) (node (lf 136355080093924) (lf 7231970450385677025328) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 11879456909) (lf 3391859) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 125356808634426) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232238784527) (lf 1022431477373730878) (lf 52232238784527) (lf 52232238784527)) (lf 7584161841)) (node (node (lf 10404369013426501148690) (lf 1035953267681312868) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 66524816023605) (lf 138552290541646) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215151126) (lf 7231844330904412749838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8389369917)) (node (node (lf 105014031999119) (lf 7600977387255553949740) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356146207) (lf 1022399588314824718) (lf 35738356146207) (lf 35738356146207)) (node (lf 69825364418591) (lf 7674566195271317061658) (lf 69825364418591) (lf 69825364418591)) (lf 3490079))) (node (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575865442438) (lf 1022435873809694758) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 2056429) (lf 1044931877553274928) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 14227767360) (lf 12148170899) (lf 12148170899)) (node (lf 122609439695047) (lf 1022435876628267088) (lf 122609439695047) (lf 122609439695047)) (lf 2056403)) (node (node (lf 1319067) (lf 98966650126366) (lf 1319067) (lf 1319067)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 7674692289463813898254) (lf 999917328870719638) (lf 999917328870719638)) (lf 8523849849)) (node (node (lf 1297071879269580816) (lf 139649520484396) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 140200551833759) (lf 1022439170734014478) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144036915530088606) (lf 6789194540624220913696) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3309863)))) (node (node (node (node (lf 1335443) (lf 3211577) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 138546787123246) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362575905) (lf 1022413882771505178) (lf 4362575905) (lf 4362575905)) (node (lf 1062977070778040516) (lf 7674728328156437577760) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 81605370651179753903570950) (lf 3514795) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103915460059301) (lf 9298140897932261146678) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 1022421581366280248) (lf 13758980235) (lf 13758980235)) (lf 8389501005)) (node (node (lf 118209782210711) (lf 1035927978913873974) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416622757) (lf 113263388508236) (lf 12416622757) (lf 12416622757)) (node (lf 6107603027) (lf 6936714439023520940044) (lf 6107603027) (lf 6107603027)) (lf 8523800631)) (node (node (lf 52229017165839) (lf 125354929586206) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738222026797) (lf 16912449648) (lf 35738222026797) (lf 35738222026797)) (node (lf 52233044189211) (lf 6936696430122569564182) (lf 52233044189211) (lf 52233044189211)) (lf 3383707))) (node (node (node (lf 139271) (lf 3227973) (lf 139271) (lf 139271)) (node (lf 88859811120685952352403462) (lf 1117018059967332398) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042021443) (lf 1022424878290599968) (lf 55531042021443) (lf 55531042021443)) (node (lf 1071983720075411622) (lf 8191201136722760400934) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957263) (lf 3391851) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 12482773050) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 936852083230507068) (lf 114912724033677) (lf 114912724033677)) (lf 7449927759)) (node (node (lf 14563877015) (lf 1026938371845161046) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841239) (lf 9150621000632472748108) (lf 105015642841239) (lf 105015642841239)) (node (lf 12544308438262509879364) (lf 675618015605342222) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 136904768684216)) (node (node (lf 88521357582479) (lf 810742498443296812) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100905971885) (lf 1022413881831981068) (lf 139100905971885) (lf 139100905971885)) (node (lf 68725718605901) (lf 846759199492243478) (lf 68725718605901) (lf 68725718605901)) (lf 3293455))) (node (node (node (lf 1253521) (lf 3440975) (lf 1253521) (lf 1253521)) (node (lf 7046897705) (lf 1135006070465888308) (lf 7046897705) (lf 7046897705)) (node (lf 1630279) (lf 1022435873675477028) (lf 1630279) (lf 1630279)) (node (lf 136355080077480) (lf 846773493143404592) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 14027202705) (lf 3539315) (lf 14027202705) (lf 14027202705)) (node (lf 97318323159184) (lf 138550948364346) (lf 97318323159184) (lf 97318323159184)) (node (lf 100949364644900102929465414) (lf 1022425980218163268) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 974965)) (node (node (lf 12550660251) (lf 94568603549726) (lf 12550660251) (lf 12550660251)) (node (lf 94300641436780481642561560) (lf 8412697198885266473044) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 119311441748119) (lf 7674584203072756809742) (lf 119311441748119) (lf 119311441748119)) (lf 16980590780)) (node (node (lf 7010483411371519295630) (lf 8486421102795223040044) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638576148511) (lf 1022408384407977998) (lf 34638576148511) (lf 34638576148511)) (node (lf 122610245099727) (lf 792718202986954778) (lf 122610245099727) (lf 122610245099727)) (lf 3244321))) (node (node (node (lf 7453250302387237781643) (lf 3178841) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550774955) (lf 9372062981116543303732) (lf 12550774955) (lf 12550774955)) (node (lf 5973286983) (lf 1022418282294476848) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 7674692312553558081592) (lf 1958091) (lf 1958091))) (node (node (lf 1745049) (lf 3309953) (lf 1745049) (lf 1745049)) (node (lf 12550824099) (lf 1135026961187029056) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125297862) (lf 1022439175163199568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 137454121795762)) (node (node (lf 1548443) (lf 100066161770526) (lf 1548443) (lf 1548443)) (node (lf 94905178124558541550600218) (lf 126458467762266) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900403601495457864) (lf 855762000700489742) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 8523817025)) (node (node (lf 2617548835) (lf 1144008871808729132) (lf 2617548835) (lf 2617548835)) (node (lf 139650796011678) (lf 1022407285433204758) (lf 139650796011678) (lf 139650796011678)) (node (lf 843875) (lf 7674638256163890004000) (lf 843875) (lf 843875)) (lf 3457325))))))
set_option maxRecDepth 524288 in
private def p29410 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19200bc05d002e08b26d1c03900760d326abcd571b4606846ea4dd99bb2369c0d08d5a905317fc3608723046a18ba3cfc79f10513f9e2af873a9fcb3ca41624fe38bfa22844078613061219041a7873890331c9408488e310320cba7f0c8130fff234c3ff4fdf892a3a92757c27b1d5d3f766ce8d51034237427edc4ab1fb30a743464fd784be3c1a430c8d310c13f562ae86fe9f97085c7e54fd385d60c227e8c3030dfd3f3e3a3827b07ba0dea7e3cf6f1f8d229645288d310253f3613c839f1ed53f2e38785fd0d3a0b3c13b83a90c260a547e4c8a311c61ff27e3c2e906a20cb2795c809105d3b2676486f285931b0439182351e560b227e2c21718a93f0e1268c7c9f63015c7d88088906f3b0c41b48ad915a238c42f4fc18b1615ba7dfc8d311491ede01788e50f6e027a3d2c8e10f4a015a4b4c96907ca261a7dec8a311c623ba7ddc13d00c93ee62b0856503cd3ede1f28a1a9f1f21fc3e1c8e50f8523b60a38f8e91af23b446b86f292170e941d3890a93773ed44e283a513753ed61d383af149d3e5e0f78f970f8d3ece06381f68b1312142c44fb19f261e8a7d7c7df03ed3eb65ae85c1164d3eae2df85bd16452d1e5a38b590b8e2de25a3c5c90b9a2d1a7d4cb871696174c5b74fa795fa16f457b4fa5970a2cc42dd8b689dfb04fc09047af9dfa1eba7d1c8e310313e8638788d991c62364379488391c2220a7cfc7db1f3b23943db4f9b83de3e664418f9791c21f7a790c8af105d18b639085551e4218b27cac8671f27239c3d74f9182923e3e06d80649f1b037403247a780ae1e9c44247eb91c21faa7c5c0d300c93e260a580648ec31d243b04f8786fe20cc2d54f85869a0d14077813d024514d67b485b70d1a14d42998f83850209f40124f81886e10bc2a44f7f81ba145a754c15f076e3aa27bec30105fe3cd2419c8331072224a7bdc74b0d921dba7b3c7251ecd1d6e3a6875a9ef31d243ad4f7781b607f243bc8e310ed3dd629385b0917f1ae42858671117e137a7b9c0df00c93dc641c88329edf206c457c8d3115d3c6e3388f1b105d3c5e3a383e11e2d3db676188e89ed71d1c1e48f1690b723dc42d4f238bfe3c8a7b4c6830df216da7b3c10906613d96230862c9ec709bc1ba4f618932130a7afc49d0a4e16da7aec74f1d3e0e5c75082ff06023cda3e7c8e50f9d3d6e3f08f598f4e015a74fc74f0d160a0c1428e9e9eaf1f7c410c8e110413d56136865c917f22fc476885c904b226c4124f538a42155a3cfc79f0ff5230e46186709ea31d3c2d986fd073123ae04d8d7a8f2f1e5c4754f4f88a6130a787c15f1e1d3d2e3578f4a9e9b09fc1db8f4b812a0ada444c8f711113aee1dd874f1d753d2604d8d889e8f03bc0944f198e9e0be478c4f0f8e9e0be41f88392900714a429580248ee71d3c3b942e19e1e200a16ec2e100c20b723b9c3f50ee53d163a783f50ee13d0e25284a100493d06237850509fe034c05646318bfe18c279fc4991e5d3cf613382610c413cee303860b048522f63cf88bd0ce1224633882c5117e23b4402479b8f36224279cc0950571222e476888a9e6f12a425380249e6b127c24d80249d833b044454f338c12182c012485791a6215a798c16d02de0092797c6af1dcd20ae28f85bb0b45202e30286a50c411e6630286a91dcd136e2ff882b105e1e5c3cc88051156230c165863109b619c23cec79d10153cb620a832c9e5718bc794c8071e4f238c4564f2584f60b121b7c36f0ce13c8e23086309e4322bc46988789e3f035c1714f1d8ce2223c78dc8d311853c661f883909e2f0bb41bd4f1584f60bb41c14e798db61b5473c4f1384f60b4c1624f1191123c3e47b88e89013234c4044f0d816a02cc00c805f02453c2e0738104848300ec1204f0988120d62783c35d00ae208c3d3c8c90f4d3c1621784728c6b00ec31a82429e070984101822c9e030ce41b54eff8076098c1204efd91ce1f720acc52d0b65055e0ac800902ad3bee06081ec81d703b407586fe9df30bcc1c84ef785e20d1a77ac55b0dfd3bce07b85410b5a14da778c14300c93bbe101822a9ddb181430484569dd7098c13082b29c3b387423e847b1c3d387671084831c393ba627b843508e111e623c847708ea13b421784c288f313dc23c4ee78e9e09fc3464ee58d9612643464ee38076099403245678ace1bfa770c03d00c9389e36b86db1c4d3b7e15482e49dbb181c76dc74b0dfd3b6618d836a8fd3239c3f44ed584c23b5276bc14703f93b5601d82030489211e47288469da720ac47687d49da31d0476785a706fa2224372879f11d21d62767c741105220c43cf879b11d222442d285a70dc619943ac41b187c6026c0d8475d8e921a943ae4ecd9d961d64474879f105223541bd866d0de53b2e33086670de60dec764c8d911c620b2763c05f0b293b1642c86710f362312761c8f710513b063cb88f89d3b3a742dc4eab8bfa1c3c34e8eaa8c3f181430f4ebf8e9a12742db4ebd8e923aee35587609d73053c1c14eb788a200922efc74d0a5a177c25185b09d6b181422986249d6723e4758c8ed10553abe175837a9d5b17f4755c2170c293aa613f83949d4f1edc472886486df23b445f436d86de018c1b64ea58e8a147c2de85a29d471d140a7837e9d4316dc37e83969d3f16dc74ec5330a6a009223cc43508f13a6e02f806305c9) (q (ReplayFast.packedGroup 6 0x42262ff872311b1421e1798392a10b1ddc5d04ed98d8e3b62841c2850729420604d86c7058d3d6e7ad81eca0ff018c2cd507d8d160ada7a9c1090e4a3d4a83dc49501361b1c270507985da0df283bcecf06f941d609f8126a0e70c24838c8150de541be24c85f4a0db0994123506b8ce61dba834c66f0b55419e2278548a0cb017c28c5023876e408a156c2ad0d19418e09d8120a0c3089c82fc6a90c49417602f859aa0b7127482550598d5a415e1e18760a0ab0bcc37f505384fe3be2828c14700c9413e2198454a09b1b243b6504b8d5e025426445558e6e18e42bc845f0aa941263208736a087194431c863d0ce63cf679e9042a08f05ac7ae5045840e08a2821c24104061882820c45f0c7d40fe2178470a07b21ec46047018e0214842bd8f14a0771b2431f863904ce197a81cc5250a9140de22b8548a06b099c120503382860daa818c445108a015a817c6a51ef13c562218f14a05b01d4056502b81de40a609e8120a04f052c2cd502584e61962811c27f072d40861d98396a03f09bc1b545a79e22169a80ec2171d71406e03a80b4a02314948084f0d8d363c3278ac5bb1e2a20aa80cc2270645405e47c888b10553c467888758a02b1a843ac50138a4e40462298548a01f1e3c3dc500d821e1f0c3c94f4f8d4e3d3a805c075015d402633c8f78a00f1a9c229861ea003034c0594fe990c2223a7f1c6ab1ef13ed629085bf1f63124c2d14f878cfe1db2783c25b1e0d3d9613886589e83147c79cc4950b453c5629e886f11193c3622186109e131a643ac4f0184f60e0a779c6cd0ed93b7e06880b29db309dc45d4ecd885e11d2765c36f115520ae249882a9d731c3c7f144db8d8e136a757c6cb1e813a860138fb08a6b1d3429a4e9d8e8e3e1a45fc491117d23fe3a08ecc91ef00dc800462d8bfe18b2476c74d1d39198e3318eca859317fc16448e78e423d92472c25b1e1111e601e847891c71d3c75048e18e8e3ae246fc3ad1f6923763a68fe891b71d1c75748d584de23b2469c13d1e01234601c8f0c91931abc79c48c787ba3c52415c7451055230e2ad8ef2916f09ac76c48b581ae3b7a1bfc74706fd18462fe8610843700a410d421d8052087210cc0290431112e015844a888f00ac223444580561112224c02b0891021e01380868107009c0414085804e0212044c0270111043e018810e821b00c408641138062044a088c0310221042e018810a813b00bc04e40a1805e028204fc02f013d029601780a4814700bc0514239806608e211dc033047508de0198236847f00cc11f444d8056113211ec0330479119601a846488cf00d42334463806a118a317c5ff0c5d1f9647b87e4840323dc100401191920042420c8c910811fd646487f48f6723243d9489f919222da406c8c910191ef646487bc909b2324426479191c21e42425c8e1116920fe470883e8fe723843f947c791c21f1a41cc8e11095207641c881c902b20e440a4801907220023ecc8390fb121ee44f887a90e7227c4394859913e21623ebc89f0fad22ee46988c29147234c468481191c62042437c8e310dd227647188a2906b20d444e4897906a225a422c835108922e641a88ba910f20d4443486b906a21aa428c83510a1226e44d88b88fef226c3fb47ed91361fb2462c89b11fd1e3e473878e907b239c41e47d191ce1f423c6c8e50f191fbe47287ee8de7237c37948c191ba1bca429c8db0de51f9646a86f28ce3231c33847ab918a19c23d4c8c10ce1125e429849684031f9410040578f56015a3d1c7a900ad1e863d180568f271e8402b40118f2600423cac79500211e463c880108f1f1e3c008500588861a6c38684b901020ae4108861491fb23f43b4437b8e8e0dea1c1c74707050df63a3837c87031d1c1c047598e821d623b4c7430ed1169e3a285a68b571d142d545a38e8a168a2d2c7450b4916a63a285a88c2717f430946158bfa1852273c03d09cd3fd601b8ff49dfb00e477e4f4d8d5e3d32754c74f1d5118d61318634a00709841204f3d8c0a3cf2782c03d1e093d1e01c8f4682b31d340ac4ef98e9e3be2774c03d1dd13bbe1308eee848700ec121424580760912124c03b049111d601e847488e700f42394471807a11c223bc03d08ed1dc63a587708edf1d2c3b7476d8e961db23bac74b0ee9091e01d82468b6b1d342da45b38e9a16ca1ccc74f073116e63a685b88b631d342d845b78e9a16da7bac74d1ee91d7e3a4875e841f182c107443b8c1210ea058c037016102d601b80b48c7f181c31f41238072048a092c039024904a601c8128824f00e409340b3806e02ca056c037015902be01b80ae824300e409046218c0a1882311c6050c4518f6303863c8c77181c31d46398c0e18e21c8c74f07210e4e3a78392872b1d3c1ca43978e9e0e5a312c6050c492b563a08ad49ebf1d347af4f698e9a3da279dc03b1e751e363c68010a00302b403b80790d193ffe23a8609086e1bfa7fec685050a0a0c37f8ffb8a5e14c40124ff98d0a1a0c03f8f329fef3fdc70384231bf13fde21284271c95139e273843508e53fd603c80ae95ab1d143a38ad49fe71814310873904d63faa7f7c69d042e0a522bacfef007a15d26eac3651ba93fc62c5873a9fdf15d42b8843708e53fb609f813d0e753fae39b873902960daa7f4c5270dfd3e166d1834d068a3e1408c8dd586c6) (ReplayFast.packedGroup 6 0x2b291ac6050c1644ba919c14306e548c612c8253189948be015802918b147be26791eea45b03040648bcca4570c7c8f55229806600bc5ef5227a44e32641278c7ca44f09741298c66a43b0304035921ca44b018402f8374a44733ec36c8c94a443167c6094f8f821a3e3c2c04b178c862c5a90fc0c100d6063c90ec08324371ebc0f752198fb61f0c085521786aa292a8f5c6050c1647aa5c5d217171619245ca52178c8a191c5c652159d86203a909c60f187d4846096810ca41f052c1ba520d806a00c4605520b8df2181c30485730ae213b42395209a4121cb43978ca8a41332c43988d04a40f19bc2d452058c0a182c136822ca40709b415a52018a421692776cfe31dd947fe3028607204a3d948f351fd8c0e18242b084749f8f1c8c1e88829046a3f1a8f6c6fb0c0e182c8f651fb80ae211422651f98c0a181c02e8658a3ef340436d8c98a3e7052c032826f23e547d611a8c6ea3e709ac15a51f18f02253a8f7c0d90a2947b61218348a3d709ac11651e98e1e183c18451e7a3ce30dc2118c34a3cf10942138c7e9a0733c46818551182947963c08adaa3c7098c12151e184e60daa8efc0e900e701cc79951dd8c0a181c0318658a3b7224c7b8837ca3b305a40b28024a3af1b342f887748f4f1e9c2c051d5909a22128e9c6a90c3d474609f85650249473e21784589083210444251cd8ad61bfa8e5c7df03e9472613282449e1704e478551c7840608a271bc2c31c6d0e4617f82830721471631f90350c71470e312826d0c3d470635384510c4946fe35782b8a37b033c81648ed8d160a0c14288eca37712742d8423184d608c28dcc01f045946de29286fea1233ed42df9090a36b085c83848e78bfe239a8d9c13b024546c637e85ad1d3e0e628d7c6d509bd46b62f08774824f04f409351ab8b5a3d727d7c7a51f5d3b963038ee4a3530b5c14a4fd386ae3f4a8d3c2f907213ab62218eaca34b22ec4295071a2560ba483851a39f7e223a8d0c859114d467e13682308dc7194439e46df8dca1b7c3718fa310ee0cbc2ab919d869e15e439d519b88c218b28ccc74b232f0bc437f519584f20dea8c9c0dd03f9464635384c30996187c06c865500c9463e17a83229def0d8477b508d8d524232859c74f21650cc6414823511622074198518d8abe462e19f86fea313048c1fb8124a30f279c4f585bd13e946160d087d2a30702ec20b819103d9460609280f181e603c437f517f88c61f0642887c0a2fb06fc056517b827e159409144cd8c7e1962262c4cd0cf213128bcc2ff05060e5a8bbc62b047145d60028084a2e706340565171804e03143c944bd8c2e12f422b516f828e033c032516d863e04128b5c8510f9945a63648774a2cf037c28c516581b2145a25dc4bb0a3143de03190f6a2c7042c0078236a2c30b8c137915f84e21cfa8aec49d1ee9456e339867f099145660a48598a2af018428b51558e6a19723dbc06d0f6d454e17182690571454624087a4a29f037c28b44c185e20d1225dc4bb09821a328a6c8af10a5452e066914980e202c2892c0cd2249451e30d8458a28b03d437f514381a613c40585141840e08b289fc3350dfd44f62cf8154a27700240425139843a44de11d87e78fde1f9a89ac32703fe08ea899c42f1d9a194422c47d380d21f4a3dccf930f711dde3bb8b088fa7027c89987b882ab03940aa810d0f8e1f4a899cf9301091f3e035808302aa1f3c3d640af80e2033405751318df60d22897c269045944b6135822aa2570ba41a88308a253065c096911901ca1eec3e3810ca24f186c22e49d394be274c1d18ac2a24b01c404b512396c616f45bf51219d92236a88fc0e50215447605e80bb1bfd446e0a1831d06e94466036809ea22f032405f8d4ea22b1f1c085511399da31dc3158d04a2231fb43d14835906a1f32887c27b058d26ee0ff8218854b0a9411549b981a20b6a46fc9bb11be0e841d589b89da70f8c13d81b11da60dfa886cb9f2217442c5d050d78e9e435a885c77b1609442606780b2a20f0fbc882c6c50ed135560d08d54a2070ed417987610cf60e5a877c3d321dd44061749088a12b1c2484a50ff8a3a424a80ac7092029437617c83f321ba437a87ec3950d021dba87dc2f907e60e4a85bc69b216d43e6175839d06f943de02f82e2a1eb10dc29b50f3892612e2878ca73171a085c4f850ef82121c9487443b98d5a0ee43b05077829e41da876c0ef024543ae3bd8ba0a1d30d44174832ea1cf0f5c872c2772101438e3bd8b9ea1c30424197507787420f3483b50df87e61dba86ec6810731436e13d8ea2a1b30fe43b750d785f21bfa86ac5792091434e21e8624a1a3085c3878612a19f19bc1c146eb8dd61da2866c3a511b5432e1e3876ea1931ab43b0506ba0d61d82863c71511b1431617d8242a1870f8c13d88e0a1830d8439d50bf8cce1d6285ec2f106c20c8a85dc14f070142e610b8308a16f110c30a50b587663be2843c3b3210d42ce1798ffd1df142c613482e2a15f125436384e4a15b1cdc855c273206542a640e86f2a14f026c24882cb214b1e7433850a39ffa0e5a850c6070dfd427e33585a2a1171c2c350908aa13b1a7c596509b878e1dc284cc0710049425e04d82c8a12b1a7c3ac5093821215ec2ab50918d3e3c42847c1390241423611386209edf1c8c11a88291ede0cb2845c3af0eb1))) (q (q (ReplayFast.packedGroup 6 0x16d42d885330646087c8ec5365892a429685290809fcb08d47f29364a6cf0e7410b9195242a3f4a8dfc39d0d2246fc3cf9194a34f0ea416782771fdd437e86f8681234d46fe10b8279235144be35791bf225e0ada2d3c4930b7e169a9b2c6431051410643088090d76026c84082cb0db608cc82084e2a32b0bac1d19194a6c71c3c417882d1f7e2044309872f0611429e36390a6a52b17fc94a529b825a4a6a25dc0d90975428e3a790a2a6b31a1c9ac530d833a4c32948c47b25214afe09792bea517050c94550938e4a424a7fec74f1ff93ffe01e8ffe917f1a5445f51c1877a470299dc48d26754cd605c9334a593039496442bb84a60aea977c0bf25dd461605c9184a30704cc8c1515584e64552198c723066143fe39290fe9e2b1c3478a53618d9247129a4c47f26913e3601c8f8ca5e302fc97840878186021a93fc0bf24fd4a0e05f9282a4f7121c93d535f8c0a465a935c13124d5487e096921ea4af034492b5251869e49423e9c0b90fa545be139916ea2ef094c8bb47778efe1dda875c78721d508063018200a0af1a9c82b534789e64d1a99ec26d26794d761e087609df30ed477c528f84d64a3a956c13925594b8613992e0a5bf099c96f49bb849a26ea91dc6752475496e0e9925aa2db050c8b644c186c21302473c6bf11cd0a9613482a4a23b02fc88e51178196445a463c747118d230e21988c2916b09bc45a535b87ee475a801c20320054d668a2807d02e9469e1f991a6a63b0bdc98e4f7d9e6a3df40b18396a6af20c43cd85a8a6ab1a3c5b2869713ce1a4c82b8b689fa71c147e9507b8b9e41ea0fcc1fb03f201928e0c22711924704140827d01f200929a9c3c30eb94d4624e85b4a69f080c121534d8bde45a27c4c26f1f114bde46b88170659160e22a92f708b115fe2bf80530b054c5e1ce9316a69713b423b51d5a3aa16029a4c54d09a6118a9a3c1d920014d1601881310f494d0e129860f03fe086a9a0c63708e54cfe06984f32017074c805533d8c3608b299dc25f026e1e92003c02b107e1e940038444a67303448164ea79d4e143299bc42503d94cd625a87d2a66712b428a5331a076195a997c4f320014cb621381f6a65706449295329884a07da993c6730d020aca992c7ed0fc5203640687e0a6470834143532184e23dca03dc07d00f61a3298fc5450dfd18ce06e851889df18cc2778472a63b0bd4012531b89e64c660698514a62f0bac937921506154c5634f84930b7e12da7c6c13b1f1941563a790549dcf408c773931382ce058c7995311892212da987c6090c0e1be4239856ea61b02ec3ef87bb03ea0f6405146e79f3a1f0c04f800902150b1e35d82c68ce31ba437386709df33be433d8760a61718243028458a613033c80553078a5a17842d84e2b842e38aa316c4610c8a18b2982c5e90ee14c0e0dd81c90b694c0609e833902414bfe4428586a57f0d6c95f810aa5fb12cc97dc06925f53ad63538eb485770b0c15d52fb8172021297cc0fb0b354bde353862085430a8434652cd89a64b3297ac1ff046d4bce00a814500c9486e90d8084a5e301b493f52ef834e49fa976c4f108e14bae4288056a5d31cb42c352e79eb21f840f742bb8c5608f2158c2b10cf60aea8a2c0f722894b960a492d8a5c7043c8b58466908321042c052e182961cd41b8527388ce49cc22452df8c6e091296ec22923a608b296dc14b0b29165e0a587350b2d32166418c8501d5486690c81eca5b300547c652d7885e115296ac1c703f94b4e0a48594a5a303142588084a59f17ac93852cd88fa118a965c59f13394b26096818f1f2e0432963c27300c94b1629385b6a58713cc05952c1829207f295fc8250f954af62678516a57702e425884d70fa54ae603492b78172027a95ac0d30a2d4ace0788122a56313cc28b52af885a154c23152ad81ce075c09152ab86661bfa954c26d1dc14a9e29385b286eb09cc1ba52a5a27e04928a8c03522a14a8e1038302a543004c03250ed839e43b294fc4b501094a7602f806106660c3c1b5529b8062063c7ad529981ba145294bc43108ad4a5646b88ab0c614a4e276856108e14a4601a842d20614a3e188822ca51b2ca45be85bf17214a2e08283130dfd4a260cd9210a1db158c8765287827e158c2ca52858c36115a941c4d7033e027a940c2c30139471e13091c6a4ff135404f409780c2025c00e8454a4fb068488c527b885a18ac232527983a240b293bc2ab05b943b609f90ec89eb13ac27a868ca4eb11ec2168463088a49ce41e8848a4e31b343ba526f873a0f2c46d4fad8bd63bca7d5c43308b53e967d58fad1f493eae7d58fa4a4db073c876526b8aa20432043c28f010d3e660f78f990b0149a609f85630245499e3fb823aa4cb04b4072818f1f2e042a931c56901e6048a7fac4f91fe9498627d8470a4bf09340ff821ca4bb09cc1358620a4b713ec805525989f640fa92bc243003602c292ac02b090a3d62929c06d01394946925840b196949369268c8308423272927cb010c862c0a926c417083631fa925c417080a327a924c0751e6544a605d9128a4771a1491d51eb86c247aa923c039007644c2922cabf24870f841e78a88a48300e40778f3302ba048291fc3cf07ce25d291ec0bb17e148ee15c9235056d48e636c8c42a463191c5864b3f8c862cfa7e1d2311f86319291bc0cd00e2) (ReplayFast.packedGroup 6 0x17f45944d699bf636b40cb8d68990f1e245d08789190e5134a13942f28b60ee4a29545ba84e0eec64354538a3e1d1438190df0eba2a945398b8d21e227c438c85fd075241c2a26cc87284e0ed61da875ea1cf0b3c87348918bfe1b0411a8890990f1dfc643542d8bae2dba643cc8728994f469378a388e5317f4417882d1f7e23643948610990f50aca2994270e061d1ca2d8c87285e147c9e8942d05d61e2455283c313e23f344168831218e1e6c5ca943510554f4675d945c990f0e6c75d942f28ba4f44a1683c309261d1c16e87891466268c4f883cb24de0b3c1fb935b0d4620bc6438ed916a551763c48b2ca8b7514ca2cc3c1284d515e096921aa7a30f340a78e4d10664f42a2ac8310f3620aaa29d42728561d8435686730eba1c0c3a394530f122a944f88b81171a1c641768fcd0a3e17f476454539d761dbc1fb878913e22e045969357134551464f882cf1465513e4ca8443133d3c3e1dd8f0ea82f1d1c7589416a88f1b14a23544d8f122e82760cec11e71512e1ec8a10a887510ca2585d90ba22d2aa25cb870b9e2d62a24c1e703c601d405854478d86289aa22d44514ee0ea44fa544587560eb44de5443935226742e68996a8831ddc3c28ba6a87f06242644173879e0f2c51c417182e605c4799543d94220f5c4c4543b8bc21dc2a1cc5e51de550de1fb9304a86b171482654258bde1dc275dd4250f0a1e245cf8ebb15b550ce0af85f4a8571e2456d54258f0a50aca1286ab0ec240bc1e1878913e229cc5198b8d07964d9aa18c789134550be3c48b80a85b1e24539542ba84e50a6355935ca84f1e14a12c789173d508e1d99046a84329ac5b8936713d1507e4bb899f26ce257aa0eca6513ca4d9c5a753d1a7a243e4500541b8bc21db2a0cc3f70edd505e33688d6a82b0f2c1e6896a9b0f026c2ea8d86a7bb28449ee8acca82717a4a08c16126a1386e6bf8dc3032e386aa07d39105b53b9e24a814f079a173c74e421f877a0bcc13f8ee71192087c7be540b87ee502a9e3c14f1c9927ee16b82d31365155e083855693f327e432289fa80ef01dc2825311a78e166a31cc6c90c713b167629310a81b0d5c539540b8bde1dd29abc279073e0f349ab54098be245a29d5c6052755501e1fa9086a7574154179852f21464eac0b382231ff506a60ca81a91c0e35cc06788f6a42f0fd47544f1586ae485a708c51f1e29346668c8e1309623842a02c3cb12dd500e24e84c8a803050c08253ff82d60ecc0c550c78bfe431a9fec15f07fd421e0af9086a6e74dcc9fdc6830dfd4f86176870927c14fe61798ffd20414dce17a9372a7ef0ef480c53f58e121d049f9c51d277d19b633686ef06f54fc625185b4a7c314749f053ef8c1e111a9c5c5bd27154fb60c7921aa0430bcc81053eb88864c42870c72521c14fa6221853ea7cf124445d53e58fe608ea9f1c6c711754f8639288fe8feb1fd43f053df807600f431f4237846e1fd43e45325a64a08729eec2cf21c94f6e1eb9080a7b33e54286462f8d6a191c38a862e9f3f3e7c0f7521b80d6030490d486990d220fc22353d7829e4e629dfc5ff277d1e563fb87949fa300840118fd0a7ab142c98853d38e8e0bb47e687251d911b3e221870d0bfa124c2dd86951f7e215c45d8f0d0d9e12da9e8c3cb04f60dfa8d0d1a121e53f4e351839d0e06085c2218fd3114a18529e7c5ff0d7e22ea9c3c52d0dfd43ce2dd90f288a3008c2289386a79b0bf401245a98b524f2e337837ea77b1c0c9de53c988b213129e3c0630cbd4f1641685a9278719ac46c53c1879639529dfc72111b13ca61628f290c5d4ef62ff871511814eee28f86bb04f61d1c34a8e4d274a1ba437793b6a7731b2431d53b78e8e223444988d91ee219b41c14e4d8b7639329dac14f1d394e962dd849327494ece2198a12a763053c24a8e9ca75f02bc0c55389a71205d29d6c0e902e94d5e28f814f0b76124c9ab8ea2a7571154312535fa0c2413c9af4a1388aa41824c5c6950d222cea4b6ca1313160f2c4b653a9804205d29d3d14502e9284e1e683d7142540162dd9004a74b3c7472653a39c06373c0d28d9aa74342049cc939f911620129cec6a311750b6e13782da9c2f354c6cf81ad1c2d4e6e07793009c53356c6d381ad1c51414e1d89052a733147c2e784950b554e5e2e7882aa72b067c69a539180c2017c1b94e39846a38e297bc5ff0e4608d497b50058e1a110c9c88e4d8a3e393273dcfbf10ae4012726c4930b51382673d8e4d083638229c9c7e511414e468d1861488b719cc33f84c2886310c422d4e1584de0dca6dfc6510c7535e66bc8e15032e36fa75bc6a70c3e3adc310538d88aa4e1a55bc18f1c0129fe328904313ff1884311842f0d4e11524dad38d136a27fa526ca4d14fe0d4455b538f828a0412715c3a91c554e3616b82cf148929361ab835514994e2e28f85a8887310e429b4f519ea21a2c2da49b585a626d29c4c01d0a6d23063a2851f11ad21ee39285ff08c24a54460832910f6156275bc2231d6d4e1e31291c3045118c64578630a70b0be41f88398a70709ec1769381846a4dfe19682c526fb202440d537b8d820b4c7f25379a03602d403b8396a6ef039c09153758d8e0b3c13b9364a6e71bf417b8f370b714dc635784caa6df12747974437804610dc9b0536d82be4dae1799022a6d34da437e85b0a6d3)) (q (ReplayFast.packedGroup 6 0x23860d48077151223846c08afd19b217a49a68a1b16062c141ee82350c8e3a447228267048d36060d4807715120bb47bd8b03277a22ac317cb05143608d431748e1835201dc54487190e06263c1ef88e115fa336496791ad0bc22bc450d867f01361dcc80d8d8099b31d1c0d487270a72164c66c8afa91c30f7c17687470a3e053c92b85ab0cd719bc3358ec911c133660d48077151215ec66c898f0bd23a3c1ee8a1a99b30bb42bd851d0e321c0c1ef909319b240f292bc3df05da053c9db521587c6236a883ceef069143fe34882d121a2436e7e48feea18f1df45855057a8722bc27c3c21721a23d1e452830c9dcb0bac13c821707023abe90a830c9c330f9c8ca4de98ba2405c8834dc1957e361e1dd875e99231a746484cf58d2e1a544ee4c9185d60e8c8ca821726c52fbe3be8b0480ef01dc3be8f8691a31d0c2ff86bd2349056676188a080ef06a4585807707ee05649828afc82b306a47e98077160a05647878abf143609ec9ad8af10d721d1c38187270a72147c24a862d0b262bec2bd87170b8e2344a148a5b05d646942fe8b0126a6273c16e82d1192123465828af115d6144c285882b19ea3d1a316c3f72849056634b86950d22273c5759057160101de7e981a90e061c9c29c898f11a20f1c86d8a1b0e8e09ec03b859315f6147438b815915fa2c142478a5b05d618b40a68383105a23642fe8701a05e2c02316c62d0bca4fc2316c1a914361aec38b857b0a3a0f1c4c7870315e21754380876b205e2c042fe862d10a6410458147019b0e16d425480b4891f0f043af41598e2e14740d487030b9605641758a5b28520f04575870104eb1d745804159829e1d1c86193b7105a4f0c2d540778352234450d90db04f61d1c1e3898f1fa601dc57e85e10a5a09d498385df2376056452d848f15e22c145758513029a406c17586c70136142c34a838317de3c6a03bc747078e06a44c789290e921c0c28f814f160a495c9dd8af115d61b342f5942909321aac52d82eb218620b48638b0308de3abc03b8ee491a306a47e988d1157e35f61dd90de91a306a450d8b05131e1c0c393853907c64e342c98afb0af61c5c87f8afd289a2bc404d8d7d203623440598de91b82033c0c78e18a1ff14741f1814f0b9643fc9dd82eb15d650a452d538da59e2bc492b943b15f9495e1f1814f27ae4eec4498aeb1ee250a486182eb14b543fe3a38cd9276e23642d5882d219d3f4e0d48fd3161142163c19084a1f71b1c24888bca1b70fcc55f4f47a176223a47ac14f0b7a3a8c4188f710f3623d47a350bb892a4f8a852c76f0ee21b342fa4fd38f063e1e0d48b049e8f1d64332938a9e2b1a0415b4ebb82d212a42dc4ead8b92266a741c49d260d3a0634888ba9cfb3b0c85d4e5d84c6495a6ddc8ab0c5d32ae1f190da994f2cc45ab850b173d20d641a8a62835306a482c9426990f0bec9e64a4b82c21ca2345c68b2836058443e43bf8d5a0efc3b0496da876506c1c4887d8cfe1dca41aca730a1629922edc8350bb51a2e1fc943a8bcf128c2f34275a8a61a0c98341a983523aec13a868b07760f043bf902f15c227dc5998a791fa62e4a2f3c5e70b691ca62f181588d17510413ac27503520eeca13427583520e6c64387030e4e14e4345827506da3c541e284310b261ca44e38a5115a22a0c28e857b0e2e32ac6539071042e40bc56b47298d1609d464387271e2a10c443e85390b260db44b681611e8e1ca44e1895f13d204242bd8dba92db321c7c385b490fb3c5464385c50bd225b44c48a5115a22a0c1e9810921fe0ba438b832f103a21f24b6cc870bd217140d4839b0e061ca44e1895f13d21c641e482ed21fe1474a0b88748e531c9c29c859303520f1478a836d1d761c0c81787290a3a15ec653945b27a6292c7e98aa08e532a6c1e49420862b0c5437f468b83521c0c3458729078a25b44e389e9137a1d1c28e871705d626cc937882d11b217f481789ec92db321c0d48729078a3aec3818789286e50e4817941512da39f444e90a51cb939f6a0a8807105a3a048ca8e7d059e2802740d41527ba262273ec82d100e507c13c941d232a4f6c5004e5d8d462b5c7568a5092db2b1c5319367165123b6304860b23b23da2394c1a9078251740d483c10736321c75d8785286e50e45988adf146e2d5c4b689a70d461d1c13c82cf09221b1c84088050cdb3ac4336836e8d1710c46434275a8b206a63af9441035251143948c8702d64084345827521f6501c3b98785083a254c5548a37134e2ddc476851d0b8a17948498b5710f2379640493da8ee714b42f085b888634c1c33f941a83535104a2e87270a7206a42c990fb0f0a28dc5548b77059e0d542bd8e5d281e3a020d4c729190e05ac8bc90fb0e9a3aec39385390a5a17842dc86790d1619fc34184a720421dcc1b68f15271a3a0c6f284310352513c73e50fb8ebe43eaa2ec78513e943ee3948c87288205ac87d47298efe1ca2a2dca8f164a14749e954538e9a14b48cb47298f122e843c4942728a62b6c3ae8789190e3aec381874713e22a945968b8d0d460bb47e684430e5214745b987610ce6506aa29d4270f12321ca1b941515b6321ca1c875d0f123aec852c74713e22cb45c689a314662d4c3518279092217f416786c7214951362f29270a87b3b0c8ca5415a82a50f29bbc13926ed321e3bf8c869b5b) (ReplayFast.packedGroup 6 0x1ba437788fe8f57181c302865a86f72c1ca408831160e0b6c56e91d7160e1eac41882db15ba0efc4f98279073e0dea3d5cd53174a2e743d5947517451eae5ce82db15ba28d435d827b05d629d43778747077e27cc34b87ab205a50a4597502d8926124481651d794ea49bc51a51038b7e1d62816d47f16a910d631f843508e13a6e1e391d69c5f0f747e782351e560b121b8c27306e1385e136822a85070bfc14183989b6f2e946a9cb0712a31e045ce42db960e52044a88aa7160e0b6ca4989f30776354c3ae917914ea0db45c7822f07520d4410b8e2e9aa70b6c8814951960e0b6c86e8d8728810b6e16d816b17050b6e58382db0776520216dc2db160e5274a4989f3173a0b5c4a88a7507520b7472a4951a92627cc5838b9d05ae527485a82dd0cf639541d6876117450b6e0b3816302be2c1ca4b8ba50e8a5274a4989f312a20e3c1c4838d07e62a9c51a8277059e2e7434b817705b60ea41d68a75174650a4597849311222e5c3648edd086e0094a39820f0646099491942db93e62c1c51a82cf134a354c16d902d26724e447fb42db85b64c040908e9b1fed0b6e2128d7327220b6c6cfcdab032e359a6b9cd73032e36da6a9c9f3160e28d41678aa7134a37e474d93390242354c70b8d9f013604245aa85eb16e94de613b82cf112123ae9bc88eaa92f361ca4b549da93a28d2791c6bf1e45527658383d7134a0f645d283d1154e057c86e549b8a3616aaa4cc26706955256a4a8ba4a92f2e8ca4ac7791739524ea3b83b917455206a408ba2a70f1d349c3437b86f628d41e58b06a35f1afc23085ff0f520dbc793885d235e239aa48c3e31469523e0af9020a8e7088c77794730c754f5e364863927ae18eaa46c5ef20993d162f78f449dd73bac1234b158c92191458a4f498b9e3d224ddc1ff226e26ea445c74711154dd61eb9374a18714840a785aa9117173c0a78495290620bc44787d5a1861bc42d541b1829e12540d887d511163ac42d586f11e014d369a6888e9b771d1c6dd548b80ee2daa984c1b9261152261fb8f7aa90f0a6406182949eaf3d5c1ac54858b9e3c5a145c66f05153b162218ec4a90709ec85d53b79f5a2d528d0c5cb16e93c5e7ef85bd1e2123ee9db85aa8a7f147c22185bb0a7d1bae3a186c3092222ec41788fb0dd60dea318c443234242da119c1070466156631885589d931d0c1768ec91e2d3b0638f8ec0a9031e1c5ce547fa8722e0aa3ec643059151c632188e6a72f51c49cb547b829e39344478fbf10ae4c52a3cc5c11e1a3ef43ac5477973a51d63c38b06a7d3147c9f4446b88d6471298ac4431e1a1b5498a547384da197aa38cfe920f551be74d8f7685170a2c25c546d9056468c85b546b894617942d854698a0e416aa33c58b0be94e9e03d93a6a8cb01d40ba54638be23bcaa30c3f70ee1517e1068302a8bb14942c58570a8b717bc3b6545990c213928b1c7c70fe6458aa27c0690139513613782e2a88351045d1877b174951261808398a84f035c17251b5875246d2765cecb10512c6e11a8b1a9efb1abc13f83b71192025422982211efa132a8b4d08b075e085c8b488eea84314842e38f38a83f3e3c00187a6a83b171c8485415892622eaa07c80b238e18ea9f8c9d5042e29829f7c48727dd11463538450a5df01b497742a78e3a0a9a85bc70d216d3c363868f0c93171a4c4c550d18d3a43428b7c03722dd4a3e103928e83cf512406881e6865b0bb41968fcea7cf19cc3b64f1b84f63c6c7e75089a1121ea29f1c3df12dd3a963ba86730ec1198628f85bd03e61d64330866511b2223475250738bfa41ca9eec52d23754f6e1fc8770a7af400c4ff4ec589223b129e9c0f1024133661ef8cd89f9f0bb47e75073842e41ca9e6c27b06f54f162178456a19f3ac444590ce93c31a544f04f8f82623e3a867d0cf0b554f0e34f93e6a77b19fc26553bb8e8e09e434b88baa02f405c3b44ec1a6c6173476053a58f9604329cec54b02a94e368178b0e8eff1dfc5825369a05e2e329b1c6c30b9a1da2804d0090b690a9e36185d30ed10a6e14d82a70d194d6e074938ea29b17fc8a68828a69b22bc41450e5811e05740c54fd385a24392317c08f093e13220d4c139024901de0d480770c5e2a225f7c49d26d121f604d90ae8c5f06a47e98bef0c5d1c0e43e941a8c5f4d341cd8fd303522afc176862f078e1c0c1e183c1139e296c1a99195105a204418482170e014d363af8fd2a1f709ec7b64015802a43ea66cc2ed0e8a053c92b93c519b14c1e3ed81f09edb0dec7b68758a40f006c9b051ad84f626ca8b4c811061143ee02d81049b030fa42ff8d80a17f1a8c9d2446988d210ea842c777210a2e9a853c039006e077a84fc6450d3a3e1a196c235105a3e8c1965093829e2d2a81eca8307d628420f9c8ef11d22364444909e83e307c402581f290f71afc43d4f2187ba28e2748c0f1025118c631888788f2f3ac43cb90bf06f5231e4638f2110513a3e0b085e69c8b04f40924dbb84f643ea6c0c235214d3366903838297df0ddc6e0462f83522fbc3178fd3077641aa1cac3bb02be0e52317c1a90c5e2fbe5f78b0a91c31d1c13c8491273918be0d4807715122afc17688e10b8a45a4581862f15f650ec50d8afd160a08d49de8dba8c5f06a447085c522d22c0c2ff807715120bb43a387190e06147442988af0c5d)))) (q (q (q (ReplayFast.packedGroup 6 0x7b2162c2c514710ffe6008c170c56302a162c60705ca182c12482c507f631bc11a948e858b1a1437d8be907fe0e5c9528917058a08d43038605175a1bec3428397141a0ecc8118a7d13fa0d4410b8c50858b245c37d868507fe0e5c5f482cd0c0e182c1728249141a31a41a883b32046270453e8a4d04ee1b0416288071e4e20a43208738922f0b9434286fb07fe2fa41cb92a50c0e182c124860516262a3462683b320464fc21ffc6070c160b941248917125e2a340b783ff18dd245e303860b05ca0924506891718d231bc1ff8389037631b420b8c32922f0b94303891726252fa650682e50c0e52bca3c891718fe05bc1ff8c9f191246f415f8be898ff181c1729479141a1a1437d839907fe52c463f8327180607048f354b18df61a141cc8607046a283415f82cf13fa4dac53e835117c607148f354af8c0e182c172824918ce2c2c303860b05ca0924506842318d14e0e39c8b1d8c0e18147b249d58e461b041ee9382936b26d44ea8b1c941b47d47768a0ca94f529c67553d7a7ae3102a56c48108fe3412a55c28f1d41529e680862b18e94f5e619862b189547269be8f0a92b3181c30591c8924711cc66f49179246256411a8916941b182c3028a0d04d6529c11551f5a9422c2a506cba123ea2c2c1378a0d05ca19d43c38789174e0b6c9ae8feaa3eb2c2c8fa8a0d136a181464c93d7172552a69098c4a82df05b40b78f32a8f32a3451054738e1a51e258dc6850df651ca546cb1b1519529e58591f5a0b252827e3c1c51dad28367e3860705ca182c139824523e925be5068a2107a625baa52cac507ba2a32798c2e50d0a1bec3058609141a245c51083c9142a3cc41cc4fc785ca19047e354a385ca2aaaa47c60717353f1e1fd83ff05ca1a14303948f1f8d47d65858b9b14722aac1e891f4a94343ac5d3549f8c0a181c8124fc7961629e45cd8a391f8e2aaaa4ec6070c0a195a0acd0d102b24652a4bc2710f554926302860b2491525662e8bbb09623162a49cbc909663382a48cc35051a30eaa45cbc5197212c466054798d3251e2a40cbfb17b2065c60c424384ce090aa3fc08d057151de6188c37060e30eaa3ac2631e7551ce9898396a46704ec919544198aa320c1478bc4a7f7056430853df97b62f8c20b8be6a7af313c3078c8aa79712fc22b53b78c0e18242b28474a723151c9854fc5875e3f129c2c6070c16478c8985213a42630c29b9c18302ee3fe2934c1d71ff147fe01482571f5d40b63418675205947ae13692a9099947760ec926885cb4774303860523fe195c8f58361211e09cc5858ba1172629e43c38ba720b227dc17282d7042e313a8ffcb0b23ba2e84302860717262e6c32187870f122e9c16d905906c247ac4fb8a79042e31928eec6fb26e64774847909b068a0d2491991ff16154dce33a8f7926e5275651082d113a94df60bf80fb03123fe29b9c73917494d8e9268c3b186e105461a52a58c0a182c151924984d208aa911d2231a1148e66259239186948ce0e081fca4130bac3878279042e3fbc7f08308a3af31843078ce4a3431cf490482daa1ff03bc924509b8c0a181c1338658993f327c64484211879423e3028607201f018432c5009a9160b6a3bbc77705b53ff613b90fe974b42145d24285850a05bc9c24f3d80ee0b6a79ccb050ef22c221f8c2f907e2368c7fe8f2d82be4e12792c6a90ca21882791c58b0e6d3a6e18e836a9b6f14b46db4e2f8d924f7a6f2c265048136de01c803d0aed2e8e807809e973b36fc35486511e792e5e32893d6971f18242394b838f0a0b6a5bac14501ce3c2c2b1854325492d9e193823a96ab039c84748ab8d8e0bb41e48725046a1dcc45588b11d621e7440e8fcf1e5a3c92597cf6726fa0b2a583d26f0f3e469a56ed3cb1da12a9e1e685cf0362125413d814f1dce16ac20d8de5111d27ce3608e2e934b22243768f3891c3149ca3547738e423c8a2dcc74d27f616e21bdc74d0a5a17849b9877285b70b6c56e837b134a2384a3b8ba320b240bc4f98b8f154e2c1c175870f232a085c7574b07a8ee4d8c5d14aa787361d7a53ac71b0ed128d62d6876c91c30b6ca488adc8ea33da43a685b7094e12a42f3cc870dfd0dee2f3837b17461c2c3848a7502062d9a1bdc37b170605848048b070bd223822f3c5e714ea1d442478ba28ea352541bd8b8302c20b6c56e85e9286e50e48268aa716aa28d45cb82ed0d8e1c8c11a87510d162dd23a8c37b17060b6c56e874708c24a5428d85b28bcf0dec5c182db15ba2c1c1ce85e7174a17a4a1b909b209a2a9c51a8b9706a20cb6391832c8bcf0dec5c1816105b62b743b183cf0ea22e8c52590590bce2dd44f98b5512a3465475982a691c325445d2437b9b6e51dc5d182db15ba48cc35686a50d5627cc5c78b9d165e17f4249837b16aa23848d089a51d36475c9dd882f232a4d8e2478a7491c34edc1bdd477174648cc3558b2f09261a945c785fd05b62b7435689f304f22e74339837b0f361ae4470882f26c62dd4a2d89a5029e173c2d586f129220e0a9b1d23328ee2e8c3528b8f0bfa1aac59782db15ba1d1c35689f304f22e742e388bf08be118481d8b969d0317f4740533984f642047958ea2a3432dd4290837b0f360b6c56e814f234216aa919d4771ef22e8a8ebc6bb146940b604784ca8ea31d44a204d538ce24d8a47fc6ed0dc2) (ReplayFast.packedGroup 6 0x40b48fe8cdf00e22fac978912923de33822ccc17f02fa057465c8bc924760a444af435f848a1f3c2b18c0911da33940a2854b1546038c5898c3f23ba0d7c09693a486bf09143e78563181233944768b13187e051455180f9136e16648fe8cdf0d0619d430388251246240c7d28a9b099632840c4859b19721c9c1af4b138d0619d45f44aa38cea3ccc082902d26ba3e924dbc599048a1f3c2b18c0911da33948fe8cdf028a1a0c30286750c0e182c3048b7f19721d844db89031f4a130c81684cb004a060c06c80950b36038c07c8c3f00ca08bc3938a9b171526de12287cf0ac630245bf8cb90b3247f466f86050c0e040c07d858b1e662a8c54d8ca118fe33a43158c711e0629f462c8b13136e322a63fccb90d0a19d4a4b920519160acc62c89b7851a0c1c4db4a9b92b24b8463f8c708b3309143e7856318120c945bf8c9d0206166454d4c9d8cea09143e7856318120c945bf8761197223b467281450d06181430586091f4a130c81684cb004a060c06c80950b36038c07c8c3f00ca08bc3938dd5171747741258c5919420c1c95f4b7f830a05fc0c48c3f184a2f240609264953732e434286fb0c0a19d46508349270a3c0c64582b318b2266e14683071379240e8918b988b3309142c5860722aa33a4142cb8b05b509163e78607048a4ddc1428c71120647f40a2859919be44c48aa8ce90c56266c476859501f62dfa4cdc7cf120647f466f828518e209149bb81450b3244c4303915519d218ac604803700b2241c5f581971939240e12293771812338c54d88ed1ed200f40bb8cdf187e15448ee899a8b3309149bb8c090b3223b47b4817f02fa05dc2ca8cb9179230fc081924923ba48ec48145998f9e47f466f828518e2181c2ca8599129218ac8fc8ce88b331f3c8fe8cdf050a31c408180fb0b324b84674862b16ff3ccc8168ce50cea181c7bc8b7f165616fc5cc4599848a4ddc60480fb1e6640b43e785f523fa0a146388ce519420c9c2cc921d0e7231a684785188b3319f4341850100e2524c5474285848a1f3c01d88ed153605142cc8959122e0a1254dcce50d061be433a8549153630fc5f4c183030a132c3b08fa495371be41229377181215246718ce50f9e19d430391dd133226744cd85bb0aa2265423c8cde8b3319f42fb8599066e1dba2cccf3b04ce0a1639c8598848b1f3c34186f90d0a181433a86070c16091401c813901ce070c936812503b607647998c3f184a0c941428cd117d601fc0478189011a33942db8cb90ec20de42028fa515b2040c2a4822f23fa316466f8a9b06763284099918304ae0c1c7ab4a9b8df6181c63883450c56455467442458c0e182c3048c091226309463480630286051423a8ca123da338c66f82450aa231c41938a9a92271f3c37d80e9141a05740ea8f3317d6334401d8da318e22fa4194891298d34c1c3e786830d0a1bec33a814d18d2060c0c281c7039233942658cb9072e1d846688fa506f203ec4928ff898d30534983818d0f9e1a0c37c86850df619d43058609187e04b46728c69031232e41cb87611cba3a6c67084c31f4a07bc07d85490fb647f47ce8cdf25e22fac76ac03721313a6e9328325025a1f3c303934b19be07bc96487df0aa22084671921d0e4e0d7c650922b12b21cd49178fc322a233a21afc325025a181c1938417237a31c41af8ed5060e316272ec6070192031c05d8ce119162fac9a5803703ba13cc66f932119a23974674837918e218ac56c4c69987e05345e4818b01824cb493283251d3632841938c6918e13a6e7988c8b04de3a6a996d21f17914c1e0b08f68a43b05142cc51dd831e065c6128a0d17d52e2e30286071715339e0738f3298a3039c8ee49238cea3de23e7cce719ca248c612859f0d061be42d886050cea182c3e7905926ba31423e7c6830cea4c1c2658ce719ca248c612859f0df216c4302860b1f4a040c3e78c51845e31645be8a6f042e27aa3e7c6f90a9203ec0818ce5124630949838bc90d0619d4673859f0b621a14144923b030a30fc0ca80c1243a1f3c4a1899d026631447998ca1014e47ca983cce719ca248c612859f0d061be42d88675031232e43b087571709248e491817d1791248e5068beb0d061be42d88ce519ce19d404084cb02fe05dc65c8761187e3e940cf892302063e7491d9445260d4c4e09681ee941b00dc50652b78c0e182423a524985120a46149829118b2492464552518b0201dc2c3517d80e245f2925c28f00d6030c04151bd8c0a181c125825f0cb233a2896c0c726593cc6302860b05120a3c8968c5898db1a0c33a82a918d93ae61328f3a937309bc1b589b907f249e49b54c9f819207ba64eced7187d2abe4978aae99131cec32b4c7f8c5633a2636c4c3224931a6303860b0491248e03486070c124adc26784dd124531460718c2501ca302401c8ff8989b05747994c018eca05ba5f4c6070c160b0c1248c70975b02ec0638be096271a1433a947e949b492c9288c9c92df426c39c492f8c8a0b6a172ca4d031e06445eb42c581ce300a0b7c2c505ca05bc4b7816f058a0f1c798416fa9460b141e386850df60f741f483d113262b14497816f07312a361e983c913190b1616294a294fb181c3058263048929365fe81a117b52836305860900ea03a401249fd84f23db24e0cec31d71245e303860b04ce0912403cf9d0fb6)) (q (ReplayFast.packedGroup 6 0x2f545e78bbb026a32823f0c24506be4c2c08186050c12115c48386850c161f8404c893d045e005c9be912e927b028405d8607048a482c7668c8b191248349858539120e30fc49e8bd5179e2ed45e58bbb0aa2328612c87a6927b09144838c3f014202ec302860908ae12b497d87b1184a1e923f0c607048a0d7c9058ecd261603ec07f81030a72241c05086050c161f84506817f127a48ec11747e181420914483930b0a72181c9058ecd1916328430287e1127a005c7fc47e1814203040138607048a482c766920d0c0a182422b84ad120e182c01b80d3004a0194033824b0fc132865d98bcf176a2f2c5068551176e02960c780a4993b031c0608bbe8fc332243f04c8ba95a33b42468cf2991304d40968c108fc33d643d087e11f2607bc0428bb5031e2eda49ecc3f241a2fe45f98bdd17662f5c5f6848d026a096406085998aa21e9a1afc2450d06181433a860906be50fc22b435f848a322433a87610b32181c01c803b007a2524487892906be254c88983ff127a0eb42a88cbc8b3316641224c898d061814304904b08ad31fe01a803318e531c65b2878316d1316602e8598989b04d40998ca8987f00a40138bba984b092c79d8fc2981306447cf932a980f032491e4be996c619145b044ff8cfa1a0c8a580ad03ba13fa2ccc6050cea182498584570c5e03ec79940a581ca3e3a050c0a1048a02942cc47b38f6622124dbc2731de116664db93910b312a6e39c872f05b51f4e36a91f6814b09149c880a48b0b13c478240a58c0a181c05290250c0a181c64440a5848a2a6c06e87370a2e0294279873705b619f43b682451dda4212052c28517f1028612280a1014a09142c28a9a8f6f340426a8cf28b0b133c7bf42bb8eee05ba0d7c1c90edd029630384cf1e0a310426a8c430c0a182422b84ad120e2ee497d87b11106241c5dc80b9004e4c2c29c86050c164e440818c4508fe02945fe8551268a04c41258585045a1c9c61887ab04b2312a052c10301f603fc3f98bb90172009c04c86050c1600e49be8f331ff248ec0ae9241045e0aec1928c3118962c7484d8c351866095415f92f48143026412286050cea181c305860901420294620803d1e0a473c22b84ad0f6e241c2768511177231245f492fb0fa606b40d788650f622ff461e8821276e03bc6228103260203fc9be8b55247608bc61b806518761d84192944528ee04dc12583588f6f18143048457095a181c782803d013219f43418c430a0647f4622848917d6477c3db8c1897d71a0c33a84c8814b09143028609014a241c22b84ad17d62f2c3e9818d01ba301c605813b03f9301e8c28177184d2fae9858907013205dc5f4c03d01f63fe2432c15b1899029654d82448143091443280a1014a2a6a5bfc1c12601029605286050c12115c25687d3031a1f1e06e814103f9029648380a5177e05dc05e8907176e2fa45da81a124fa1eec3e38b7e97d302645f441558fee1efa052c907013205dc5db806d179202940258beb013d02964838bd101ba0294a3a8bbd05862f1c9198bb7179201b45da815517a607240a08f7682ab167c2a98154814b241c04c8bb7179201b40528beb8f761f1c5bf8bb517d300e40738ff8979303740d381a1178e48cc5da4b8b857e426c5de4b7f81ca49ac9c88bce936f18143038657204a4e4439d40a18c0a181c3048c43120e115c5dc84ad004e01a405c80850fa61ec43d6818d1f3a02844db909b18660afc7b28c34936f312c15d93911889256619d8958857712043f9802f267630dc9158c3104b24d145fe80e716aa4c04192833b187a0aec619486590ca311c4db824495470e9c3ac49b78a0e2a6a432c45f0a0e11f41228865136e2a6e0c186830c0a19d430484c908ad26de60c89b7017e2ee403484b327b202124dbc6830cfa026428385010cea06043b08b570302219e3ab8c3a90cb18143048865095a115a432c6f90d0605342db845f0cfa0264283850108fa02fc34286fb0a1a21947ce92f125de219c1cd839721262b32433c0bf00da14344328f9d10ce3e4c042927d136e30ec5e28c07196a035491949b7831206145dc49138e620b6a3dbc0bf013219f434186071e0a3b3426785030a1a15b443282e50f6d241e30286092795240e6838cef0aa6304a480c3e502dd1f3e68187cf0a9a153c60547cf99da154c60847bd807203bc039459998961664622465b8f72020a2ccc7370e5a0b6a148c88324a109162cc80e702720914148835f0df233942a488ed15451666122829106be1a0c37c8675181223b467285490b321d847d2920b098516661488ce5048a0d7c47686f90a922c4c61f854b02fe06244818c2486bf1be401c803d0ae50a46122854b0f9e181c8fe856319be48346048291006e00ec5f58c7106be30fc09691dd0176166467484810c56094c48089070f26244c3e18c2501ca04322ccc291007631c402e82450f9e158c60486fb0c0a181c32d873519420d24193891c86bf0a4401d8c7100ba09143e78ce523fa337c34186f90c0e05dc2db8b131292162c31587ab19d10a463e78ce506be040c07d8f33205a166461f8183030a4dcc5e4923b19724c6c148949313b916661af80fb1e66040c12287cf0ac630242a591dd0b3230943de89039792030496447bd848a1f3c2b18c09025a152c8ee835f020603ec7998599184a039408687c90f7a) (ReplayFast.packedGroup 6 0x3bc49c241f181762f5c04c860f048a013405b86050c0e07a45ef927b0c56213c4ab87f71f1244d45f141e9807629f47c4938482b7012c02781f080e702dc05d8245007e026458e8bf90c1618141528bdd0c1e4adc0a984ed17ee00f404c843d0df218145fa85df00e61ef49db8bd917e615242cf853b16bd01ce5fb81e90df218145eb857103363e249c28be314fa2f7c193898103c2056c039415789e2054a01fc03f006e477a01fc071016e00fc05841538c0e2e3a01fc157006e01c479980e3048a2c743058605054a02dc33e84cf09e613c4162803f182e118c3ba8c0119b900fe30582450c0a0a940388157099e13cc27880b7007e51d404c867d0d0a1bec3038c1d18362fec613927b03fe118c315884f0eea0e646118ad90fee05bc1f29176807f182c1228605054a2c7403880371e66038c0ab84cf09e613c416286fb0df216e4a3a80b702a6118c01f80ac88c7075c0564153813218143038bff07fe183c9108b88807f182c1228605054a2c7403880371e66038c0ab84cf09e613c416286fb0df216e40f4867d0d0a1dd40f1839902de046c01f876519a500fe01b80711e66038c12294750c161814152803f02a61d946374153813210b4303862b24f62b64424815318ae0f941f08a0882a7026401586050c0e07fc307878f02a62e22162c6fb0df216e41229475007e02dc04c802b0d0a18143038c7b18c630bc60a8cf11a1607fc8b9842d0c1e18ac93d89ab171221240eb878f0732054c571415782ae06340c7819b015e13cc6174157848a01c401b8f330312182c30282a501c6176ca3a804b009e02dc04c80b1099e13cc278815718f631cc216855303e30b140864157820e038c122804b016e055c908810b0f9e0c9c979826f195e154c6514157848a013c02687cb0f8a1f243e187ed0fa221343ed880d08c633c462d8cbd0b3e07fc0f88157073e0e7410c4463813210b4231927b0aa62c74685480d813230bc9578c268fc310140f845db816e30b40c785db016108de11b810a8bb7041c025804f0132133c27984f1120633bc086842d058b1f244268462848b031c64a80c7175a32740648c8f048a0b1401b80711e66038c02591df183e1f8426784f309e2325c646859f0aa6176c08647e1993a2eb405b9148858b06340cd80af09e6325a122c03700e20b147994099848a4e4404c47b3994a105c66047778c0a182c91382a51f85166606892788b0b1f6c0f743458072339a050c70f1f0d026612286050c0e0264050890718b21962050c0990c12091430284590206481407d80ff08ae02843418675099230fc58e8c9d0b0a0d146498c4f026a1ddc48b8599049a319a3bbd49f0eed166658e8c930c12181422c85390c0e245c6128c672416300c0198ecd0b3232323bbc2450c0a182422b8b1d0142327422c80fb095a07a43059247004a019c0428f930fba479c0fb43458b0a028404c82450c0a182422b8b1d193a116408180fb095a03fc29c860b0f661ddc01c8c25004a019c04287b11f26208444187dd293e31341928b1d0fc200e437d86050c0e196432b82670e4e0d140fb924d239215fc2a592ac8fc31814303949f195210841ae87270cad1dde12280990c0a182422b84590206481433a868309921ecc2c280a1163a327461f84ad0a72181c9058c891d9a1ddc6088c5f051e02247c987dd293e32a42108efb032e063c0cc908f17e630ac93c8cda8f671814303824b0cb11dde9068777051e2ffc2cc8c5a8eef4834750808908fe3e4c60587dd243e07dc0f78c270836065c506817f17cd16160508099048a19d4302860908ae1a0c2648b1d193a11640819205187e03fc29c8607179e2efc5dd813504aa16149058bb51d9a00c45e5859988fe16622c2cb1d177e48145dd8255014204d464e8c3f007216145d991c917162f1420d828d05b307dc40682d88b0b028409a8245163a2efc64e860701a616140328bcb04e600d423f8bc106bf10847d740998142091437c86fb0c0e0d7c483930b01fe03ec3f08039013230943bb80b7018e03040328bb3177e1614a3a826f149a0d123bbc24506be241c98580ff01f61f846128325013218243058039004a019c3028457095a0284303877700a204d46268bf3179e48ac19d8585010a317c63b91130f6207fc9f24777848a0d7c483930b01fe03ec3f08c25013218243058039004a019c3028457095a040c29c8777127a28344328bf917e62ecc9bb848d010a152c3d98580927b182412280390c0a115c25686f9120e02843038ff901a616140328c8b0496328449e9376994318140c68ca11e0630fc9738035184e486c5e54ca18df60d149158c3f18fe4b9a612c6090c1600e40129241024204947fc80ab03b24c3a3bbc039048a4c2c07d80ff120e1ddc920926902411dde01c8245261603ec48380a103d21be4303832506720d0c3bb8ff90b0a2936956893da68e15ba3bbca0d02fe2fe45f98bb317c64f7c914848d004e1ccc7eb4099848a0d7c98580fb0c12182c3f08039004a019c3028457095a03fc0818539120e02840f486750c0e02648e48ff90ec248ec8729241045e4ddc2a58c25127a322c782851100ca1ddc9cd91a08eef0284967816f0eee09945268f388eef05bc37d8f850eed24f661f80bb005e24f497d87b10f5a1e947ce8135189a4e6c19d8cdb18ee0674940493d987e))) (q (q (ReplayFast.packedGroup 6 0x3c038818317f901c6007803f016e026421e86830d0a1bec30286750c16060c0be81891832311c3b08c3b072e01cc15280711886130c05f84af17b6219c5648b3b06f252a40f48c3c80e300fc00781830c16181403982a502fa30640c48c3b0cea1d846238099087a2c74a54807117b60b94036810b0eae1814303860b1756478c9eb410b807e012c95b815309da152c89e8c4880e3182c30282a5013210f40c18b1d29521bec0be868503120e5c61d86750ec2181ca3a807102ae4f5c07c8ad914f60e945d54073801e05f401f818303121be434185b7186a02f45ed807101f603e4039922b240a30dc54d8c4a80e719d43b08c470d0a0acc6189491230d01c630586091da9003e04c843d0df201c4061810b02b6482c95b800f191a300c64985510a92026421e86830cea132c0398c94801f056c085920b256e00fc05b8099087a18143038b1d0372003c1928a7d03d62ff46228c4b27ae31042a88b7b2456484a007d4750372056c58e810b24164adc01f804b009e013405b8099038e07ac6228c3327ae3104216855108ce4b8c427800f24cd07ae58e86fb0cea051c76b87371c2a3d8c1a6935d07ee0aea0e3c1b902b62c74085920b256e01c405c803f016e1bec3038bfd17ae0ffc7e38ed7069a071c3e78a9c8373042c58e91a082b7042c03880c30172031401f80b718862fc4647815b194a33dc39d891282b751d463a8cf7181e19f437c86850df6051c7e381fd19ae0d340e381b9065233fc2b887750732153c5438a81079e05ba085c071018602e406280b702162fc464780371f1201c4062810b0186323ca3a8c75181e18146529385064e2c74680815b0e721cbc557415b80e203140618c8f28ea31d46078099087a1a0c33a84c70c0a181c6529385064e2ab4548860f0886525454c81032469042e05b85170132056c03880c301722f840ab8c8d1806042c0a486f9099e13cc2bb8c970b2a154c29c9275096a32520adc10b029201c405c80b70132181458e815b007a055c5eb8bf903d64e145f18a7d17be0c9c770826917ba183c55041eb816e3e220add44d02b62c749c28a7d03d62fe45f6862b17bd056e58e9475289a056c0f5c037163a1be47c8873922b215dc279915682b74e1404c86050c0e2f5c5fc8bdf17c60c9c48f8aad0c1e3e441348bdc821701c406180b9007e02dc5ed8c35006e055c58e947518664f5c7c48c4b17fa181c61b93850e720c9c3978ab080e712d429d8b2080e301c45e5803d176a00fc5dc804b013210f434186f90c0e18240bb8bd10b6e2edc589854901f647f47998bd308ea019c2cf81a5273901c65da80b7013210f4341867500e2154c5e98073176602fc5e684cb0a3101c604c842d176a01c45e680bf176628345db80e502162f4c26981a502b5042e05f8bb300e700fc5dc8141016e4b52038c03f177202642168bb50096013c0388bb3017a2efc58e8bd502ee2edc0728bc9021a1f243e6884d110e119c3158bbd0076098c7fc92e524a22f3a038c03f177202642168bb5016e28345db80e500e2056c2678099087a1a0c33a84cb253101c65068bb7031a06949618bd2807f013c05b8099018202ec122803f245a2ecc58e947517aa2ef40ab8bcb085a18ac0388bb5141a2edc072818f00e6119c8b5921080e7055c5e5855325622f4a038c0c1007e02ec5d9803721fe00fc060824501762ecca3a8bbd245a2c745ea8157179618ac01b80990d0a1bec3028607176e04e40388bc5072e2b641bc8bc703ae4d1c5e98f8b032a09a44d5860f177501c601f80c1048a02ec5d99475177a48b458e8bd502ae2f2c31580990c0a181c9528bbb0c1e01c40eb89ab03d62c32038cbb70cfa1a1437d86050c0e2f1c1cc819315b226ac0ec8775120228ea01fc03f180e00dc03891df068a032401f8c0f048a02643058605054a3174039860f1a02301c21e8c6d198202dc614818f02161f0c3ed81e90fc2335a0f4c27100e21be43038609015a13fc0ee84751dc205142b8410b819200fc1228c07006e01c479980e328ea31d402580b70c0e1824086810b0a960ca423a84ff19ad01ce122807304de00fc6038037016e3bc2039c03f01920914603947518ea026421e8c6d1982182c30282a518ba012c02686fb0c0e32943d98323060e29ec92f87e9103e0d6411a8a02807f182c122860723c602ec01f81e917e601cc5f68099048a2c745fc860b0c0a0a945ee860f0c0e2f7c31581f10e6e2ea20f8cb1d0e5a2fe20f4c0bb007e01cc5f68099048a2c745fc860b0c0a0a945ee860f016e181c0f88bd703d22f7c31589571f124e145f18327155907c60f88099017600fc0398bed085a091458e8bf90c1618141528bdd0c1e02dc01c813f1f1201945f1826317be18ac0ff884326664fba0ffc1ff009e01343fb87ed113608ec92f83530c9907c604c80bb007e01cc5f6842d048a2c745fc860b0c0a0a945ee860f009e02dc33e8683099e14140f88039058a4a1c09f853900ca1124131883b17be211c93d42c5807e182c1228605054a02ec5ee807303e21ef42678bed01322c745fc860f0d0a1bec30382c512b222d45ef8be7072e49ec315884915b21fa492f83a326850b1605d803f048a2c745fc873d050907c626780bb17da02ec5eb8099048a2c745fc860f016e181430381f117e6482c2a88b7b127e18ac5ef8a7d04c6) (ReplayFast.packedGroup 6 0x322601b8f8a840b08141144c7b8d0619f42804c7789aa4bbc3e0846498eb00c4373809f00021e4a639c1351f3121a630d928f0dfe1494604450d890621a4286463581a600dc0a592c68537080c31a803b0c363bbc14d8f35252d31c6064819b09662f1c3ed87dd0f863e4c89d928898df03c48d94c6d846e27b2600d00304ce3002633cd431b9e065c6c74c0f8bfa0bac3a387212726303a631c2171fde3f2485b4ab1956220ba62fc5c91055312600d8c4898bb270c08489e898b325dc4c4895f02b2267a083c1071bb2063c0cb8d4c8eb71d6c33c92c495070bac5414c5785a21dca626c0d100c930f661e89a916f2172c5c34c4980320c0a541c2e91505277e36589de988b00ec133806480e30ba4038476985da1da2620c207045d30fe175877587461dd2514c6bb0d721ad45144c3d987a50b44ce4c3d8ba23ab21bcc3a306f130de519850b144d30ce28589e4914b169c4528eaa985f0a4c615c60f13d930a656d884d909a2b1a613cc270db61b5c6f74c279bba1b546f14a158dae39ca502ca0515c23c845554a05a48640f21f6ca1512ce0fb450243e187c24f8a612c64302b12f6634e901c93bf1944a0749d98c822f621bcc2eb02b24654320882f105a1cfc7df8811069e0de2473c9d713be239c4ec4b47968e3ea2611c0630b29307e106868c983b14b476d4c1b86c21ce260cc50b272d0d7e12d835e8aab19042aa4c158dfe152421e80989823017c1b543d387a60ba43a285210212235c40b90e8981f190c86843939a26065c687416d860205b41c942418482099413387388c573dec315435985d60d62605c7811e712bd61dd875c95d3162c16d4ae795d22bd42df8ae695d316f42e08ae8981310cc22c4c0783b62d52601c26f04d60ac2600c00b06460bd41204455897e11525ffc02701863d62576c6db0196143a45fc5ff08c222fa512ca2505ae0b4450b4a2595da0b3c51244fd8c0a1bfa11bc4fd21aa3842005c2f10645002612791630f760274004800b046d2ff60a285470b292fee2b18bf783864dda5fac1c91eed2fce072854f1355028e26b80a297e30f948824bed8ca21ce253ac6f106f91af635e8a7497c750d42e28ef316a251842e789a084c30bc41b083c106920c8c130934e87630ec49b5827f0d52089c0be82b897c31d14a0a4bdf84d60daa5eec3d305a6425a5edc0eb271d2f661a7873e97af3d1c7554b7b85822dea2b8cbd70ae239c42588e6a8ae312d42b84bd79a52349c2578d24979f396c72c84d51acd01f603e84aa97971c1c7844247848e41b4133873e97931be437b8e90844b12fc04b822508b919863a08660810f0954043410b81ca042a3dec2eb0f792f1e0609312978301dc63849b981a226e25dec3e3267106c61f181b097771a6c9f54bb582664ca25d9c70929090a2e333828a975b1d14a414ba98e1645a248fc7091e2d028634e80a087df4e4448f415387de054a0f5c27903d52e3e1d192088fa7141c3e94aa38d422a8a546c03923910f561ea8a8c886b19fc21a49bb849a26ea29fc70d0a7d18c634d86309717172c7a9432d87ba0cb2571c3a315c52e2634d900496f702ec99544698a5e11a25afc0b9289d2cee2f08db696431d149b248d18e0a427a0f9c74503e51c6e38d88d091eb1c2447a4b1d8e8a4dd2589c6b51fc92c363a093c295c71c3c7724ab18e8a42ea557c69723511b3e3a286ce955b0f449bd4a9d8d064d6254dc02b25212a6634a93d48f9f09c47c840058962001c3d88085000a00343e74a918c6e3ffa0b8c1711ed12a1e3bc895291c705ac4714a818962347253ec3bb0ec129ee0c88d3e8efb1df416d4a4d8ce619e42804a0f833a06ac6d24a098d4a4d72501c95523e224a227ec82b23463c3227cc4fd09f21a324fecf9b24a127ce79e8998938304d40f748c1827a498c89f93d289cb0bc48db44e381361aec27284e30cde1b6c8404087851e021c005821a8ed3147c38f86b707c2230437991a511f23dc43b485a1070526ae0c7810c92b302ec6044957885a11ec224493f804e03143d1493d84d60c7c8dc916c8b2f151c8b685970b0610cc945491f8a8e05142cd85950e6a03ac945916d0a5e160a489c5251f8115be2b78573023e17e2456c8ad09bd241e39b873b04e641421a3c34b218a0d1a481c133266d240616082bf1c85221e6b68d65057a35fa433c131021921362858acc906f01947c482710e71208606f93211f121ce240fc18502fe077a406c0391f751f8638485bd1e224e2a3e8d07b1fd24e623e7c02b0962120c81847cd8ce61a0415c47bd8e160e9487d47838f060b6a3d9c19d0356366a3bad195042e27023b9c27b13e51cf63c482da8dbf38342138e52869b0be41a6465b87ee176a315c6590e71176e3b785b98ce63de22d3c70f2171167e11a87728ae312cc73445538b7a1c2434f8f111055131e22185c1098d118e38f846289ff047c1a544c7a1163ef4755446384f23b22214c03120190de68f48eaa854b0a9426543598bfa3e821a9c69f0b4d0d1625892fa8653374c6aa8da0858b476c2d242bb8dbe2232152c4990a2d091635089fc83e301a405c865b289d07ae86883a321b507a62218eaa838f10a441b90f883734bec26a93d882b7069c929415782a628841e68a1482a70f9c1ed8a0e8217063c096921880e73c2c2a186fe80e31c8c8a6400f807e)) (q (ReplayFast.packedGroup 6 0x1e1c5984da581a220da55bcdb1156e377a3ffd19f0e710a5e512884d106a09ec46d882f0ffe22bc47382d1052d239e61988e69ab336946ac81a11bad36661c283c4894312847019383006e03447c444f7831e372a1a4cdd5190e1ce4622834889430a74151868d20be128425284f707f229ee37f92ab067a321c39c805d0999041e6cc810714f63762480c1a11a39221e48088871c4a399a647d0a703be01fc0788c8702491f4e8fb87d30dae323a6adc26d0e712a4e2858a929a0f389c68341ab9b4e06ac6ad4e539bd6063c6e34e519b8e3a147238d83001304bc0044e459ada34a473592bb1ce938b69858e3a9c4305aca1949cb9c5a38844e58e669c8718fc9b0820b1db938ee33a8683098538ce2048df8994719d434184ca87233cd46498dc482db0e440b68ca29c5b0b7451289a7110e38961618e3a8353039c0d44e21944a30a448083cb1ccd387e74a819b1b8d38565758b090b822bda6f0c05b0b29265e4ca850b132d07c67238e7103e20afc6c14009864e00220dec149037a07f26ccc1071b312f1e5e3819b031e3782708c2ab1fb107c669781f11b052cd609f8b34862b19cc340867d062a0ad2706c27118992a062578a80920324044434e03a3fa31ea6c7c49926e1106e20d8d8e9bfb0f7454445418e960fdc1fa85409be319d434282b89bdb2d3c2858b28966b1d2c95949858cf241f24bec6731e290ab6324864716690a7e14f82ac80f301e405a43d587aa25f41e789849bc7237ca228b089ba73d0c2804d4394de29ac528897714ee172c2df9076988337746a18d6a855f310495184fc85430abc15049818a8603ec4c04d2b9c663a2c3078e868a8315046cb8456801b34ac7458e331d0e3a2472d80c30019373e1fb83469b9339a47388e6d1ad639cc69384dd266937160128803087536e6169839d2781046e01c811b06823fe437f4a5f94be37fa692c4211949345e1a0820b04912786349869713c1343691a82690546411437f4c4fa5ba45046e94bbf989e2efa003ce1f1c46346c7058da5000e382c12b8df2991b1d2c05b8d0d191a51ac8054c8d816e003c68686ff228a00dc0e9807524b6335c17f8ff519192c5e58b8e1d1c42387c7118d1b1c16369421684b504b604bc81840059a4a37dc6f88d171b3637f470e825700092c5e01a80311b892c4658b92311621003625a800c9933150c9554a5f9cb638b452f8e5099071d2c16e83b7031648ec4c14007825e12d40034c4f818e34925dfcd250196030c68d401d803a4ea24d3c2d31395260e1c686fe93034ee476e897184160cf4181495b81320ac45df8c83193230bc62741eb92e2260c4be895b1302190c0f5499d932a269c4ce41a7a46e17c48a54193834e064a4d3c5bf134d06b60d68d589b6f4a8c37f9205247136a609681331b71365e3048fd0962f192458b4d9592be0b5c4c742d988420b626c6cd8d031e06546e44d499a92065c6ca441b9b6e39fc20d8e509b1f37fc70584151c25357e6d481971abd36366f6819b1b2d350601580c91b9d0ca60638d0e83270ca40c98d41035636323d2c7a51a1d2f1e6c781951b650b6606382d8939b052c1ba47a581962732226c19b178d0036243860f089a0222003c0071bc600ac3d287b1096a4a7c00690309bdf33b45844de38f6245d2620cc41045e374e30586fe9b9f120c7d7428d851a27b26dbc4170842396a6d0cc4902e9297e20b830711be297a6c9c0290c1e121c8fd4d6f8076098c0324cd98a4233626b2cdff1bba063c6d74d5d86d20d9c032444d889a1ec26aac41f161132866508d66889b20fc2264d4d8e761cf26a3c06925050e4e1c98d16800b04bc0024c4d806e3132698c0b71a1a00dc03241a78326069c0ce81991a61350e0d08dae9a7335ac36a8d709a6746649ed4d259a4a03040648d269a4b345c0628dfe9a1b349469980c5017e3432699cd1b01723562692c0c1019202ec6884d1d931e1e1c4d341ad9b4a06b47124d13832e066c6b74d0fa23a445c6b54d079bfe1b547024d039a9e366c0d68e0299ff036c8b04cf78e0e5072678ccf1155b2b7c4fa8b0917222aa451b8b9904f22ab2678c78719e2273c13c8abe99e31d043c38aeb16062bec45f8af08f0724a43c389528e7b1e0c39e8b0899db2bac2df8afc903b207444942a5854a1462674c6770d0e1322673c6cd28c64362672cc3313b9338e20e8ff69817302c8fa4ce196120e9c4e74c378a162bc2512cc371445273605e8d58939728944e5850b139928961688a250a16286266fc4bf250933766a58cdb832e365a66bc1d328c90226147808899a714845a84c2b851e30aa4b1c64312c532e64fd8cb899a30b040f84cb9939e0b4450d4ba581b214623bec77d174928869228a20996b3cd48c84caf86321bfa654c3391c892f2634685af274d15a62b48bc8994b04cc8ff4ca3a10600925a8c4932769069e6c98dd3032e351a0c9cb51034e064c0d18d3296a30ca40c8818f1a71002615f800895272bc45498a2706a22992513cb51159a289c1968a92838b07148844ca18526357264eced703fa052439d4c97a58a519a557c1850ebd06be0d7876c8f3f09e41cf8fcd0f3e2aba649c44f0049206e11a85d508c2206a35fc6bf2335323621d80249917053c4448ec320d23a8a597cf351e5d051e0a380dd258d206e04d86c71ece2cbc40d866f28b1) (ReplayFast.packedGroup 6 0x1d7c048834b03164ddc5d281f9156e34721a5c091011617d4267840d0b2200145fa875f1bb24b0403080dd01aa25d459a8547069637ac6e389011b050d2e36d8dd68123022c2c880050ebe02440c581f926ee2e944ce92371b350a8620f84191bed0246002808b081a16445fa8090839324cc4a985bf128502463af899d1bb24b0403080dd01aa25d459a854713b6275c6208757083a2c22045c591020600143af874b031a518c2f4851301160f1c3b581c903b607741fb83f50316150c07d8d9708e207e404881f1086a1cd419482a10fc625c440f42a1909a289441a86db0da635b473787bd09aa2d5a0fcc0d71e3e017441b40918e96040c2a18d9708e203ec2a3818b0a2616443af81df0f060244032824b03f232e47398e691a1e377472d8daf1cda00ac23d841f253507e63af87830e96040c6cb8513011a3ccc25582a120be07e439a841b1bdd07e6683928d1a561d5c6aa409180c202441b58cb9055e297a0efc513109a289441a8def05a60e7472b8bcf095e2c7a045d4630a26164408180050ebe1d2c7bd90fd0ede11dc33f867d03f20d2c0c590a7034e151c2a180eb03be10ec37f812516ea345c6438739011a022c950826d05ba272c71a8e891ce2266c742434b8a2617140fd81c30f0620dc03281f106c60d2a0fcc76f0cfa19fca318f7b08ee001487e85130bd21644081875f0e9607e40c590a7034e151c2a180eb03be10ec37f812516ea321c39c808d01164a8413682dd19722a4c52f41f98b221d7c2e281fb038607e441b805d05c507e60fd878303f20d8c39c834b988a1954136834b15610d8e339836304d64974558d32719e12a4e4268a25106a36e46f74a7b8ed61a324ebcdbd1aee06846f3481f9ca239c2188c31109f913a606b88368943366c68e4311a3a6188c188826b20890016002921c886b3524711440d8ede429433f92c4853f04b46094005828a1654002829f05573de435682dc853f150c5fe81450e96040c07d8d0d053e17949628f6911ba19e433f84a9094e3ba4312876f14f60e1480f89710e7210d47b2429f8312061408191670a862ff43a5829f0bea42943668c83078a0aac250429f831206140818543028a1d2ca31829f0ede3dec20686810cfe19f423b8c5100e610ec647429fa8c61d2c1fb829f203e4e0c37f440d830a05148538da5103d0a7e37d874b0ed649dc1fb83f505ba31246cb8fda800b00140a2874b081a4c6c28c85950a2601842a194390d9a13a427690a5053e3de4817867501d61bfc08183bb253a25c42668738853f144ca1c90a5028a16542a18bfd0d9a146402c80610e96040c07d937d0dfe0e1494e8739053e25c4266905f07890a7e14f9044932b2b9c57c8aef0b762bfa462cd2f1ce2388c6e38deb1c6a0a3c90f47e399f61bfa206c40d0f1705142ca44f7863a1ce2206c00526ee265420685e50eb64b1425481851a3a359405a8cdc881b26542a18547000a4ddc3a590a5078e040c07d818503122efc08584f71ef240bc82c83bb0d1e39cc2068d650dae109c5808a5b139e056455f440d881a109c4ae410b83e2388c67d8e711b8e37ac39a84270dfe042c7428385064a0c9c181820b1c8d13de0c28189177e00142fa89950a8e14e49bb87270ec626746b28cdd0dae13ec08d842709ee1cd46d481f70fc62314676878a932b151c002937713ae50e485283c7020606140c48a93132a2ac481790590776298c5758b2913ba46fc5634995956e2652558c54713ae0624a1c89da95271b6c2b849db9bde1b6c6e549d7800a4ddc2fa8c97132e12a40c280b51b0900160a280050b29221e7d281f19cce3972053c3c117b500160c28bfd28c6144c2f4818d07361d2c2a1810301f606246ab86ff000a3de48179059077619cc347876f28320f1c0ed83031b2e082c238863f014e221c73940a7944a20d46f6884d152617f461f827b11b6276c55889d6800b1d2c2a194630a2617a407d81891aae1bfc0c281030a722ff40c68005014e07740ed83f707ea0c0c6cb83c5041611c4144811b03e210342138dee814f1d2ca3185131aae1bfc5fe81450ede3dec85386730d0219fc23b843b191e314408d80a717fa518c289818d110f32e420640a7a42e0ad49518c87014e4a846ea8d5a881b15c46ee8d2728ae36ba08dcbbf1a0e37fc68d8735004e2c5a002c74b0a86518c2f480fb03122ff40a28a25000a31448c481a9023610344434d578cfa1f4c8fc8ff903ba1dba002c5e917fa061429c854328c6144c08180fb031200140c6840d0db634a62b88ddf1b62515c694440da8c628946f7851305a6372a002d463144a144c3a58d070e6a352420683f707ea37bc6db8d9705a611c4002440d9a9210346f74d498db63802206c2d31bf610346fb4d3b9aae35240c8818f1a75366e6338d8519bb366c7128cdc9ad7341c61381911ad534e661381911a712ade55b86db1ca6388a739ccb91bfd399e36d8e6689ef13dc61349918dfe1ce41878fea930f0b4c16349758c0e181432c87d292bb25d44c8895d187e261a6c2c6db18cd35ae6b586d71b0939ae76392c099cb289442688351bda269c5c78ce49ccf1b5473b4e5d9ce21b5c74b4e2784da4112712c191031e1b6c69e4d9b8db63562633cc671b3606440c78d349b37353c0d08d9a9bb3033c9604dd79a5236c46ef8d6d0ae246126e5c5711b4f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c876914f0206003439a807b903e25742158cb900df367c6fc400d800a001c2a384c5229e4cfc3a8876f03aa07ec265874b1946150c37f838d02061abc8ab90450d4e0f1c0bf817705be43b439c8981069e3264006806f034e38146da81971ae101be36b8393134e276c650809b159a2d5c1d38a26801b36544b58c5903d6258413b899f16262682003c005000e05fc0484007800a05f43c5800501d21d2c2a18007141a1bfc00686cd0bca1dbc1c68cd6801b001400381d32035001e2a1874b000a0b7c037800d037a001c0ea876b0d6201ec2f28497211e1464701407b80de1d2c00282df000e1ac40de876b03aa150c2fa82970b5e181c7178edd00f61a340b8932285bf05fc3af42978a8e00140de81d50bea16bc2a1847708760034003865900ba1dac037874b0d6223b48ec8c1f0dfd05c60b88982800f040c006854700de1d2c2a184fd0622186433c8005037a0e34173902f13c218140bf86550ca21dac0ea83c70e6a190429c80e921da05340bb8347059a459c16f84bb191a01642f2816908ee371417d8a29052e001c36e88cf119a3c9c758845f15060e2c19882931abd117e4bf896b10523c0456c4297932e213441a8a251e0220bc45788e7074635e414b84b312c510ae46f89d2871735dc0cb8dbc800f38740034347800a05dc0de874b0a8613f4006854700de0c4430c902f02fe075439a90ed103e273c65c8d1d07260d1c65081971b6219846d543479c0219846fc41bd801a1cd403785430a8e0014876874b1ef60d1c3b786730cfa1b347bc86ff02fe0c447b2900f156206f408185131c420e2c65c8a5e86231954312831920890036081806f05ba001403787390e96151c2a18311085600343b581d502fe1d7c358845f0bca275c24bc6ff071a4e9a22fc0050ed6075439c80e90e96144c2fa8e210fa623745e48c9928bd10ae18f8230801b001439c817f0ebe1d2c2a3854306220d3c03785390ede19f436686ff251e0c4c71082dd0a263394255800c80df05140028aad0e6a18ac3b5897500de19d4342908f270625bc8f582b480df0014556862b12ea1dac0ea87350c820a242a185470a720514876814d0e961bfc173838d156205fc3af82b113160b348b38bf51eca09c41fc90bd067a133403785e51a3a0f1c18383830f0e350c56f8a4d073a34621c1cdef16122afc50d87bd14b50c1e6d38def16122afc50b87bd14ad01be22f83f9064a189c4c5876b0b8a17d4238859d0856347403786690cde0e0c18386dd149a232c55f885b04f6137c50c4383909a09ec512406f93160f1c0378a4d06c62afc1c1882f11461b7435d86b9143101be313830713222a0403743079be6382c6fa8e13060e26ea037c84d0da237b451289910e8e3c04241882f088a20247409041107e443c037849695630c64136914092eb1dac00281d50a86151c074874b0c0a194481784fd0d52417c1c6807b044205d42f285af08ee25d2315caad0e6a150c876874b1ef60d1c3b786730d0219f436686ff156218ac7b292029563151c074906120be38849514aad8a86151c3a591d30e7205fc556876f156248ac6f84ab19806150c0a286ff19320c4c1b54aad980619f43e686ff063e4502102c2050d192a4e6c783c4950734540cb8d10941f3a345078d828dab1b5436d8e62949b109420f8d729463342436a8cfa93df02647d78d4108f633aa4b1ca23158e2cac62b8a8e92c3258c4b049db93da190c4f749d79972256a4e5c0df04e20b8a4d3ca310c8628ba4cdc27b16a12646512884d106a37b4780870f27f525d63c18dc492e316b49c443158d0219cc15a83152545240621b85369037240453140f581ea206a480cb2902b22b1a40dc1031b4119863ab8b08897717d400e93a708ea2932255ccb9288a15c4575445b9972396a1a3cf7b29320d1a1c5ca250716378c4d38e548717213451283cb1bf90c0e1f4881a85a34aac4c842af886614da143c6a70c4203ac106d16d0e7107ee24e906e800b00143c5408f8e121982002c005011e0aba0d3c45b150626f41688a00811f07ec0028f5f214a0c0c0498095011e17d4366874b193a069c279854326ee12ac17284bb0dfe08341c5828689573f8c68e41a78606069c0028f5f03f617d41818093193a164424c86cd1fc6380c2808b35007a20dc2504303a43a040c0028f5f03f617d47f1874b214a151c2a184c51b1e328c37f85110605116e19882d1146228445008c25145d0cc662e89c313660cc44f74303993a36640c542e585ca52020fdc00503f60abe7f1873c83f717c40028fe30e96040c18181fb0a2e151c2a180fb1c76131437f809508b650643b783c707ea25c41578d971d6a11c431f84aa903f51147fb44ab89561e9655f8b031602273c6128a5a89571e1c55641fb812607ec0c543038be20c0c28b854703121312181c5f11fc61d2c02c80930956151c2a180fb26fa131437f914f0ea250643b783f506064a8c1e286af04fa0ad23a8c67327790ca619487a4895701842c88c8903ba03348ad876e8837356420d819119b5106e6a5818f1a7910361288e4086c730dc5754005800a1e2a1a5c73925563faa045c4af16610016045800501231d7c39e408b811602447b48b350bca1644002875f0696062c05781f90a2612821a5c091011610340028527258201647ae875107f102460458591000a) (ReplayFast.packedGroup 6 0xd262e7887c814702fc0514347826a2fca198c12d13550c8612691348363173c0d841eb9c0607aa18ac73513990a8659d837a843f0ecc9d541f18262507a0e3c6c7164106e606281b8833f0e740e341818e8a42fa0b8c3d126f1055e1de8bee82a71abc10f410b8fbe2ed2076cd690f6634d40cc8d4e814f066c0cf8d3e800f078c18b81e302a6042c39a800703c6029c0768187015e06040b88563094103b6003810b0e6a162c0f188870fa6163c8ad84c519d203b43b6876f0ab63bd495588b7061e0e146cb858281db029c085873502ae001e0f180ed03c6162c00383470641078e2c58348837b1e044d4410b8b160d240a9810b0b160d240c281e30e963eb400386fb0df2479c71683631f4a1f8a003c58b02fe029c0c2834903c61d2c0de838b17b6156c1de80068217162c1a4810b0e72423c18b85168217162c1a480ed0b160d24053818502fe06f40f1874b1f5a144c0f8876d0ea2042c18a861b0542001e68e8cb9000d07c62c5874b0ab60e2a0f1c58b0692302a0dec58b03c505c60f881bd184e05c496542d18bc2302a14bd0d727a5055e2fc94430379054e2188c0a81db0c5c8b240a982ae054c1f183d71589029e05380a903120c740a5911b06ea48941b6902700ba0fc4292854701da1f4c14b92ab06610a5e3a486770d1247cc1e240eda2ae146414b8a92814f02a40c4817f0e520c7439a858b01da1f4c0f88bdb014e33a47d240ed81520c742c5938f01da3c2c16892b50bda13c42bb42d181520c742c58f0b030a05fc0f082d107250cc6a1281a68643144c18bcfad18150b4639a874912463de47f186730cf2146428980610bda14142ae82d11f7102a60c480a8856b16e4a2d40a98152162c39e82b50151069e0d68ae8815306141a480a90cfa069a054c33102fe1ca41a48fa5015210d40c6831707260b7c6948c0b0db61d2c462832117b50d2649180a78e92029a198c0a9098a456c2a3834b034f516c60540a982fe02a431985190a26016406985ed03c2039c7fc81e30b161cf42f681e10abe1d2437f83bb1f5a069a0f1cf0b07820c5a054cfe3055a05fc7f181450b360d1c0c28317083600dc95a80a909d613c464485ed1f5a02ac198857703c611a437b834917b60ecc1fd43179e16157c18b8edb1815106e0bf8fe3030a07841c9c5ef18150e2e37f831717b50e0e33b868709950d2e3a480a7068f4c2c65142b58b163de4339945b05690cc639c8655062b11648e7852f0aed0c4649d89530b7a250a16fd04f25ae15da15bd42518150ad60d682da855b162c39e42978a321aac15242879f4e2c22106cb310ef22cca0f5c6830cfa140a0efc2db1e7a1e2457b41d1950e25520dece79142a3a620ddc5f70bf6128c96241ad8f12431a03fc2ad00fd069e0f281e1067e0fea0aed003231e092207ac3af07462b22006cf37258900160028ef3001901fe59f8b38801b487400682df00fd022e1d3877280ff001403f800d02364ddc0f5876d0ce63de476f867d0cfe1dc41e3874b0a8e150c7ba87510dfe453c68e808b02fe040c1c680f5193201ec0d68e1f149a37ba045c41b020e34ec6f787870115046e0a28f76801b0014006807f26ee1db433981890ec2060c8a591651a3a05f46cd400d80fe4ddc002904d08ee0574006878b0eda1a04339817f056e1dc414b85470ea206f40d3410b89ee0a1c9c7802108b100363c580050eda19fc2da815d0ce63de403f93770cfa1dc482684770e9614e42a385430ea203ac2898bbf0206062c085800d1b1a046a085c513133a265c085415da5a600143b686810ce61d2c33e8185056e01fc82685470a861bfc0ae8311201e4b020aec543000a1db433e87710e961ce40818ed700c20d2a03fc00500fe0b7c16e946103521db433e867f0d0219cc8268477028a1d2c0dd81d104e23d9470680eb05c6078402c817f057207ac5fe822102ba37120e8c2dd0eda1a0433981d101d205fc556820d057107463b686730d0206eca3081a9028a07840e2c0371b4906ee16e818501b6454a03fc00528c206a403f914b030605f40f0407f800a1db403f8bfd0ea101fe289807f000a1db43398f790ee20fd4a30818d0cfa19fc8268477028a1d2c8ad8bfd0b2a03ac2a18f750dfe06ec4be818b197207446e48e450206077a0ddc317062a0f1203fcf7f000a1db433f86810ee207140dd807f030a25f498183f5031a19f433983c7209a11dc0a2874b22b60ad42ca8f790a8e150c21d86ff0622196402e931d197201ec6e442b5800a1db48ad87710cfe4c0c0c286731ef207c47d28103056905c66838c271ad634e436c8170860f0aa416e42dfa1ee07e20bacce302e90ad6002876d0ce6413477984770ee20fd4a308ff30e723fac0f8854104d6077c9938de308b50a8635482b50d021db214bc1d1203506f665c81bd1a0507ae87b8594837b344c9ca8db2834f144c4cb8d951b9105d61508ff682e306540c88d8a81233cac887407b8da60c1c1c1850b0f0e2d5a009c78715d500364cb86db000f2f1c9d14005800a05f490e81450b2a1d2c00282df000e03a40a290ed0a8e150c2628ca30ea21bfc99f817702fe1dbc1c683c703aa07ec265868f0d5e1a9c00685e502ea040c07a80131932208403d400d800e151c00287510ede07540fd84cb0d4e1abc34783c70e96328c2a186ff071a05fc2628177267e)) (q (ReplayFast.packedGroup 6 0x142616190ae89730bac9df42598e8e0bac388912084331c2434f875911de21bc47888571f7e1474248844328e62eec85b853d0972142412c82190afa1fb449f45f98ca217e48214227844e3c9236cc7090e1629620b2c5fd02c908ce39084c104663bda369c4d10db916a653a85a88da30dec5b146bd9736084453f8b928d13125478e942086a71c2c1a945298a52419a343c0bf1d4e446226fc51d09bd19de33b8af68cf31e0452d46778f022d92334d1e5157d19868f28ae08cbf06b416d4657a05e2e4a32ac9d925ed0cb619684230ee517e681f91d288d311a416d417382e617e20d6c1ad0efe2e8226fc71109bd18961a882e907a24bda25dc72505da23620b9c62502e6512a1f2ccb909750dd61f2837511b518ae22991908aef2fc4759857683cb171c5a941e183ca234c0f046279a3e12c47184009817a0022312cabf1f6e2c2a30ccb0516e62d4c56d8aa5146622ac5ca45f994722c2c1e58ae08b9b03fc081836a8b6f46c42db45b9a0ca464a07bc0f712e116d65888b0f162a0b6a2d8c6fb0df230521eac0a907aa49144c945af9cc235ec15f8e3e88031a4c84e42d98802383c7198e068357096c16c419d833a06ac70d459793ba30cc4f840038dce31d43c987bb000644522c1c12d03d915de1f28f008abb1abc4c28f4b09960a0413e8c928a8327241d78a528a5f1c24383870b14d1141623b8fa48a072c0457b844315d513f614586ce89e31d7c26644eb8bfa1d1c17593931d55137e175839d282d0d663a38358882b0bc41b091072179100e8608a5a8377149c0dd85b28803105420184011bed105670484151bf5136e87b901e899b302c88644bba8a22c12255c4bb09562afc261c3a514b512ee56f8a77073a2c22255c3a107562942251c0991b262a6c62d44a1a816047c3648dce892f026425a84af179911de04c843d012a328a234cb9f08bf1e14582445b95b62c141e78ba0887736446a281971ba106760ce8199032e35fa0cecdc3033a34fa1fec1450a8e166a168c099090e11ec67941e39276251422189328033078c00c416f971a110c59640198032001c1fe8b9f160a0b440b743fd87fa0064003894f11d90ff62c58019000e0e6c5b28b9f15b62e04582843b02df1dec0b7401987fa00640038b9f08b625b4885445b88d2001c4d1858b16ca00642968adb160a0f3422d85e1146634cc2f08b9f08be3a0c2e08b2c88d3292c00c445f95b62e7c08dca7327ba42743de401980320eec00c800708d20b445d04019800e162c5b2801902362e0456d839b173e2c1421d910a87fb046c00cc3fd00320eec168c0070b1625b45b28b9f1e8a0e6c7d683b705a110d66338423084e3f721fec0190b16001c56d8b0516ca0ff47d68b53086a10c45c044358a3e10d44d18aa7146510d628f839b086a1c441e08a7287fb001c2c58b65160a2b6c00c839b173e10ec1fe8b808877147c3848fad16a610d44d18bb30cce3b9a21acfad16a61d1c2f79461284a52345198aa5078e2e5413d8fcf046a0bb4391866309b50ff6218801887db058415043d9879e0f644b3434b963e110c5a7420b87964f320b2cbcb0d322eb44784019800e00641dd910c8033117c2c58007073644343a483c3086a14b452585df270e3de481786730cf2117450183ed0b6e17142b18561029a05ec0b28169087600942f3820b07fa2a9431f8b95016a11dc1a5801888ef26c44da80ec886b162c0038b65000e0f041e18ba1086a2c145c083c30782147c56d8b2d14e627c41e7849305d61c4435182790eea1c6c5c689df172910d60038b051702001c1cd843515b62cb45a98a7313e20f3c1834469a1c63ce222fcfe308b7001c8864435974217345a943eb85da0bac52442d193e22d4c4d182d117010dd67598bf0862f1a7461f43078d861a8c13c91950dd63dc437488fc85a31a845d942ab85562b6c1f28a3285572b944d883e31489006635e88f91d6241e456d4007800e0aac39e800700320fac3418675013210f42618c0b0c0a181c7b2858b0cfa506c15bcfa514610ab69f38f7880330064003811b87860b72053c435099101f64bd923f12e501ee97d87b916bd006618b82ad00320b4400c83ed0cfe506c6054019856e001c00c83eb014e158c7d2811b1a3a17e43a582dd1dbe0ef41db8107003a01f4708876b141e0d8c51283d700f5029e00c800702360adc7d28c0b1dbe1dc468e8375014d0ade1f5800705ba412c1de868717b5006615b800701a20b7405883bd00324e3a15bc30707d6001c5258fa5056e292c16e83b7077a0aa414490f7031a0f1c60583f7203e01ec7428d831a5e01a405c80831f261f7448181851c450c1e1f58307000d10d624d93c8860f302ca2d830722b50fb629685b087d7001c8b38fe307d5029e71480a71b9a065c6c443eb800e453c7d680df0efa07442c7883686970d2c1f583ec885711f463b441b85b601dc59143fba48a529451043f181a614621f0c20b048106f60de898e8727211c233438b8fb61f743e18f9322760432198c0e506610dee1698772834f2f0416d4007800e1cf4003902f06f6197c32b931104ce3de4339863f0ac241340d3437ba05e0f041e183bb03be3de433981a70ede1db416d83c70ac21e2431c87a486eb1d2c09f80f1231a04821b6d3910b2d06e623e81b882bb41b40ae4089818602221a5c3dd07c1) (ReplayFast.packedGroup 6 0x48e00a949c802f2fac00a8099087a1814303948b01c2333c03f8b36802b048c00a8099087a1a0c33a8f79038a132c0bb8f69039207140a5816f020648ec3028123002e1a1437d801502ee0e5c49286751ef2331c5e88c6112160a4c488416f8d06048c04c843d038a19d4265816e838b060c00a41af874e0912091c14b002a048c0a481c501ba19d40d741238e7600540e280dd024506be3b081ae838b005444381c50f9e1ce400a81c501b6048e0a586750ec2048a0e2c14b110e071433a8761002a052439c908f035f19f40d781fc838b23b40a588870e6a026421e8e3b0cea1d8400a86850c0a48ac0c182b3051a256c6f7841d116d052e0c28014824719f40d78ed681c3026462a860f199d0056070938301c207844438099005610f433a814b0e6a09bc3b0922b0246037c75c88211dc220347e1802d05a2213400781c5025a3d643e48015020637842a5833102de328c0be8f69062230b20b7c0990c0a078a00ac1e1110e1cd4915814b02463ae433a876101c209bc06f8ee1109a208440681c5025a3f0c00a816f095a0ffa0e2c607063505be091916701c1048e0f086750ec2026421e8e3b03a2048c081878302dd048e4438735245607840a580e10c0e18240e284e903d61be4239812283a3221c39a867503c21d8414f858b056e0744002894e856f221c0a580e10e6a078433a8761053e07140f5858b0cfa48ac47684e91be22c6c0c588650bea1db45a38de319950a7e04c843d1c7605bc00a88ed056d048e04c843d1c7619d43b08df110b60a7c3ab841f092e2bba070c1e10df6038409182e506461ce4302860b08ed0ffe00780990c0e182429c858b153611d4679920d09450b960f0812305c90c6e1ff89488247221c33a867d0296038404c843d1c76328c0f087610c16459426694630eda3eb400291fd09e64b6c81680fb02fa0e44091890885cb4d8c34286750ec21ce490282b309ed0a3634286750566026421e8605198e32546848c6123ae0a32091c18d02460b92070c1e10d0a181433a876106361ce491582b301c22e9428c895b116e107458d88c4853f02643028d0918c230bc5e840e18d0a19d40f0831b0e7248ac1598887028a1d8437d86070c121f4c0b7858b08ea0a7c0708397013223145968cc7095e3302070c7d3245628340be80e11dc6234a14fc6750ec21f4c0b7868505661bec30288d9084a44940be81eb1ed20e5c081829e884b1f4c435431b83c219d43b088870e6a479c212858b063637bc28b81032409145e34286fb0cea0c8c159851686370c6c44345178d061a143028f6911da238c0a6892512562464571890c89ef181452d8b0916023f144e74425910e181439a91e70a06026218dcc470cb2325214fcb2d171a2dcc5cf8b811bc633dc5a941e1813210f4473831b0312026421e867503c2037c15241e18cea3de418d8189110e051400c867d084a1ce427b826f02fe407c7b481c503d62a34172829f133a0784a0c85f2853f0a7c62344258c0e1824443801908ea145c18d8189028a233c952873504e238342ca8d31084a125c499937c884b311c6308cad084a329214fc29f103d145e04c847b090633aa212c42519590fc628b931900b24df218dc8870636006404c843d11be1ce496d88e707e214649be48df813210f446f88e78312328a46fcc690635196604c86070c1211d4677847b006a00fc393802b0e6a32b40998f0704b60c947ad8917031a31e483a832718250c6e18d8659013210f471d87d3031221ae24b8b2c863719649118d09013210f430287390636475c5c6416f82de2d9232cc86b013210f471d86070c12221c00c84750c0a19d439a91e71ef2196484d824b18fe237c0c48497165a001c10648df813200ac6238cad026627ba46ccc47084e32520b7c0990c0a05ba469c099087a18143038b2d172a2e34a4a94a70c1e12c45ea4887910e1cea467d47518fd23166708abe903f02646238cfb185a2f4460984b127d91be66f880990c0a207a18dc099087a1be437a860504d60c6c627447788ee385a45bc0990c0a2f1462a8c2b199d22d62fa83f50be5221e3028607204a1cda43ec9231f4921ae01f8c43019630d242dc099087a522c6608bc517ce06e465e41af835e1332426c099087a18143038c4718764f5ca5487571755207e6188c3b177230bc625451980b214623d2c2db00ee2fa2322c2db128a19144a4479980ba1eaa27cc1db26ed10ee16d81df0f490e3e3a7838f14f508b64be82b1130a1e6411640798d1a13e403c4191887606446a881a11b3906460c8818f1a6d1df67f1902f206d001e00380048e531df4394471990d62bb238ac7190e291cc640f87608b0f1cc42c34837897e4b5a234c73d08d107460e8894e903f006439d47e389ba4462206c25f081915262b993c50a91090e31b82428f7314942b947158e2a2aca3bec2bd0ef91ece71e8e55057e35d21b8c14306e107c601881f085530aa445a915f284d1e9603b8b648f170a3c10d477f95122c2c57e8ec115e1187e328861e8efb0b046b047758c8e192451d477386c62c123a8c4890b0d1ca671b8d668e0f018460846f782764602102d19f04da1a9c10246a98d523fca350c6a11db1155e35b86f689bf430477b85790aad0a9e38e83cf054e137c47c46f78e3a172480b46eb8fb6240a373c27b0796261a2becd5d0e75))) (q (q (ReplayFast.packedGroup 6 0xe74175874726aa077ca318fe314562d14591820b0d8e09ec248882f279e22ec5b185fd0d922d845b294190615077e0ef8b648adf148c41788091456026c3734523879a465482c89e688533b0c0a783cd14ea322a185ca2b152e2e5c368430795ee07263c38b64814317b40e484290bc617bc2e2830b0ade0c1c58084cd05b61d247f18aeb046e2bdc08190590ebe3c8c0fe8a5b139e0e6c32082e701410c1e3c08b53171a0f3c16d830716ca040c2914307879e1dec5cf830714e650a42dbc237165915be2f1856f03910c2e185856f95fa116e3c08b8086170c2c50484cc86170ddc1858b53160a116c291ca73099a0c1e1ce905913e20c1c7f18b2c86170c2c9a984cc861719e4a23878115e2273c24a827907461a5c1bb8a1b02e60dd446d8f710ce1072621485ed0bc617bc2e28b8716160c2c55581c90a4616dc5b5852515d240e42b7842f0ef916de53c8fe3166620ac4498f7127a1148e2f791f4839317bc2e285e30bda10a41858aab16160b6ca5082f106c21d240e4873a86172c2c5c38b5905b616dc5d3830b16d6177c29185bb28522cca291cb591e82224c7b88fcd0a45177e5b5851f16b2125453c8b6b0e220bb41e483250e8e41645d089f70d7209e43cf8697237e13dc35e430b970e12540818a79073a0bb453c835120b227dc7e68ba1105e20b435c93bb10221b8418545b796161e1c5d045b187423f7c48f88930cce3dc47b5459b8e8e3c6a291c3bf13ed10a62f781ac86931d7486489ec85972bac3c08b2c836b30f42fb82dd1cc106c62e784950d8e026c655827b07c6053c5de81b1105e20c474e80c7101221843eb852305960d2483d81b5049e11f409684288a1311842ff87470a42125446b9295234a217428486628acf14842e58c8a8ab305545af451982c24a9a28bc6b91179145628a892f148219245214515947e1dd451e4475a8124b3c23a4477879211da287c2cf04ee318a01ec5fd0e1e00f2282d0a921dd13de2ff908889eb0e8c18344f38dd22f82163c09b1012218483d86db058d01c6174865500e113ae0a7870905d60e943ac87e111d219bc73e44e986361cea272cffb0525128e2fe869b1d89125e40e90ee88f33efc0f4447787424f8215bc73b061e0ada239c5ff04f63b2a1c7c14f1da1000e001838e80f3000c03c420580060812222c0031fa910b600186f6884b000c8c5441b800632ba1ffc003232d0fc60018e1087a7000c8c0439780062cba1c9c00318dd0dce0018c1c8537000c14d4323800621a218dc00311810c4600184e485cb000c76d4073800601ca170c00328a50b4600185e6856f000c9c342a580063cfa14fc00326dd0a5e001931e8527000c82a428d800613d2142c0032289091600192aa8457000c9454213800647320fec003236d07ce001919881e3000c07841eb8006435a0f1c00311ed078600188dc81d7000c07541d18006159a0e4c0031de90716001868c8357000c37f41a7800614943a78ff128ba04f414b4195885a119a0c9c1f30eb105be44f92fe8247000c959402d8de200b207ad3770325038680a82e121cd02ae13d904081330b749b584da801f120c007408d8b6e3d4202ec70f09d5005635d801480b71c4c38a40598e1a4fa201fc13513f900f639283d2806f1c3c607402d8e42156200bc133035500561e58f12800719d43418099087a000c00a81e1030a05dc0c187611ed2132c0e44015802e248c00a40178006026421e867501ba060c152401591da00540f08003013210f4302860b1c763e940818185030648ec58d849713ba08bc53180f5002d0056001802d0292078400a80990cea166c0818185030648ec3b08b1b006e12d46f18bc4806f026421e86830cea005401680030292166c0c184cb030a2c6c3b0810324760744136949714c6277407a9440805b1bd42d880151246069a007c4b1018a4b447ca850e80070054303803f007600f43cc800327ae2522001c03f002a18143038645002a00fc3cc80591a1205bc95e80150f3200e460b803717f2065c096803b18fa342401e82d1001e016c016805d01324cd45ea877700060c941938373196101fe1c98792807f005404c843d038a00fc8168f33028a4be201fc08d03c6078401f8123020623b4320809900fe12d45dc80ab163648ec07040ab8c16182407d802511da0fc49be817f09e602ac5db8bd3032a4b2a0f1c1e1007e023424b807e811b182c30481e1007e048c07d8025020623b43208189011a2c6c070c60b0c0a08bc33a87611bc603849464123802a181430387a4807f07840e280990c1618240f585390246312c01f80fb0206009403381e317aa12d404287b10f6a3e4c41f88970fba07f401f801505b6170c3c281f683fb0264029812d088a305c21693b719e5078e3058609004a19d40c4808d0ec2078c66741eb83c2071400a859320ba41fc0e881eb1a0214542ef887c83d7005404c84af0835078e58d8de283c3048c68480150509074600a87aa838b005430386f50b6218143d281230dea16c404c802b0c0a19d43038d091896341401f84850a7604d45b0893911da2d744918b691f4a14142df9187038a4b9c3d38a9b0b96152c67984791a150716302860b0496084c1158c6482df00dc01e8c7b013210f471d80150f3234045fc84af0f6e24c203fc0150c0e181403f8b37125e2cf20a5c0df1f11) (ReplayFast.packedGroup 6 0x243c48d8c25128900ee4a78d870f0500e601d8039078e182c48a83950c120d34490460987a224b21cac9150c160f1c304839507d224721cac3c70ede1a0448283950f05182e48a8925079624a21c7c5bf071d182617c8da28c0f1a9ca01460582d64a9a2fbd35b0315022e0458b028be74ecc83045b58f0a2a2228ac4990a29081624c8103067e08122b0d31d035509f6357827d0389152604a8d8e840b401c1028eb48a3311bc82145158d5e0712284c71127e5115e2f4851886e71ae4248850b09c10d7e122873a867f02542298d8e863709ec28443118a3e2a9a162c39b219212aa0eec14d1da506260a7852105da0f7c1b9875505890616063835e82b314947c0877c816b3af43ae8456801f3de435286ab016a003c3a4854906363fc432f40b5801e162c32f400f8ebe07742f58d870bb63f8c817833f0ac6162c2b0903b26620fe42c580071ef21ab47f1902f078e077417385250e920c44122927702b20b6c289839b030a151c0c485f70b6a1b7c0c889f90a2a02d416780671c9e35940078d208b6b17cc16d41599ef21ab4817938d14ba2b044e885b502b10cfe2a4833f180d17de4d7897912ca23444d645f3a81a2c122a4c5250a9117b62c580048bcf178400243b993460a861dc85ed0bce26242f989a902ba416408182a1205e257c4bb8317133d17ce3c0898e8543263c2f382a1131117b64c7943105b511ce36084728bcf361c1dc40ef81de418a18cc61b0632106c14b8c0889db039c27681248bbf122409b87a28b57157c1ff45a7a2fe44622d0d16b0661164e98685dc8a5f150c0d5450f864e04b488f4505826a123497344ed8abe08aa03ac07522850a96276903e840f2d549bb83350abe06aa053c0a7076e09fc4648f4d04d2081c06f80ff00c9081e04a80a7098a141413f83b70e9e23241038296814f0edc282827f11920884357850f054a025405342a5854a453c7a64523a29e1312287c67f20963d341db827f119209a406f82e28a0b058c282850e82c70c040b190228a1f3d3487b81048a0b09fc1db80951efa44ba26cc235059e09dc9bf44d18b824252222c7250a090fae34f852f0eb10e76391839c87af2a241fb8b0a878700bc060802725cd0efe30b845722ba11621dccd1d13450e7636082351e51041e7d2810686fb040c2c943738e4a3362078c0f11df90ca67d683288697053c2e784950fa90d2646686dc8653001439d41c993e60b6c03b81c886173b7c06880ad09f6006c8e243079fda048a172c0eb22da188215bc7410d41077629282e482bb361c0ae8175a05e05d2048c3cb0122082a0bac2ad0bd2171400a8fe308ba05d40ee83c3056d0776864830a82eb3f8c2e285e906920ca42f79463155e0a241cf82b70ec2144c16e83e50ce61a3c64281750ede32a40ee81d5060d0d2603b82db065f2b1c569823715ad0c1e1cf8306865301dc16d8afd15d608dc580430b80ee0b6c4f58349046e2772183c329190237e472b8e5b1b56359c6ed834b025a134426c89590b36499215bcfe328c60e6c1e082b70cb60c1c5508b7d145e2ca4a2a8fce860f0c1c5318aeb13ba2c1c51143078bfa01dc16d82370d3629bc1f589eb169628b46dd8bd8856f284455f8ac714a2271c2878ad682bb00546c38989131e1d7c1e083c312ee257c0ae82a1879625aa0aec07705b60c5c817899e802b0054567867716d605740e4899904830fd40af83bb21f9077e1d48240839319dc5b58015159e077c1f98a9702ba2bdc51581c913ce2bd45b0848f14ce0ea417483510483469c7f085a683bf0054567815d07762bdc51581c913ce0b3c1eb82dd1caa0ea477c8a668393057400a83b9159d05761838b68802b177c0ef85ab152e00544cc83df05da2d941ce8a6715ee07245ad80050e4a042439d834f065e205c7588fcd02b907262d58a97002a26641ef82ed061609041be88310f360a843a5839d14ce0ddc7d693db03921cec15b8b450b8a0c3c5ae81ab092a526a185caf7073a299c1d0839f16d20efc4f342a196ca001c0e44241802a26641ce8a67029a053c1508b5c83932bdc5b2875f0a45005657b843b0b562a5c5b2874726aa005432081c913ce09e47e6839f05ae20bc40488a328c628ac1858b450d761b9c5b086d31d0107261ce8a67077e07245b4401596ca0e74533801502bb279c1df8522802b0e74533801505ea16ac54b8b65073e090451593b90da100560ae80150e6e077a00ac64106e6005476e85ab209a518c2f48437120211c400f9360802b19045b18a2b16ca16ac00a8a9686e716ac54b8b65145652345b18015846a20a4458879d002a2bda0aec74b16ca0014003837305ca156c2228b5d14560574826864116ca1aec002837316ba0b942ad85ab152e1d1c9aa8b6308e612547798b4482bb2d9451586bb0b562a5c1ce8a670e8e4d5431c8b6302ba08d42f388c708e6168472445e78b562d941ce8a670c8e190c16d8b61211a2bdc4f3839f061516ae2d585df8cee2daa2d5cb65073a299c0f985ab0bc6177c86082da8bc7156c00245df8e4e10ea2d5cb65073a299c1838b6908760d84860876d000a19cc398456f8d8e166a284c7210a110e765b28af70cee2dac1ce85238f0e2da21cecaf7073a266429188310f3615bc5a28ef31f5a50e42e28b5b16ba14840a785ab09263f8c591456f933215bc5b2439d95ee)) (q (ReplayFast.packedGroup 6 0x326c5d88131196e0a6c099c00b1e1504c60258cc308fe00d419280110c0217fc2fe802b24aa015c4118851108a119c224857b06b6014e1828f0a809b099c19d8c9b06822ec4026805304ae096c0798c5319020a6c65b8133026a2a4465d8139026104d608f81c882670cec025873a826318042fe86491c1a019465f8be501ae13545e184b10a1904be5d881aa825b098c307412b8aca32ec01a801100a2120497541138192031c65f8c8104c61a82077c0c1017601ce5e1923717c9014e5d8825118d60d040d540518c0217fc2a5856519761204233404b864a2ec430186010bfe17f40258053187233140288f0b04fe060c29c854718d62f0c65b823b096a1fc441e844a8097012c64d813f1762092c128825718d6314c13f841b00ca150c2af8ec680a7012c64d80e7064a00445d886030c0217fc2fe80511e1614e42a18547084a32dc659840b04fe31ac11d87f10fde20f43ed844912ae013c65d81ed031a45ea028c13f17620ffc081855f0b29012e5d8820706720cd419d811f00e613041be40119762180c2ff8051002230e409a8133025a330c64d8c0500960c9419a833b00e631ac89b81548097004461c812d180a039c0998c9b026a330c029812b176218042ff85fd035213b48e8854b0a72151c65d9273196d00460bb8010808306dc07740118022012c02986011842010464d8137025e330c6028bfb16aa06a4664818d037e152c2b28be51976011626e85a680833084008804b008a01040958bb10c0618040c18cc5178601ac08981a3180a04c40728cc30f1a1eb494f83ef196d068e0c18bc316aa039c5bf818d037e32cc5f2901f17be3204629828f19a1044e0258051062603e40aa87eb0f62044a0aac6030bfa0552008c04b00a2180c2ff83250022330c0988137180a326c0bb80e7066a0cec6108c6b04761fc47c9811282ab0c1418f829882272ec40c18cc5178601ac042929f095a32dc14b904f0455004619280450082014430186010bfe0554602801118d608ec3f8817706b100460aa8c05025e326c192804b008a01045d886030c020cdc6598177030633146108bc303460394035878d00221eb43e4929f022632dc2a580eb06d90d6661080e50f1e0cae035830d83062f0a184c06d056305dc6104299843a314a0aac3250096014430185ff053206340db81c1037e30846598be500da0ac4635823b02aa4a02158c299023e2ec41a0807302064b4a14cc0e7064a014c0288bb10c0618042ff91b322f6152c2af8cbb07fe119c42787f7047631ac13fc34100e508f6a46832d172908be3c089f0805b0c0c08485d508c200b210ad0391e0a1ee2106c7af193d0806888821c83d70f8c24a85cf029e222c37686e10dd21bbc47d405b899a3f8c02d41518e8a125428b40838b7a13aa02dcb6b201205440f5820114f2147c2dd870f08861c4c02d90d50a79016e1db827f20b216ec221869b0926147c14486410e1e17f43a2887110da3efc42b8e7b111242dc87984b70ce639341088215010201ac062814d0562020c81191790f620b9c17c884b0fca3bfc31d805b041a190c3918ab4841b1a6c24985bb088612dc2458baf262a193a0f5c1eb15c108060a8820d168107ae5b58b33040229e4306853f10de23bc0f58ba6840341640a841eb8b7e0e941f541518e2629e438785fd0e8a07ac5b5851f045e24dc49a89e315961a7410b82eb074609e41848fef290e0a6412e84c7010a1ec41868ae30fe6204c40781511f7e3b0c3f28615232a10fc3c8820106560af411e430987460bac10b851f0c821c3c3fe881106b20c241a7872b0e722d0a11ec6290479131e0358ae2845f07ac5b58a7913ee2b841d186ff161507ae0f58b3280b316ec0f488a710e601620f5c015161627dc2dd84430d36124c53c870f0c1a131c10b81e907522e2431888a71152053404088591002205425b91a72256291c1dd9179045e189c5558fab03d5083682c820c8e2b172c861471396d62ccc78688a710e614fa37fc27905d6110c0f48c63114a2284204943c8a5714ac18081aa8df717b439d45d18ba20ee201cc52d1d7600e237cc2730b991bde2dd80148da71494212945c8d970ddc05494050da50f6605483d90da511ae365846a85970b2c5994281850212940e246f5802a2e4c5c48b328de34eb40c546df8f8e062a369c0a912d2264a31cc3bb0c710b3e248809b0d8e09ec3a382cf0d46439c04888050dde0dba088c12d1f2e04420f1c6810cf6034c0f1437587460dd22b0c0eb280100e601c8560814f00e405346d180723e0a272c03909c9052e01c814a8afb00e42be41478072051a35ec0391ba518ae01c862a811b00e4046455d80721572006c039001905b601c816c872300e41c8439780720e5a356c03919691aae01c89068d4300e47b9468d80721f3a342c039258d1a0e01c89b685a300e4168467d80723df20abc03902ad19e601c8c86843f00e410f467580724fe2338c0392845054e01c81528cdf00e475b46638072470232dc0392639196601c8f888cab00e4823464980724c82323c0392165191601c91aa8c7300e4851461780723752307c0391f21182e01c88d48c1300e474f4535807214d21cac0391e690d3601c880280f700e4778402580720092032c065007300e4501403b831a01ea01cc94f007600e47178783205e123c82c8949124a) (ReplayFast.packedGroup 6 0x12c008818d006601040e581cd039e30e45f28cb319920b042078807014500ce0c680db1902000465f80cb002230840198cc9038607640ed8c3917ca32cc207880716f500ce6108001197e00cc6618489031a036c640804b00222ec401a8cbb00a207040df8cb317ca0b0426b80a30d0e1eec256888325ae14e42c0854b0859014661080351976000465f8033198612240c680db1902032c0258011187201440eb8be509ae01b404f81a90f76152c1484051885e32fc244818d1902032c0088cb302da103c0fa87df110649442a5903f08ea281201ac001197e00cc6618489002218049a4854d108e21fc928403381b632040008cbf0196012c5d8813f006630e407381a90a8e3c2c8e8855f09da106c65d8c9b18a600d423e8d248067000465f804b0c0217fc02081c1037e30846598be5085632ec07391d08003036c640804b17620004661803318723e34020824b184203c40c681c1037e32cc5f282c1017a01b404e87bb10721fcc0298c6b04ce333402881a880670004661804b176203c40c680db1902031c0008cc3027e012c0088bb10c0617f40d485470abe13b47858c9b060a106c12d81ef264a314a000c04b006604540008b5480ff18042ff847f00fd04560138bc30272036403240018002333424680db190209740c68033022a30e40638125197610bc08e811700ca034c5f2802f0a09047600892ed17ca00bc9734001822a30e406d8c8100962ec408e800118d6018c65d8123024a096c12a8c9b18a604f419183d282472ec4014812318a604ae01183192679049601a80c70096004430085ff0f26211c233854b0351048e014802718a6337c5e14063885e13bc25e80628003093c000411d831a036c64081151872031c02580111762015423f8cbb085e13bc25e806318d6014c3f7858480c74b7c31b820909ce0712029c6030bfe014a019c0db1902045461c80c70022180c2ff806100c6092c08c818d006633341398c45193631ac21081f50fb61fbc029c239057a0afc65981d717c900ce0c6824b018e0044246800118d6099464d842100a6212c8e54001831a031c00886030bfe00045f281d719660af420782390fea07d2000c0330c0617fc15f82390fde1fcc3c987bb0002027208cc04b16a904560258f8d01ba2d5402580411842092c09d80db1902180c2ff81c1037e32cc5f280bd0582056c3dd87f3109608e46358265188a326c0298ccc81b7012c0d480db0217152c06f80110272513432480651ade326c666824b04d231ac6298115198603ce399848d02de014a06dc0f31936036c08c811d0a9630e465f8cc3091203246618c3900224944441810a823b012c0d4411981b630e40798c9b197e012c5d8813f023233341388e0d00ca2f9406b8bc307a618042a585630aca332465d8d470f824b3208cc13f0192012c00886030c02097c245811918a609a40328c4d01ae2f945e1802f004e45c4034812b0f1a038c092411984be012c014812b0351036e0798c9b0096036c661868d0c1e04b4666840d04d231ac62981a9022b00a42ff85fd00a204ac0ff884e81b7036c09d80f3193632fc00884891ade0194635824b04e209a40198ccd18a6014c01488b91136015c49f80bf178645f45f240f384de203465f804b0022180c30080b701b6034406b8c3917ca2f0c0178069004e0454661848901e61e4c3c680e3078606348144115827a012c5d8854709d903ce02a80d7178603445f2806901b630e405b8cbf00962ec430085ff16aa06a40c6854b010e0c4c1098cbb08ce1f0493f4087831a3c2c29c8c72809b1fa47c985fd106e4b5c5e184ad010d012e0258cb7022a0cd40268c6b064a2ec430185ff0bfa039c14b8f0b22da0c14629824d2271012e08a8339196604f40268c6b0096330c19286030c0217fc2fe848501ce03cc1268253049e314c6668c8122da14e422488430fee08fc1618e0d17c904560258cc319360c9430185ff009a31ac128823b0ff222e40298ccd0fde1f6c3f88f93176204e40798cb700163c2c2a284251966045461c8177030630845e18027023209c41368c812496314a08cc3250c0617fc0268c6b04a208ec3fb80330096330c0328f8d016e177c65f41158022102c7d981f7190202dc138806480170c6400540f3864a180c2ff804d18d608ec3f8883d0096330c30085fd01df121422480738a763312026c04b19862ec430085ff0bfa0cec1a08c9b009a14e409c8297196e12142248843107620f444d88470fba014c66681ab0a4a048c548818d1976119c2a68cc917ee076461c8be501762702029c5ff0bfa1ccc12f848d0c9901361a18cb30676326c0258cc3064a00442ff85fd009a3334399825f091a193445c882706ba102c2048c39190204ec06d8d6e809b0d045d881ab06822ec4029811500e6320402682670676326c0778cbf019604c465b8433228e04ca077c04b198611fc01a80111f1a30e40638131196e413c2199147095a12fc62994ab1785014e0398c81068632cc19d8c9b0096330c19280110c0217fc2a5856b197611fc233884f104a014c472407381de047408f81190c9232fc079856b197604d405f80c500e503ce1a0812e81df0d045d881ab06822ec407980ef026a04565488cba81df2ec40778cbf019202fc61c8be5037e0e4a077c0b704ce3e346228c39022a03ba09ac04d0676)))) (q (q (q (ReplayFast.packedGroup 6 0xcc661802b196e066c66488c300c22f0c65f80110966151c074938f225a2ec43ee8f930112106c629406182fa014a02bc05317ca011461c8001180a065c65f801102fa2f0c662820d25f9014e0228c39000230146108cbf019200cc661802b196e4b24025c54b17f901160198cc3197e05240bb8c2103062f0c013806b00962f94067804500c9012e0008c0501ca068402940458c02180c0008c0502ee308407281831786009c018806b0f1e1fc465f80c50066330c008806104961e84028848b199900ce65f80331872019c022805709120004602801102ee30840d08be5005e21fc3a8858700950116033803318720004602804517ca06841584067806630e40008c0500ce03941584067806630e40338be5008a01b40bb832b184101160008c050a9e0114664406d8002301401886030c02219c3e280570f1d019e65f803318720c240298057804e0c32029c0bf005632dc0008c050062004430186010f1e014c3e284cf09aa043465d854b207d014e30186011745012e3968c9b22de3332019ccbf091200046028033031e065c0cc8c2117ca32cc2cc8cc5190205f45e1802709661c640294045805632dc0008c050a96154492c8cba806700cc65f403f8c0217fc2a88466806703242448033008a005403b82db007e15e40158cb7000230145d8854b0aa232ec76691cf22661b8c4ff861d05c901161dc802b196e0004602853918e6152c2a884f1197617c481f4033819212240008c051992153c01f402b8056330c2fe8601006603ba020c001008a3012015c033005618042fe8041199a121c223806d1872012c64d80670002301401880110bfe17f40a58c8104ba031c02b88b900e71b5c325404b80da30e430085fd006601046668487088e05140158001180a17fc12f809d1902012c65f80df0d4235bc1348c6b18a61cbc190864d11721fe2036c5fd0c0200cc0208ccd090e111c0c1807280830514019802b0c0217f40208447095a01b465f86491902021c64d809d0c6630e204ec001180a00c40088184810f01b465f86010bfa00cc0208447028a1a1406c8073998a12d45e1406d8bfa180401980410096111a033ccbf009712bc6624041828a180c2fe8055009e120c23d8cbf1976192464080091872010406e87f125521fa4629821b051e0c32004c001180a0024022c18f032e066c6108be5267e3322004c00917ca18d40698c9b00a21fbc3754009828a19246408001180a01143418c451936002463540458c0617fc06c8bc3008a31ac15f85590471011606c8bc300d218dc03384cf013e45547ce86eb193500ce0008c05108620ec3fb8f9d006630e40228055090a120c243847b198632fc6668cbb0096320402880d301b22f945e1819716be4ae415f84cf18d6019e9a08023048501460008c050c0617fc0a28683188a326c5b38c6a809701142438ccd090632fc2428cc3028a1922022c033187220ec3e1884500560004602804b1986014c0a28045018e03240898051190232fc6358c210296143c64d4045805621140258cc300023014018801100ae092c0228c8104b6097412a8c9b199a314c39a831f241d01160008c0500620044422802b00ae092c0258cc3028a1a8465f8045189a2f92022c04b1986051441f87b11076211c01580671976011406b83451785019e30085ff09aa1192029c001180a00c4008818f032e06646108be51966166464080c700ae096c127825d04aa326c6358ccd18a6080c19b903480a303040be8bc2809700ac41d80331872012c6108033187220fc44a883d11021f74008807302fa33145e184b5018207dc2e187850b11012e3e18001180a00c43018601066203941a385510f1a332465d806700da01ac5f28bc309f603340584045908a210c0008c05006200442ff85fd1dc2092c02b80bf01962f946408e0d1ade19641348ccd18d6326c0ff8c528083000460285ff090a120c243847b198632fc6668cbb029203746228147255200d66358c9b0642314a019c83b005600be0008c050062180c300818302ee2f0c610806b01ca1e32000c0110c0217f40258001196e039c0d4854b005e32ec8e88cc3090a00cc42084488067039c025802f19764744661800100e632da017c02f00962d540df8be50352152c0c68033199201046108001196e180423d804501720c32019c02f0096070c5aa402f8232012c0178c21039a073c6598cc90352014c2a58033197500be0008cb7006a330c2428119009600442ff81a90a9600bc5f281d719660144029c04b035230e402980c7019232040858cbe80a7012c0d4856b0a96000465b80351986121408c818d187200445d886030bfa021c182841b0426314c1898c9b0816095c99281f4805f012c0d4854b00a633240008cb7006a330c2428119031a30e401580111762180c30085fd005e02ec0438305008a32ec2b5821308360c4c6298c9b04ae0802029c001196e00d46618485009600442ff81a90a9615b4028d251197621fc4238194806b012c0d48119031a30e40008cb70c0217fc2fe854b0ac615946648cbb08f606544248839107a1eec44c8447095a00cc610803517ca075c65980510eca1772028ccbb099e134c98c8cbe806b02ec3f14033800232dc23d85ff032a20e444c8119031a30e400881cb039a2f9465984dd0b2500060258b5501b632040008cbf0196) (ReplayFast.packedGroup 6 0x2afc0508afb0e3a036e1ba8a1a81b341644e740d78ca218f48e3880a819f2c2c6c3902f07722afc06780c7a0b2273c0638b00819f416470c89ce819b05fc00740cb818a0b6a063c2170e1e0e8c1758eae818b03140d680c701961c9c12080b71581032e06381ad018a0904a1540c78e4e02dc58281ad018a0ad481780c50e4e10ec0d6845706ae032c1d182eb0e8e031c05b870516e62e3438b852120e5032e3939059016e27c2028ceb508a20142062cd87018a2c1482c89f107722b6c1e6936726d10326003875e818f2bf4a1782da81131d1404440c58e4e02da05dc6c30175018635c815100c1030e1e78316818308c43ff40bf879e0f6c4b940bd8206240205dc279092a1d0c8ca866d1ee223e46a940b987c6027a05bc73d05b61e2432f875f1ef2123c82c83bb205e19cc52d89cf157e2c048658c90816309dc13d89c48153026c04840a5879a46fa051c5cb0e4a1d040c487530111027e04f882f111e0d2a04fc27b058d027685887cc812f0374032408985da0f7c290866b0e2a148492b404788da011a043c7290f6502169d780f481030d3c1cd841705b101fe16c8e09080a103c725407b81d208aa02ec5fd0886124c34d82790a3e1d1c0f4821700ba2284a368767117901de031800b1e9d01361d0804c80eb2c04575946d15f901ce13b839c80db02a4365898c80d7359c36d8d7680d3035464e40678a5e4e3a031c4530d4e3d3c8b284ca80a3471c028406191961b7202bc461115a167a02ac69303d5014e24e862b0b22404a028c4710c7d013e3a4874b0999005e13c8016809b1a7c249838e80971d1c25d4049873e0b3a01cc74d0071011e3648e42808b02542ae40438ec60f62020c02308d500fe3a7852a806b054c05340338b1e045c2ba40318b820862017c7450ed100ae3a2868880530fa41ef8a10804f1cec346873880430744930401183c60a32005c51100c900263538453238612642658f6101b203fc0324001805632dc01986030bfa00a40a28547007e00045e184bf01b2011422a845d00ca314c0108097271e0a24846821b0fce0142000c02b196e00a42a381450066000460280110bfa0024640814b01be1a846b78269006a326c6358c530fe21fdc19387e90f96497c2ca83050a960414071810e8013010c027802b196e00a42a38027006600046028009199a120465d842f25ae4a4c2568cc900161eb47c9802f0fba113461c400b8066021497d806b17ca01d46104009807e00a40a286030bfa002c3df800900ca014413687f118a61fa43c5400b8086013c01f802b196e00a42a380270066000460280310c0618043fb87ed00a203740698c3917ca0104034800b0fb600243dd879101c64e3c0aa8c9b0842160a004c0290086013c01f803301ba30e40048cbb0082034c5f2802b196e2ec495c8b5f09ba0b0415f8cc9196631ac5fe83fd0ab606ac19e83e0801700cc0158cb7007e00a43fb805101a62f9403480dd187201043f68547004e000460280311762180c3008f9d0f1a2d7c07182bf271e31ac0aa800b1801010e01f8029004e00ac65b80330002301401880110c0217fc02188470fde00d464080c30f46226c0238ccd00a2037461c80091976012c2334047807e17fc2fe8072806b00a40a28033000230142ff814b01be1a846b782690069010e01f8029004e00ac65b8001180a00c400885ff0bfa22cc3c980c1018630e4640868d07fa3334393864c807f00ac65b80290a8e0514019824b0d42320412d825d04aa326c6668c530c3624f2014ccc30052011c5e14029808600a4019802b196e00046028837030605f465d8c39184211fc2d0803e808f010c0198081008e314c026826b00910136021804718a600ac65b8bb119360134666812b228d0136014801101e501260a1916d01d24b640c540478066011c12a82571902326c06f944c808f00a40088047199a12340798c9b009222149744049804e0004602803100223d645ff80b7289a3202023c0270066000460280310c0618042ff80471936012461c80dd028205dc6228c2118d603940358795064101260148027006600ac65b8001180a00c40088bb10082030403f811119760c94193806318d5011e0218029004e00ac65b80330002301401880110286051c3418649187202dc640804100fe07bc65d804d0fb9010e0148033005632dc0008c0500222ec430185ff0bfa14e40238bc3009230e402080c1008631cc08881ef1976015424683250fb61f743ef838b085e333403187ef0fd2220c256928518d615fc62983210e4e087464d830506e101260238bc3056200a401380330002301401886030c020394035878f0f8a219c0c681a5034233249978be4808f14e40148001180a05f46108047030630e2014c54b0051011e964804f0149010e23f91d5007d00a6019802b196e000402b8c04804f00cc0158cb7000230140148027008e01240218c531786060c61c8041008a330c029853903e2152c02bc54f0aa233241528cba80a700ac65b80330052314c0138bc3008a330c06c84bf0bfe251c0008c05106e0894827845d224e32ec03d8573199a154464d86e30e662502022c0d9028a151c1128064806732fc0228c3900a633240308bc3005632dc0198cc300023014662804b18e1014e02b805303a60ee4662805700a6011461c8001180a066465985991902)) (q (ReplayFast.packedGroup 6 0x1d7402c8b7081b702fc9ab86a31f5a036c81780bf14e22b5c5a783a90776000458e8a2e81b714e421d82370b9e0164532402f8a7203a437b80c1078203c457d8b05005e05747d6875d15e22c042e780da805f2a2429c843b07822c1435186f70a3e010c58586b70e3e043c55f83fb04f21dfc088802f0e1a09d2088c5fd0bfe2c0428c8b02821f19d4323815f078e174480b40f1878203a406080f1021e0444089867527fa191a089c78116e5044628f875d0f022e3456d8aa50bfa1c341cf8462821f14e421d83c10d46124c3a28ba116f22aac0868ae1073e09e47e68001105e22ec36786b90d6a2e4c5ac85191735043629c8ba10dee19d40a68e4d111e215c07a8b930dea1b3c221828a81eb1a9410f40f18a720f040ae906b031a0ed41fc40e98a3e14e40608b2501e22b1c575839f04f203a2078caeb077614e45968781166603c43ae8dac81e341645968cf501822c940ae8fad163e2c7451140e9965a1e045998fad02ba3b9c58f40c38bfa03a2060c0f10186005424780c1205e03cc07a81058f0229ca07ac0431fc60b2c22d905918be1e0444789f108f22e32079c043170e016c5c940c1a05e030c21d815d01ea3f8c00a9059020a030463689dc81830414061843b02ba03d42a58043031a42941e38fe3091e005407880c1073e4d5c0798a62820b030c21d815d01ea152c021818d214a0f1c247905913d629bc5be8317018103d602185c50b9617547798b4a8183152c02180c3087605740c690a51fc6123c00a80f101820fcc19740c1a0b203042a58043031a42947f183f907760f9416e810501ea2a3c531803d165104160218a6f1c562df207ac237105629c424b8aa081b720ac4478857088613f4a3640c3891e030c078905901ea036c11789f681b7041406d810b9b0e2b6a06dc0f10186036c08280f505ae1e041d4854b00862e1c57087450a420eec57a8a7d00022e4c33d810b155603a639280e8821741640218f190369041607880c301ea0ddc0b980f1018603d406d902f20b201b43c0905913ee0c5c5c940f581b61d7c7f18f79205e176c1cd86730d1e0f1c3b685c501ca03d41dc946307ee04145c680c90df61be439b4105a0b2010c2fe831713ca26cc4f589f11386125435c859a81eb176c1e3875f073640bc07a40e58ebe0eec817905915b60394064904881eb416402180f313ba26cc4f5827b19a503ce0218279062e2df46698b2881b741640218a73137a29bc29080db01921d7c39b86fb1fc63de42ed839b077609cc5318673078e1734528876d283209e42e28b510771036e06d8a72818702dc16d80c5018503c605f80f1020610ea078c04315fa02fca148aeb0a422c14081801501e22c2c38e8c5f0aae172444683c710ee3be426f83fa81e302fc1e08103002a50a4575804315fa05742e5823704e903be00290c081d31c3c8da401180224002073c0eb254606aa040c269228101fe16c807f0102102c2108e54814b1b3428a4043808605843ad848f0086292c074801501ce029405f80ef0f022d4a077c0bf20b203bc4de82a713d103be1e7878114e625445b940e99b0e19a4073c0431b0e038c22b817481c7361c5708b0b20b227dc2478a790cae2c1c51c407d861e1cea021c043006e038a021cfe3091e01f402180df94e61e0453c404380fa361c82c83b90086029481780e70f02037c57040e793e22cb45d08adb16a6176427a407d891e01f407382db018a29ca073c07d016d036616d80c514a101f603e80a51b0e416424780430ebe0e6c7bc8431205e1a3c06c80050e6e190407280e913ba27944fd91ad01cd03a613c82d701d2039c40d40e994ca0c5c5a740e78e8e1ae4248866d069103965288ad7138e3f2c50840d995b640bc4f88a7301970c5c5c6407d9b0e41642478043014a20d4614859700fa0314175919505b63b0c8178bd91bda2e3203ecc29073e165a021c3b91b0e032c021807d006e0f341ed8ae081970f1c2ed4043808602942fd82e107a902fe01b8a5a80fb02fc03e40439b0e010c06583c71d49032e1e387710776010a05fc0bf01b200dc53040a581960294071c48f14b5037628e870d0095032ea1c80a50196036e3c0848f14f1032e05280c3891e29ca052c0cb014a50e46c38adb006e40bc82c806d974227c40618b8c8087010c03640a5a87203747479059006e036c0de902f13ee02945c940df93ee46fc5c940dd9b0e036ca1c8ae081b71e0401b40d987ce293a05fc0bf12f60f3452a40d79fe21be479140cfa8d21382063c1e105fa0bec00640bb829a14d201bd059139e032c01b875f205e176c58283bb000e2c041e38379157d00de6e080d9205e2c2c01b83b9018e386202ec6a501ae4b5c30f4037961600dc6e080cf05d61d1c82c89cf15fa09e4a088a4b1d1e05843b9851315d62bec5789447254e16cc351871d0ba6124400a851b19fa1c448d240379b82033c0658b0b00ba02ec581803715f6244c2c58158806f41644e78b050a4200dc38040bba0b2273c05d8afb0e3a172406d40bba0b2273c0658b050d2e0e8c48980dd08de490c05d8af080bb005406f8b0b1b8241644e78b050d2e01747f18aea80bb41644e782790a3e1c4417580cb060a01742498b010e36277c58140dfa0b2273c5858dc106ee0e8c5788b050d2e05cc05d40dd823e5172067c0cf1616171482c89cf1b0e) (ReplayFast.packedGroup 6 0x3cb4141839905ba0f9412482e700aa28cc5ca8aa502922c1202ac741000a1e1c52d8afd15e22a2450d8b0315f61c2c290887b00e1006600c805502db050456d40558ee217bc1dc80552876152c3b786cd1ef62e04519807f960a03c45ca8b531296016419681b080ab0064a1d87710bde1dbc36680550206005403f814b943603b63c3808c80ff01fc1dc40558ee217bc1dc943b0ede1b3407680df1402299402a8a6e81db1dc42f783b91ef61dbc366943b01da05b40a58015003201fa0bbc0d91ede038a03fc3e300fd052e076876f0d9a3dec0a5416d811a28b43498083002a052e2f6821481db1dc42f7874b013f158c274407f828201fc50d8af1013e2bf203fc78702da028200cc1470ee200642b185ef0ede1a040a5873a8033006487e81770ede1a0400c90b5028e009c0d0858f0ee217bc3b786cd003243f480d86810ce603b403f819b077103b685a814717be0acc07641a18ede1a0485a8147033b1cdc855873a80331dc42f7876f0d9a1a0400c83b705ba03b439d419ba8763fc4098819c83333bdc86085ab060d06560ca808d079603120cac78714660f2c56d4193878e49c4155418f8bfa3fbc40086f2831319a457041858002166a0c1c67716d906065758059016905fe1f28e5e82eb273c02c805c82e705cc209817502e610446fc4175880e05ce0b98175083e3952083c059020e03120bac42702e737ec20e8e0e82e3194439b416f8e4a214a012c16b004905661dc8b8d14662d4c5c0815915b505b606280e5062202320b0c78713e101665c1805921d5009e26d90f7004e3fc439d81f90bed05760b384e480b305740b083ab075a0e6c3ab8787170229cc4f88a3320a60ec49b68b8d0206005402c876d006a17142db405987721b343b580591e922d4a0b0c15d073619520aec78707422b6a06ec5fd01b9056e02f858f0af9056634c81ea82ab0bdc17a865b085e0e420a9c3a50e160bac18d409d813a25f20a8c521276103b60a390b50e0e02cc76b80ed029740aca24902882930f4471c4147a1be05fc86e40ed87ca03b41dc41458b6a038a0a1c40305b500b611a86c10059050655f8787018904fe1dc8b810b9e2d4a024c049018904f65c081e516e504ee0518b7282732d4c5ca8a3306062dca09bcb8d13e22ea407841358e9a4ffc18e804282671b043919380820f0e84024400f801e041a098c00f050d04be00788c4825b003c234412b801e329a092c00f0955048e0078dee823b003c4ca4119801e385208bc00f1a9904560078c0a8227003c79c4111801e5112087c00f1f4904360078ad48217003c5c84105801e2a2a07bc00f150903d60078a9e81e7003c50f40f1801e2e7a074c00f161103960078b8481c7003c55440df801e29da06dc00f163103660078b98819b003c5d340cb801e282a064c00f152903160078ade8183003c5bb40bf801e2b0a05ac00f166102860078b56811b003c51b407b801e2bca03ac00f169901b600783c480bb003c4fa405b801e1ac2012c609050602341cc84a709520c040124059815e3b7c4be4049801e27d41cf8b088057148436385c700561b8437781928087062c07b807a806f125484588f111d2269415b402f899a003e017800f20b227c2017c02f006e010c7bc867328b61db43af80cd0029010e7f18539006e00bc0079059008627ac0ae89dd1f5a279460c89b2806f0304007905913d100be071800f20b208bc4e7400f891e0304017803700b2003c00a805b16f2197c2c59039087a1d240fe82e7073e29e4024865680b7361c570400f891e016400780e51b0e0362007c05b00b20304007805d020602dc16d80c514d9003e02d810300b2016c060805d05b603141bb8043056a0ab4007801d14e6032481c817f016901763af8f79091e19cc3b6805d28b6033202ec5db078e40bc02e82d70df60d3c5358b8f16e101760658a6c80b700bc00a4059805e005408180be8093085c3878bd6806f00dc24780bf021629cc3b19059018a0b6c817806c806f00bc00a810301e100be7f18d87005e14e4060804315fa2dbc5938ad317021e045c3815d1f5a2d2c0248a2c805f00bc02c8d7d00b200bc02d82f901d2030401b8b7917420eec0868639147229e40a682770d760ea40008180806f00dc1da8a6080b73cf402c802f00b614e4060804315f602fc1dd8f0f217a03d42e8821100e9016e29c8059005e03a435186f70926147c78783b90ba2168c4478781146609dc6f486c509e5016602d802f0a72030421d805d0142016405f40a181d200bc02d80c100ba198429c843b20b24d5c1dc811f01b60f0420a826101421a9416f861e81b740bc29c843b20b203cc3c0806d14e5017606d8afa80b700bc07485390182057402d8afb26ae2b4202dc53908761bdc7d68059017e4d5c5668a110b9e3d049cf90e680b341643a483ff06c24d741e08fe70d4a1052017c0e90d4614e437b84930a3e1d1482c843b005e02fc02c80df07521c4402d80f315561a9402e82e917422e6c2ff86b522021c8c27b907110aa0844869828a80b703a401780590a7210ec02d80bf0d46124c3a29059020a2e345528a3300ba05c45ca4105805e03c63c080be81bf037c05f405b817e14e402d81050e1a0ea40f482171152200440a91a72256281a06dc11316f1016601780bf0a7203a4060815d26ae036c5688a6b0776))) (q (q (ReplayFast.packedGroup 6 0xfdc552856f1465003600682db08be03c2006c0511702011c017803f03c200341c68018801b0bfc006404780a6011c031832500ef0fe400c404783122e84023806300ee2dcc1dc85d700a61c7c1768b81037605342bb8a3280c7004400a8063170101de5c0805300a200bc2f08605025a0c9401785e100a251742f0943b27b60734381405380a62e0455280510e9a00c42f0943b0da604b2018cb0500622e82029cb8116e60144029806388ae00ba029c051154a00bc58283b900a62b6c47080f100b2149c0f9806314e62d4c175842714661b1c054406581e21a64200801b1719018e51988e101e201645a980c70baa0772029c2f903c101460088014808f00440c14039829e020c1d282eb0cce19941c08833271500c63bd80f08023014401c808700220b741f28e74802300bc0318077051203c429c843b005e0044028805315b628cc03180870e1250dc1dc83e300ca2dcc5828059007209ec4a686c70136011c17382ef05d629cc1b083bd02ae40640184087802200e4031805315b628cc13d802f00a2253429c843b01e21c242f485e10bca0ee45b98b5307c61b1c04d8b0500b2011c17382ef05d629cc0f983610b5a024c4f893f7010e00c65c680311659024e02c80e0810f0ef482d80950dbd011e07881af13e21e5c7b6885d0cca033c20040118072018c017805315b601440788709154a00442f0808716e5004656d8a33154a0f7407882ed035e27c413d874b008e0ee4a1c8b530136024c82d86af00223622049c27b01e21d0459684011b0241345ca4047808e03c201cc06300a62b6c519827b005e0144078870901262a9417683dd00720ee4023d41308022c1402c8f6c80732b6c5198aa507ba171413d80f10e8250e45a985d516e614b48dd8b2d08021ef46c08a73172a011c01c409380a62b6c0178a3300c61714a1b83b900a20f8c0328b730baa01dea1c8b5280cb03c4170811a80c700bc02980630b8a0194a3080f100a6018c2e28b8115b628cc13d83b9027e064c03b40658b8a28cc56d8aa500ca3bcc09f406581e2518c09e8b0500b208f2031c05315b60144078806316e60194552808788ee2c12032cb8100a62b6c519827b005e03c403283b907c601de47a806780b22c12032c53908760fdc00c4063970228cc017805315b6014429c843b01e21c2400c8fad078e2d4c7a088930f363dc447990cd154629cc4f88063154a0fdc1b082f127ee0562031c05315b603c42d88b0480a700bc29c843b01e21c243a0814700322a941fa8b050772014c0b586710e0650e45398b7305d2147422281390bfa2e5c5c6405381e214e421d8019160a01641fa80511702014c53983b305e601942e280630aa62cb2032c3b914663bcc09f88eb16a5018e0788b0500b21dac01a82dd02fd014e28f80f10a7210ec58280591466051c55280510e121d0417483510c4a2e54364904d172e171409b8553006a2cb2028c051078e03c42de8b810b822cb424e853908761d5c017941328723a0c1dc8b5316e617545828053028e2b6c51986c7013601945ca86c900c62e340338a7305d62c1c04889f1084e1abc05d8ed280cf1d341b090c103e60c1c7638e6b184628d417180b30869019628e8539087617fc390825914e6430460d85790c821afa031c6c917da0cdc6df405381e216f45c085c1165a00bc7418b730a3a50e45a980510a72504c5528b05077210ec078874114660fe401686550ce22e541db8a73172e27c40618b8c80a314e421d8019005d006e004803b01ce006c03b8eb5200e09b432e865f0d92014200dc0e700a604f400d803b81f63ad411080628037006c75a900704da01dc114801f1c4e00ec0178147206500ee3a780670e75006e03b80f1003615041d283a7137d006e75a900704da01dc114801b238e014c0738453095a03fc0328093098a025c32480d3007617d4036818b03aa05cc0438a1c807701b43788d7b1a5a16bc01d40779d6a088c803826d01fa04041ca807681cf039c3a7816d05e607f20b6c0e70e9e14948038eb5202219f42c58f551c4e4282073c52501cd018e1ca833f00c5039e3538eb5200e114c808826d0b1a040c032809309960e0c24f849b05a2039a0afc0190259054e227834d0cf23b72068c1f30a86430204ec651208636fc2fc903f238e188a038c3b30c8901568a5809d01a225f2020c0410a6e0a4a012c0d122c1006602a801900e200945b9878715f501c602a876f0d9a2d4c3c38af0804b0154012837700321dbc36686b30ee217147bd872700e228cc5ca861908c2057c9828b810a42054c1198a7282bf01543938f7b0ee200640128071160a01641bb876f0d9a186451986b30e960ee40cc809b14e60bac385809108464c5a038c7470b8a0014349878714362c0c13d8461235e125457e85e907720f8c0168a8902864334417880910c2138a02ac0250e8e0ddc00c876f0d9a19fc3b885c51ef6023413d80c101e203a405080d9000a22fc4558195016a038c86080df024a0bac46d882f105a22bc2849471002a018c0854025804a1dc402a85e9077200643b786cd1ef6023403881498182028401680d880e30094062814701c501560128019214a00647bd80f1018a03a406c808d000a485c1698147048e0b740a480e2804b0154012816c80ab00643b786cd0d021dc42e28f7b214a05b40af90871d52) (ReplayFast.packedGroup 6 0x5406c882d01ba1944085401f87ee000c36480e90282012406c808d06f6038a00dc019016d004634f9102801301740b089ce8007000c00480ed0019002650d8003825a00641f983f500063bcc8268009077200445788b03151200b457d4011825a00641fa80090772000c3b686810ce6413477983f3078e00345788b031512026c11a801105920b341f283b71e9a0154775851306c6358a008c641249e18847f9822302ba4082004c0030eda1a04339904d025a3bcc00c83f307ea0f1c3a7800d05a6008c1dc80a101c600c406c809b02920a4c0ad8bdd28fa011c29886410216408410f81670cdd001e42e907a8007000c09680190ed617141f983f5078e00341dc800705a60b541f280e9124e2a249b5869314b61c2c17480090e06179414f8afb15e22bac084809b005a0dcc58186d710be218c5ce889d1f461f6458086110c2643840d984411949002600c83f315124dac52d82e907ea0ee457e902305fe0c041cb8aeb007a3eb45788c1901ae0052003c12d00320fd41dc800307e60f1c006801b01d22a2434980070012296c149936b0bc61cdc4e7864104ee01cc5818651160217f43388afd038e2bc42f580bc8013001c096801907e6006c54480e907ea0ee4001876b078e1d3c006830505d2007c16e89cf04ee0ebc00487030bca179c094801115e200dc6d5809b16060e1c69a8021013a01e475f805a801303a44e783af04ee00641f98a8905d21c2c18287410b8a2bf40138afb116a1c942909091011e063c575801500122c02013cfad005e035c098401f825a00641f9801b15120ba4182800707ea0ee4001876b0b8a00341db803515d6007c57e8123007a3eb4013851306c639c201ec0e900320f1c0028afb0e763ed41a788191119007e00c83f315120fd41dc800d0e0617942f3812915f6144c1b1873b021202646d7400782c6006c09680190ed60fcc00682dd139e001c07c8a5a800f09dc00f8a8901d200641e382e9075e32140038037160600f432086511ffa2c0201ec73f1bca18ea01bc39d13b204ca00dc12d001a008c00d816305ba017401b8c8501f2044201bc01907e6038c1e380070766037c01882e906a2077c0b8810a80471e1c006401b825a00641fa83b900061dac1f983c7001a038c00d80df06a200c401190f717ea026418581210321008e00c83c707e600c41fa874f0046027c183403181c6037c1a882e90d7603640bb864300c6190408586a900b9008e00c83f507721dac1f9874f0042037c1dc874f03560bfc1c283e10c7636fc320865302163f2c02e822d246e01a463340218dfa178c21b873b0e0e327463380ad0042481a00dc12d00320fcc0718003078e0034149936b0bc6017439b82770c820e7406c86750526040c0388900800704b4006801b006e0b4c01181030005008e096801907ea003401b878707720b4c3b58030800700641fa83b9001a0a4c2f1873b06ce0da439b85ad07e615a43a7828507121dac45a80410a6e10e487a82af0046000c026803d00a214042dc89cb1af2107c7004051937248dc99f85710302397a01ec00b0d4e00f2026c10f0d5a002c01ed00f24f21af201bc12d0036003414985e30e6e19042d6801907e61d3c142814d0b8a00dc45a8103008204c45448afb15fa2c0c9a69200806f04b400c83f50772006c00682930b5a146c1c6814d0ed617141e3874f1f5a07f40988afd15e200542d287d1111e1dcc40480351fa6273a00dc12d00320fd400682a10ed60fcc1e3816b00361e1c16980e301ca037c1a882e900620014060803d02161cdc320865102ed00c60b580e5025a00641c6814d078e1d3c7d681fd014200543e893a1025609dc01a805c803705ac096801907ea0034150838d029a17143a7801b1f5a07f40988afd15e2005401787d1014e1dca017cafd01d2296c5788037139d006e096801907e60034002819c80232a240848afa801b004400a8031025a006402683f300a2035c2e2802f154a0f1c078800d160a2dcc02c810900362cb47da82bb2121006e006802f01e201440c68031025a006402683f3154a2c143a580d716e6042402c83070ed6006c01a8b8d07ca0b7401e8dab076629ca028c02f031a00c40968019009a0fcc5528a331de6069c8268b7316a600b45ca404d95b600c409680190e9600bc0c68377009a14942c5835f07f1013601780f1001a013409d8aa4809b00c409680511de61714017818d00320f1c00680f1146609ec0328b0516e601640268067085232ac59687530ff620b40fd801b00fe024c1f28161052a040c87840938d9a1d2c357854904fa0a040a9407f801a1484018874501a22e5425c8a7280a300bc0c6812d00620ddc00c83c7001a16742fa8051209a4f6c0688a3304f601fc092815116a5019e0a78066809b0f3402640878e8e11ca041c74b0149019e767837f0cce2b72031c72309b1014e083812e80a300bc00685cb0b9e2d2201fc6af209618bc0fd867903f900ce176816e805f00fc1dc8011025a013c01785ef28c618b4a468033002a011e7918ff103fa0c4c8f0403f877200bc078800d007e2cb42df8b730a421674a31813d1f62224c7b8804700ce4242023c0f10dca1c2c3aa8a73280e2c1456d820b146500fe008801500362e34017803f15b60fd40af403f801a518c5a984950bfa004400a806501e204b4582801900b2)) (q (ReplayFast.packedGroup 6 0x286a005c0090026002c578401381d20e9c0ba400b892a1ae40748755005200b408180b700221a4c3a08663002a2c0428f85fd00560ee40f5814a8013008c074800902061de4585843b06ee3eb40778ce680130ee4074802d14b60bac01c8011002a045405b804f1f5a1b342f68ef30df6006457d82050a5200bc1e385671602002c5ec8041007e0022008c0e9002600a400e8103004e00cc016803d28c6296c1dc814f0b7e1c2c1a980110b8a23a44448ec30b520f1c938403d8052007408180e9006600b40138013007a0ee452d8af10e160044a0e88e915f63b0c3168a1b1f9e2a2201ec14f15e2173c1a98a5a806700a40018abe804f009c57e401d804e2bf400e83b9007a005428f80e90e12009c08e83630a2633e400984930052000c3498741157e10ec57886b900571d8c00c83d714360bb45d6827b006613dc57d948d1605007601e801506c6144c0098493004e0474014800301d21a4c0c6802b029e37ac00e947b00721f845808a5b1426014a01ec0291f5a02dc393802928c60ee400180e9000a050457d8015014600e40a1800a805700a400180270026284455d8abd18322ae2014c1131615009e08a9057004e046400980e9002a045405b801900060f1c0a0802b09a223fc01488f08057004c0138119099e144c285802b08ba140c749402b8026009c08c8115000603a40928053016e1d3400a9061044e00f49af843d160606ac3458a9905ce2bec9fa88548053004c08a8003028203a435c8b0d04f6286a013c02708620452013c1131616001400bc52702061d3405b80190df609148564007800e005c192802501d1005e00383f70035001e0038029018a0304071801728c617a4050808d01d222ac82680d8802f031407182ed0e8e001c0608029004e004c34a83b907be042402185130142124435c85d5008e303401583731a7a217c42e88631dbe1f647d1836f1b5e06cc870827b002d011e0028127022d010ea1c802981ca001c01480c10b96171c1dc9463014100a600380c101c6052c009800700520ee4062946302561c942908493021a001434a86bb04f602dc05080e900ae0b4c06c86c902e2042c2fe8e8100c221e42aa4029892603141ef87250212022405b82bb0e29001e00380290c5a0c9401280f2805303140038fad0a2604ac0748325004a011c16983cb0bde0fdc08f8e650c16079a003cfad0a2604ac00986950d160434028804307720fe40268029018a335404686bb04f60dbc050800701c9010e04680c500920b4c02180e313aa523406c404980920412028c491092601d2026c0f5009a0322021c04301d1013607b81eb019501260af946300261a5405f807b0922516c079827b0e8e0f1c36480db11221b5c0434043869e010c01294630256144c023c02501c6031404683f709420b4c1e58e6504c613fa021c013064a0d541a880df018a0b6c02183b9008e1a2c072404786a2037c08180150792053c9e388931ee2106483c4043820600541e4874700261a540c6946307da023409585130142043c13d82d30d7612442518e8d1122042c00f822701b1004e05a8013001900f608185f28017002c5444037803e006201ac0030229009e0138e830a0e009ca1c80350bd200dc2d680430092011c01e40498a0e009c01b85330a4e0034002843b009203543554049898a181c22c40478a4e10ec2f4800d000a000c39d85270e9a1584022d0c107f1010e293843b0b5a17a41dc800d000a50e4001874d0086006439d83070ed601140368135015e0aa46cd4045893a1abc29a4043830e149c2628607181100f604283b8806f003401a85e9004e141c82d803728de50e475f8179098a40fc984817b095a000c02985070db601ac69181b91cb100de00680b7004e00340028507006e416c001874d00da01f40d54037804e3afc0b4850720b600d42f4800d2872000c3a68053016e006427c8005016e1cec36d80190772000c28382dd0daa01bc0d58273201602bc122805f098a010c0aa836a806b00d48dd8026806b009c283915d0876003400293510a661cdc0be849d09920efc2624027a8720034095878706c5002e005814505b50096096800b801a1e1c006800302820094006800b0772038c046802b0dce2014758926f01be0b840774025801a002c1dc80a101ca000c06280b90119003e5d980148017003401a803d00320ca41e380372872000c3a583b9069e0ce4139836506660cdc1228ef30a361714007802500da1e1c02284990016412a012c787011a037c06280e50d760b4c175814f033e04946d581970121003e77985c50a360c5400186cd0e960ee416e802519fe003c3c38561004e0116162808d018a03944cd80b4801f0ee41f882a3053a12642528a9d041e0d3400740418a22185a01ecef30bd6001439b40379f5a03ba01ac00d0f0e038a017c52128c60ee40a78ef30b8a00641e382ed219e205c43a90e1233a2e2a016c059098500ae046809b0141009e2f685290e9600ec04a86af01d6011436882b90106020414b85228047518c08a4021878e006200fc1150772000c1fb801f0f0e00843648cb9029605044e7808b151100863c386930006518c3b6945b0bd22bec0a5814115e2273c544810315fa1c9405883a7026200aa00fc0b707ee000ca31801f28b60014060808d0282017407480a101c6040c39b88ab1f9a) (ReplayFast.packedGroup 4 0xd006a04540018001004a0c9403b80b68007045400181410012000c0039413021a518c0028539000202dc00c80a101ca0fdc04686b90a3e125407182d304f6002c0078419058a275433180d9021652342fe86910e1a030402587a8801f023413d832d1f9e03644178b971d02042a005c009031a0174029801f0d2e01b40c240058296005400281150c5a035c05b4005800a002c0048001016e045400c83c707ee00c2002c00f016e045400a800b000a42b437d400f80120004a4487810199002e081801480131e1c000c035022a000457e80111d060014004801700290026008941307723a0c002814101d21d0438480b720ae006457d85d5078e14740058a5b00120bac417882d277e2c0c36480ab1435002ea0980448013504c1dc812514b6485450d400180660024578800f001600a41bb86b9092a004c144806d00024eec41780b714b600848ca40138026125435c800b00521d8c00880e90d2600741dc89cf00762c042fe8a1b0b360f5c00d401d81d21a4c0f58a1a802700a4074859d001e1b640058693026200543ac891f11e223a47618a1b175a3f3c2ff8be31511003e07480090052002c081801315e202dc01b8693001d004e00480e90206002c00886630b3a2bc40988b0102ca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29410 : (runProg 6 (evenMask 217) (s29410,get4 s29410 0) p29410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h48 h64 h74 h78 h87 h96 h100 h110 h112 h120 h122 h123
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s29410 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z833,(R (R (R Z5201 u48 48) u87 87) u112 112),Z833,Z833⟩,⟨Z1607,Z6182,Z1607,Z1607⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7430 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z228,Z3726,Z228,Z228⟩,⟨(R u117 Z1059 117),Z5422,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1828 4),Z6453,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z7692,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u74 Z482 74),Z3954,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u121 Z1280 121),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2026,Z6666,Z2026,Z2026⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z686 78),Z4960,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1472,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1472,Z1472⟩,⟨(R Z2264 u48 48),Z7006,(R Z2264 u48 48),(R Z2264 u48 48)⟩,(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z897,(R (R Z5246 u87 87) u96 96),Z897,Z897⟩,⟨Z1623,Z6253,Z1623,Z1623⟩,⟨(R Z2608 u122 122),Z7468,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z304,Z3775,Z304,Z304⟩,⟨Z1108,(R (R Z5488 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u117 Z1909 117),Z6502,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2762 53)⟩,⟨⟨Z540,(R Z4356 u120 120),Z540,Z540⟩,⟨(R u74 Z1331 74),Z5663,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u57 Z2095 57),Z6818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3013 57)⟩,⟨⟨Z716,(R (R Z5037 u48 48) u112 112),Z716,Z716⟩,⟨Z1504,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1504,Z1504⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3351⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3637,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z964 u87 87),(R (R Z5303 u87 87) u120 120),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1724,Z6322,Z1724,Z1724⟩,⟨Z2666,Z7595,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3805,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,(R (R Z5517 u96 96) u120 120),Z1137,Z1137⟩,⟨Z1966,Z6546,Z1966,Z1966⟩,(R u53 Z2819 53)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),Z4609,(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨Z1381,(R Z5704 u120 120),Z1381,Z1381⟩,⟨Z2164,Z6917,Z2164,Z2164⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z737,Z5087,Z737,Z737⟩,⟨(R u78 Z1545 78),Z5986,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2365,Z7260,Z2365,Z2365⟩,Z3390⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3684,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R Z5351 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1782,(R Z6386 u110 110),Z1782,Z1782⟩,⟨(R u53 Z2722 53),Z7649,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z384,Z3854,Z384,Z384⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z5571 u48 48) u112 112),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2001,Z6606,Z2001,Z2001⟩,(R u57 Z2916 57)⟩,⟨⟨(R u78 Z629 78),Z4915,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1424,(R (R Z5768 u48 48) u112 112),Z1424,Z1424⟩,⟨Z2220,Z6961,Z2220,Z2220⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z753,Z5136,Z753,Z753⟩,⟨Z1566,Z6054,Z1566,Z1566⟩,⟨Z2439,Z7340,Z2439,Z2439⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5217 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1611,Z6202,Z1611,Z1611⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7435,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z254 u14 14),Z3733,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1076,(R (R (R Z5436 u48 48) u96 96) u112 112),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z6458,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2750 117),(R Z7755 u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z512,(R Z4108 u120 120),Z512,Z512⟩,⟨Z1310,(R (R (R Z5636 u48 48) u96 96) u112 112),Z1310,Z1310⟩,⟨Z2031,(R Z6694 u110 110),Z2031,Z2031⟩,(R u57 Z2952 57)⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R Z4972 u48 48) u112 112),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨Z1476,Z5823,Z1476,Z1476⟩,⟨(R Z2268 u48 48),(R Z7031 u110 110),(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3589,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z911 u66 66),(R Z5263 u87 87),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1627,Z6270,Z1627,Z1627⟩,⟨Z2622,(R Z7483 u110 110),Z2622,Z2622⟩⟩,⟨⟨Z316,Z3783,Z316,Z316⟩,⟨Z1116,(R (R Z5492 u48 48) u112 112),Z1116,Z1116⟩,⟨(R u117 Z1917 117),Z6514,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2786 117)⟩,⟨⟨Z545,(R (R (R Z4444 u48 48) u96 96) u112 112),Z545,Z545⟩,⟨Z1358,(R (R Z5687 u48 48) u112 112),Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z6825 u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3057 64)⟩,⟨⟨Z720,(R (R Z5041 u48 48) u112 112),Z720,Z720⟩,⟨Z1511,Z5854,Z1511,Z1511⟩,⟨Z2320,Z7209,Z2320,Z2320⟩,Z3357⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3644,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R Z969 u87 87),Z5319,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1736,Z6338,Z1736,Z1736⟩,⟨Z2677,Z7630,Z2677,Z2677⟩⟩,⟨⟨(R u4 Z352 4),Z3823,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1154,Z5530,Z1154,Z1154⟩,⟨(R Z1974 u110 110),Z6557,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u117 Z2843 117)⟩,⟨⟨(R u68 Z590 68),(R (R Z4656 u48 48) u112 112),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1391 u123 123),(R Z5721 u120 120),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6924,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z741,(R Z5111 u120 120),Z741,Z741⟩,⟨Z1554,Z5998,Z1554,Z1554⟩,⟨Z2413,Z7280,Z2413,Z2413⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3691,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1008 68),Z5376,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1802,Z6406,Z1802,Z1802⟩,⟨(R u53 Z2729 53),Z7661,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3873,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u57 Z1239 57),(R Z5590 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2005,Z6622,Z2005,Z2005⟩,(R u57 Z2920 57)⟩,⟨⟨(R u78 Z634 78),(R (R Z4924 u87 87) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1436,(R (R Z5772 u48 48) u112 112),Z1436,Z1436⟩,⟨Z2228,Z6973,Z2228,Z2228⟩,Z3237⟩,⟨⟨Z758,(R (R Z5158 u48 48) u112 112),Z758,Z758⟩,⟨Z1570,Z6066,Z1570,Z1570⟩,⟨Z2443,Z7365,Z2443,Z2443⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R (R (R Z5228 u48 48) u87 87) u112 112),Z864,Z864⟩,⟨(R u64 Z1615 64),Z6214,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2581,Z7445,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z268 78),Z3739,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1090,Z5449,Z1090,Z1090⟩,⟨(R u53 Z1874 53),Z6473,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2754 53),Z7794,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z518,Z4184,Z518,Z518⟩,⟨Z1316,(R Z5640 u96 96),Z1316,Z1316⟩,⟨Z2060,Z6725,Z2060,Z2060⟩,(R u57 Z2956 57)⟩,⟨⟨Z707,(R Z4985 u96 96),Z707,Z707⟩,⟨Z1495,(R (R Z5841 u48 48) u112 112),Z1495,Z1495⟩,⟨Z2284,Z7177,Z2284,Z2284⟩,Z3321⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3595,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z916 u66 66),(R (R (R Z5293 u48 48) u87 87) u112 112),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2639,Z7523,Z2639,Z2639⟩⟩,⟨⟨(R Z330 u87 87),Z3792,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1123,Z5500,Z1123,Z1123⟩,⟨Z1937,Z6526,Z1937,Z1937⟩,(R Z2805 u120 120)⟩,⟨⟨(R u4 Z555 4),Z4472,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,(R (R Z5691 u48 48) u112 112),Z1367,Z1367⟩,⟨(R u121 Z2125 121),Z6901,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 Z3071 64)⟩,⟨⟨Z729,(R Z5053 u120 120),Z729,Z729⟩,⟨Z1531,Z5914,Z1531,Z1531⟩,⟨(R Z2342 u110 110),(R Z7234 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3375⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3651,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z978 4),(R (R Z5333 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1744,Z6358,Z1744,Z1744⟩,⟨Z2694,Z7637,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z366 68),Z3829,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1186,(R (R Z5552 u48 48) u112 112),Z1186,Z1186⟩,⟨Z1981,Z6570,Z1981,Z1981⟩,(R u64 Z2867 64)⟩,⟨⟨Z618,(R (R Z4664 u48 48) u112 112),Z618,Z618⟩,⟨Z1395,(R (R Z5733 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2198,Z6935,Z2198,Z2198⟩,Z3158⟩,⟨⟨Z745,(R (R Z5123 u96 96) u120 120),Z745,Z745⟩,⟨Z1558,(R Z6014 u110 110),Z1558,Z1558⟩,⟨Z2417,Z7296,Z2417,Z2417⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3712,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u68 Z1015 68),(R (R Z5397 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1813 u100 100),Z6418,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u53 Z2736 53),(R Z7674 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3877,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2010,Z6642,Z2010,Z2010⟩,(R u57 Z2928 57)⟩,⟨⟨Z644,Z4937,Z644,Z644⟩,⟨Z1444,(R (R Z5796 u48 48) u112 112),Z1444,Z1444⟩,⟨(R Z2238 u123 123),Z6980,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R (R Z5174 u48 48) u112 112) u120 120),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨Z1591,Z6078,Z1591,Z1591⟩,⟨Z2447,Z7399,Z2447,Z2447⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3575,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z885,(R (R Z5236 u87 87) u96 96),Z885,Z885⟩,⟨(R u64 Z1619 64),Z6234,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2599,Z7456,Z2599,Z2599⟩⟩,⟨⟨Z281,Z3753,Z281,Z281⟩,⟨Z1101,Z5468,Z1101,Z1101⟩,⟨(R u117 Z1900 117),Z6486,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2758 53),Z7840,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z529,(R Z4264 u96 96),Z529,Z529⟩,⟨(R u74 Z1322 74),(R Z5645 u96 96),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6783,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,(R u57 Z3003 57)⟩,⟨⟨Z711,(R (R Z5014 u48 48) u112 112),Z711,Z711⟩,⟨Z1499,(R (R Z5845 u48 48) u112 112),Z1499,Z1499⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z7184 u110 110),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,Z3335⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3620,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z940,(R (R (R Z5297 u48 48) u87 87) u112 112),Z940,Z940⟩,⟨(R u65 Z1703 65),Z6309,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u123 123),Z7569,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u4 Z335 4),Z3799,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1127,(R Z5510 u96 96),Z1127,Z1127⟩,⟨Z1949,Z6538,Z1949,Z1949⟩,(R u53 Z2809 53)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R (R Z4563 u48 48) u112 112),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1373,Z5695,Z1373,Z1373⟩,⟨Z2136,Z6908,Z2136,Z2136⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z733,Z5074,Z733,Z733⟩,⟨Z1535,Z5970,Z1535,Z1535⟩,⟨Z2347,Z7242,Z2347,Z2347⟩,Z3384⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3677,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z986 4),(R Z5342 u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6370,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R (R Z2715 u100 100) u120 120),Z7645,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3837,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1203,(R (R Z5567 u48 48) u112 112),Z1203,Z1203⟩,⟨Z1987,Z6581,Z1987,Z1987⟩,Z2878⟩,⟨⟨(R Z623 u14 14),Z4708,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1415,(R (R Z5737 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2215,Z6940,Z2215,Z2215⟩,Z3183⟩,⟨⟨Z749,Z5129,Z749,Z749⟩,⟨Z1562,Z6038,Z1562,Z1562⟩,⟨Z2421,(R Z7303 u110 110),Z2421,Z2421⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3721,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u53 Z1032 53),(R (R Z5402 u48 48) u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1817,(R Z6434 u110 110),Z1817,Z1817⟩,⟨(R u117 Z2740 117),Z7685,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 (R u74 Z472 74) 78),Z3882,(R u78 (R u74 Z472 74) 78),(R u78 (R u74 Z472 74) 78)⟩,⟨(R u121 Z1274 121),(R Z5615 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2018,(R Z6657 u110 110),Z2018,Z2018⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z680 78),(R Z4948 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1450,(R (R Z5801 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2242,(R Z6997 u110 110),Z2242,Z2242⟩,(R u64 Z3266 64)⟩,⟨⟨(R u78 Z785 78),(R Z5179 u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1600 u87 87) u96 96),Z6094,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨(R Z2451 u112 112),Z7424,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3536,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5202 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1608,Z6186,Z1608,Z1608⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7431,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z249 u14 14),Z3727,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1067 117),(R (R Z5424 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),Z6454,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),Z7694,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 (R u74 Z485 74) 78),Z4052,(R u78 (R u74 Z485 74) 78),(R u78 (R u74 Z485 74) 78)⟩,⟨Z1282,(R (R (R Z5633 u48 48) u96 96) u112 112),Z1282,Z1282⟩,⟨Z2027,Z6678,Z2027,Z2027⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 (R u74 Z689 74) 78),Z4961,(R u78 (R u74 Z689 74) 78),(R u78 (R u74 Z689 74) 78)⟩,⟨Z1473,(R (R Z5820 u48 48) u112 112),Z1473,Z1473⟩,⟨(R Z2265 u48 48),(R Z7023 u110 110),(R Z2265 u48 48),(R Z2265 u48 48)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,(R (R (R Z5251 u48 48) u87 87) u112 112),Z899,Z899⟩,⟨(R u64 Z1624 64),Z6258,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2610 u122 122),(R Z7475 u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨Z306,Z3778,Z306,Z306⟩,⟨Z1113,(R (R Z5489 u48 48) u112 112),Z1113,Z1113⟩,⟨(R u117 Z1911 117),Z6506,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2763 53)⟩,⟨⟨Z541,Z4368,Z541,Z541⟩,⟨(R Z1336 u122 122),(R (R Z5665 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2102 57),Z6819,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3014 57)⟩,⟨⟨Z717,(R (R (R Z5038 u48 48) u112 112) u120 120),Z717,Z717⟩,⟨Z1505,(R (R Z5850 u48 48) u112 112),Z1505,Z1505⟩,⟨Z2316,Z7194,Z2316,Z2316⟩,Z3352⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3639,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z966 u87 87),(R Z5304 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1729,Z6326,Z1729,Z1729⟩,⟨Z2667,(R Z7601 u110 110),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z346 4),Z3806,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1146,(R Z5519 u96 96),Z1146,Z1146⟩,⟨(R Z1971 u110 110),Z6549,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z4624 u48 48) u112 112),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1384,Z5706,Z1384,Z1384⟩,⟨(R u74 Z2166 74),Z6920,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z738,(R (R Z5095 u48 48) u112 112),Z738,Z738⟩,⟨(R u78 Z1546 78),Z5989,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2374 u14 14) u48 48),(R Z7261 u110 110),(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3422⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3688,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1002 68),(R (R Z5356 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1787,Z6390,Z1787,Z1787⟩,⟨(R u53 Z2723 53),Z7650,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z387,Z3861,Z387,Z387⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5572,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2002,Z6610,Z2002,Z2002⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z631 78),Z4916,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1429,(R (R Z5769 u48 48) u112 112),Z1429,Z1429⟩,⟨Z2222,Z6965,Z2222,Z2222⟩,Z3211⟩,⟨⟨Z754,Z5137,Z754,Z754⟩,⟨Z1567,Z6058,Z1567,Z1567⟩,⟨Z2440,Z7341,Z2440,Z2440⟩,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3543,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5220 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1612,Z6206,Z1612,Z1612⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7438,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u78 Z256 78),Z3735,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1082,(R Z5441 u96 96),Z1082,Z1082⟩,⟨(R u4 Z1837 4),Z6462,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2751 117),Z7757,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z514,Z4128,Z514,Z514⟩,⟨(R Z1311 u10 10),(R (R (R Z5637 u48 48) u96 96) u112 112),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2033,Z6702,Z2033,Z2033⟩,(R u57 Z2953 57)⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4977,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1484,(R (R Z5838 u48 48) u112 112),Z1484,Z1484⟩,⟨Z2271,Z7034,Z2271,Z2271⟩,(R u64 (R Z3287 u48 48) 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3591,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z913 u66 66),(R (R (R Z5270 u48 48) u87 87) u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1659,Z6274,Z1659,Z1659⟩,⟨Z2623,Z7502,Z2623,Z2623⟩⟩,⟨⟨Z322,Z3786,Z322,Z322⟩,⟨Z1117,(R (R Z5493 u48 48) u112 112),Z1117,Z1117⟩,⟨Z1919,Z6515,Z1919,Z1919⟩,(R u117 Z2787 117)⟩,⟨⟨Z546,(R Z4448 u96 96),Z546,Z546⟩,⟨Z1359,(R (R Z5688 u48 48) u112 112),Z1359,Z1359⟩,⟨(R u121 Z2119 121),Z6842,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3061⟩,⟨⟨Z722,Z5042,Z722,Z722⟩,⟨Z1513,Z5855,Z1513,Z1513⟩,⟨Z2321,Z7228,Z2321,Z2321⟩,Z3359⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3645,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z970,(R (R Z5320 u48 48) u112 112),Z970,Z970⟩,⟨Z1737,Z6342,Z1737,Z1737⟩,⟨Z2689,Z7633,Z2689,Z2689⟩⟩,⟨⟨(R u4 Z353 4),Z3826,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1155,Z5531,Z1155,Z1155⟩,⟨(R Z1975 u110 110),Z6558,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4657 u48 48) u112 112) u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1392 u123 123),(R (R Z5725 u48 48) u112 112),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2189,Z6926,Z2189,Z2189⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z742,(R Z5115 u96 96),Z742,Z742⟩,⟨Z1555,Z6002,Z1555,Z1555⟩,⟨Z2414,Z7281,Z2414,Z2414⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3696,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u68 Z1010 68),(R (R Z5383 u48 48) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1803,Z6409,Z1803,Z1803⟩,⟨(R u53 Z2731 53),(R Z7663 u110 110),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3874,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1242 57),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2007,Z6630,Z2007,Z2007⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4930 u48 48) u87 87) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1441 u96 96),(R (R Z5773 u48 48) u112 112),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2230,Z6976,Z2230,Z2230⟩,Z3257⟩,⟨⟨Z766,(R (R Z5165 u48 48) u112 112),Z766,Z766⟩,⟨Z1571,Z6070,Z1571,Z1571⟩,⟨Z2444,(R Z7384 u110 110),Z2444,Z2444⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3568,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z877,(R Z5233 u87 87),Z877,Z877⟩,⟨(R u64 Z1616 64),(R Z6218 u110 110),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2582,Z7447,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z269 78),Z3741,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1093,(R (R Z5457 u48 48) u112 112),Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z6474,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2755 53),(R Z7804 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z519,(R Z4196 u87 87),Z519,Z519⟩,⟨(R u74 Z1317 74),(R Z5642 u96 96),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6752,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,(R u57 Z3000 57)⟩,⟨⟨Z708,(R Z4990 u96 96),Z708,Z708⟩,⟨Z1496,(R (R Z5842 u48 48) u112 112),Z1496,Z1496⟩,⟨(R (R Z2289 u100 100) u112 112),Z7179,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,Z3323⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3596,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z917,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z917,Z917⟩,⟨(R u65 Z1694 65),Z6298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7525,Z2645,Z2645⟩⟩,⟨⟨(R Z332 u87 87),Z3793,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1124,Z5502,Z1124,Z1124⟩,⟨Z1939,Z6533,Z1939,Z1939⟩,Z2806⟩,⟨⟨(R u4 Z563 4),(R (R Z4488 u48 48) u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1368,(R (R Z5692 u48 48) u112 112),Z1368,Z1368⟩,⟨(R u121 Z2126 121),Z6902,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3072⟩,⟨⟨Z730,(R (R (R Z5066 u48 48) u87 87) u112 112),Z730,Z730⟩,⟨(R u78 Z1532 78),Z5954,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2344 u110 110),Z7235,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3376⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3665,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),(R Z5336 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1755,Z6361,Z1755,Z1755⟩,⟨Z2701,Z7641,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z367 68),Z3830,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1191,(R (R Z5559 u48 48) u112 112),Z1191,Z1191⟩,⟨Z1982,Z6574,Z1982,Z1982⟩,(R u64 Z2873 64)⟩,⟨⟨Z619,(R (R Z4668 u48 48) u112 112),Z619,Z619⟩,⟨Z1398,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1398,Z1398⟩,⟨Z2207,Z6936,Z2207,Z2207⟩,(R u64 Z3170 64)⟩,⟨⟨Z746,(R Z5125 u96 96),Z746,Z746⟩,⟨Z1559,Z6018,Z1559,Z1559⟩,⟨Z2418,Z7298,Z2418,Z2418⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3713,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z1016 68),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1814 u100 100),Z6422,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2737 117),Z7675,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3878,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z5606 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2012,Z6646,Z2012,Z2012⟩,(R u57 Z2929 57)⟩,⟨⟨Z645,Z4938,Z645,Z645⟩,⟨(R Z1445 u96 96),(R (R (R Z5798 u48 48) u112 112) u120 120),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2239 u123 123),Z6982,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5175 u48 48) u112 112),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1592,Z6082,Z1592,Z1592⟩,⟨(R Z2448 u112 112),Z7405,(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3577,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z887,(R (R (R (R Z5240 u48 48) u87 87) u96 96) u112 112),Z887,Z887⟩,⟨Z1620,Z6238,Z1620,Z1620⟩,⟨Z2602,(R Z7457 u110 110),Z2602,Z2602⟩⟩,⟨⟨Z301,Z3756,Z301,Z301⟩,⟨Z1103,(R (R Z5474 u48 48) u112 112),Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z6493,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2759 53)⟩,⟨⟨Z531,(R (R Z4288 u48 48) u112 112),Z531,Z531⟩,⟨Z1325,(R Z5646 u96 96),Z1325,Z1325⟩,⟨Z2083,Z6787,Z2083,Z2083⟩,(R u57 Z3010 57)⟩,⟨⟨Z712,(R (R Z5022 u48 48) u112 112),Z712,Z712⟩,⟨Z1500,(R (R Z5846 u48 48) u112 112),Z1500,Z1500⟩,⟨(R (R Z2294 u100 100) u112 112),Z7190,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3337⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3632,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z941,(R Z5298 u87 87),Z941,Z941⟩,⟨Z1706,Z6310,Z1706,Z1706⟩,⟨(R Z2661 u123 123),(R Z7574 u110 110),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u4 Z339 4),Z3800,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1128,(R Z5511 u96 96),Z1128,Z1128⟩,⟨Z1954,Z6541,Z1954,Z1954⟩,(R u53 Z2810 53)⟩,⟨⟨(R u68 Z577 68),(R (R Z4564 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1375,Z5696,Z1375,Z1375⟩,⟨Z2147,Z6909,Z2147,Z2147⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z734,(R Z5075 u96 96),Z734,Z734⟩,⟨(R u78 Z1536 78),Z5974,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2353,Z7243,Z2353,Z2353⟩,Z3385⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3680,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z987 4),(R (R (R Z5345 u48 48) u96 96) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1763 u66 66),Z6374,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2716 u100 100),Z7646,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u68 Z377 68),Z3839,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z5568 u48 48) u112 112) u120 120),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z1990,Z6582,Z1990,Z1990⟩,(R u64 Z2879 64)⟩,⟨⟨(R u78 Z626 78),Z4906,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1418,(R (R Z5754 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2216,(R Z6942 u110 110),Z2216,Z2216⟩,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨⟨Z750,Z5130,Z750,Z750⟩,⟨Z1563,Z6042,Z1563,Z1563⟩,⟨(R Z2423 u48 48),Z7333,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3722,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u53 Z1038 53),Z5403,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1822 4),Z6438,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z7688,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 (R u74 Z473 74) 78),Z3884,(R u78 (R u74 Z473 74) 78),(R u78 (R u74 Z473 74) 78)⟩,⟨(R u121 Z1276 121),(R (R (R Z5618 u48 48) u96 96) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2021,(R Z6658 u110 110),Z2021,Z2021⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z681 78),Z4951,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1469,Z5802,Z1469,Z1469⟩,⟨Z2245,Z6998,Z2245,Z2245⟩,(R u64 Z3268 64)⟩,⟨⟨(R u78 Z786 78),(R Z5183 u120 120),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1601 u87 87) u96 96),Z6170,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2452 u112 112),Z7425,(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3538,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R Z5208 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1609,Z6193,Z1609,Z1609⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7432,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3729,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1069 117),Z5429,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),Z6456,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z7719 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u74 (R Z490 u66 66) 74),(R (R Z4096 u48 48) u112 112),(R u74 (R Z490 u66 66) 74),(R u74 (R Z490 u66 66) 74)⟩,⟨Z1288,(R (R (R (R Z5634 u48 48) u96 96) u112 112) u120 120),Z1288,Z1288⟩,⟨Z2029,Z6682,Z2029,Z2029⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 (R u74 Z690 74) 78),Z4965,(R u78 (R u74 Z690 74) 78),(R u78 (R u74 Z690 74) 78)⟩,⟨Z1474,(R (R Z5821 u48 48) u112 112),Z1474,Z1474⟩,⟨Z2266,Z7025,Z2266,Z2266⟩,(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3586,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z903,(R (R Z5254 u87 87) u120 120),Z903,Z903⟩,⟨(R u64 Z1625 64),Z6262,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2611 u122 122),Z7476,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z307,Z3780,Z307,Z307⟩,⟨Z1114,(R (R (R Z5490 u48 48) u112 112) u120 120),Z1114,Z1114⟩,⟨(R u117 Z1913 117),Z6510,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u117 Z2784 117)⟩,⟨⟨Z543,(R (R Z4396 u48 48) u112 112),Z543,Z543⟩,⟨Z1341,(R (R Z5673 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u121 Z2112 121),Z6821,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3015 57)⟩,⟨⟨Z718,(R (R Z5039 u48 48) u112 112),Z718,Z718⟩,⟨Z1507,(R (R Z5851 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2318,Z7196,Z2318,Z2318⟩,Z3353⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3641,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z967,(R (R Z5309 u87 87) u120 120),Z967,Z967⟩,⟨Z1734,Z6330,Z1734,Z1734⟩,⟨Z2668,Z7602,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z347 4),Z3808,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1151,(R Z5520 u96 96),Z1151,Z1151⟩,⟨(R Z1972 u110 110),(R Z6553 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z4652 u48 48) u112 112),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨(R Z1389 u123 123),(R (R Z5710 u48 48) u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u74 Z2171 74),Z6921,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z739,(R Z5102 u96 96),Z739,Z739⟩,⟨(R Z1548 u96 96),Z5990,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2401,Z7272,Z2401,Z2401⟩,Z3424⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u100 100),Z3689,(R (R u68 (R Z174 u66 66) 68) u100 100),(R (R u68 (R Z174 u66 66) 68) u100 100)⟩,⟨(R u68 Z1004 68),(R (R Z5366 u48 48) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1788,Z6394,Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z7654,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3866,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5583 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2003,(R Z6614 u110 110),Z2003,Z2003⟩,(R u57 Z2918 57)⟩,⟨⟨(R u78 Z632 78),(R Z4917 u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,(R (R (R Z5770 u48 48) u112 112) u120 120),Z1430,Z1430⟩,⟨Z2224,(R Z6967 u110 110),Z2224,Z2224⟩,(R u64 Z3221 64)⟩,⟨⟨Z755,(R (R Z5141 u48 48) u112 112),Z755,Z755⟩,⟨Z1568,Z6061,Z1568,Z1568⟩,⟨Z2441,Z7343,Z2441,Z2441⟩,Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5221 u87 87),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u64 Z1613 64),Z6209,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2560,Z7442,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z262 78),Z3737,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1087,(R Z5442 u96 96),Z1087,Z1087⟩,⟨(R u4 Z1838 4),Z6466,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2752 117),(R Z7783 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z515,(R Z4140 u96 96),Z515,Z515⟩,⟨(R Z1313 u10 10),(R Z5638 u96 96),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨(R Z2052 u48 48),Z6716,(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R u57 Z2954 57)⟩,⟨⟨Z705,Z4978,Z705,Z705⟩,⟨Z1485,(R (R (R Z5839 u48 48) u112 112) u120 120),Z1485,Z1485⟩,⟨Z2272,Z7173,Z2272,Z2272⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3593,Z88,Z88⟩,⟨(R Z914 u66 66),(R (R (R Z5285 u48 48) u87 87) u112 112),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u1 Z1663 1),(R Z6278 u110 110),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,Z7506,Z2634,Z2634⟩⟩,⟨⟨(R Z328 u87 87),Z3787,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1120,Z5494,Z1120,Z1120⟩,⟨Z1924,(R Z6518 u110 110),Z1924,Z1924⟩,(R u117 Z2788 117)⟩,⟨⟨(R u4 Z551 4),(R (R Z4456 u96 96) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1363,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1363,Z1363⟩,⟨(R u121 Z2121 121),Z6845,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u64 Z3069 64)⟩,⟨⟨Z723,(R Z5043 u120 120),Z723,Z723⟩,⟨Z1515,Z5856,Z1515,Z1515⟩,⟨Z2334,Z7229,Z2334,Z2334⟩,Z3372⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3647,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z973 4),Z5326,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1738,Z6350,Z1738,Z1738⟩,⟨Z2690,Z7634,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z361 68),Z3827,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1182,(R (R Z5535 u48 48) u112 112),Z1182,Z1182⟩,⟨(R Z1976 u110 110),Z6561,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u117 Z2846 117)⟩,⟨⟨Z599,(R (R (R Z4659 u48 48) u112 112) u120 120),Z599,Z599⟩,⟨(R Z1393 u123 123),Z5730,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2194,(R Z6928 u110 110),Z2194,Z2194⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z743,(R Z5116 u96 96),Z743,Z743⟩,⟨Z1556,Z6006,Z1556,Z1556⟩,⟨Z2415,(R Z7287 u110 110),Z2415,Z2415⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3707,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u68 Z1012 68),(R Z5386 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z6410,Z1805,Z1805⟩,⟨(R u53 Z2732 53),Z7667,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3875,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1248 57),(R (R Z5594 u96 96) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2008,Z6634,Z2008,Z2008⟩,(R u57 Z2926 57)⟩,⟨⟨Z637,(R Z4935 u87 87),Z637,Z637⟩,⟨(R Z1442 u96 96),(R Z5785 u120 120),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2233,(R Z6978 u110 110),Z2233,Z2233⟩,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z779 u14 14),(R (R Z5172 u48 48) u112 112),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1572,Z6074,Z1572,Z1572⟩,⟨Z2445,Z7385,Z2445,Z2445⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z879,(R Z5234 u87 87),Z879,Z879⟩,⟨Z1617,Z6222,Z1617,Z1617⟩,⟨Z2585,(R Z7449 u110 110),Z2585,Z2585⟩⟩,⟨⟨(R u78 Z274 78),Z3745,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1098,Z5462,Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R Z6478 u110 110),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R Z7837 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z525,(R (R (R Z4228 u48 48) u87 87) u112 112),Z525,Z525⟩,⟨Z1319,(R (R Z5643 u96 96) u120 120),Z1319,Z1319⟩,⟨(R (R Z2078 u100 100) u112 112),Z6758,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,(R u57 Z3001 57)⟩,⟨⟨Z709,(R (R Z4995 u48 48) u112 112),Z709,Z709⟩,⟨Z1497,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1497,Z1497⟩,⟨(R (R Z2290 u100 100) u112 112),Z7180,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,Z3325⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3613,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z935,(R (R (R Z5295 u48 48) u87 87) u112 112),Z935,Z935⟩,⟨(R u65 Z1698 65),Z6302,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z7553 u110 110),Z2646,Z2646⟩⟩,⟨⟨(R Z333 u87 87),Z3795,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1125,(R Z5505 u120 120),Z1125,Z1125⟩,⟨Z1942,Z6534,Z1942,Z1942⟩,(R u53 Z2807 53)⟩,⟨⟨(R u4 Z564 4),Z4509,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1370,Z5693,Z1370,Z1370⟩,⟨(R u121 Z2128 121),Z6905,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3098⟩,⟨⟨Z731,(R Z5072 u87 87),Z731,Z731⟩,⟨Z1533,Z5962,Z1533,Z1533⟩,⟨(R Z2345 u110 110),Z7236,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3380⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3674,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),Z5339,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z1760 u66 66) u100 100),Z6362,(R (R Z1760 u66 66) u100 100),(R (R Z1760 u66 66) u100 100)⟩,⟨Z2707,Z7643,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z371 68),Z3833,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1192,Z5564,Z1192,Z1192⟩,⟨Z1984,Z6577,Z1984,Z1984⟩,(R u64 Z2876 64)⟩,⟨⟨(R Z621 u14 14),(R (R Z4672 u48 48) u112 112),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1401,(R (R Z5735 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2210,Z6937,Z2210,Z2210⟩,(R u64 Z3171 64)⟩,⟨⟨Z747,(R Z5126 u96 96),Z747,Z747⟩,⟨Z1560,Z6022,Z1560,Z1560⟩,⟨Z2419,Z7299,Z2419,Z2419⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3718,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1023,(R (R Z5400 u48 48) u112 112),Z1023,Z1023⟩,⟨(R Z1815 u100 100),Z6426,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u117 Z2738 117),(R Z7682 u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5609 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2013,Z6653,Z2013,Z2013⟩,(R u121 Z2939 121)⟩,⟨⟨Z651,(R Z4939 u96 96),Z651,Z651⟩,⟨(R Z1446 u96 96),(R (R Z5799 u48 48) u112 112),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2240 u123 123),Z6992,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R Z3263 u123 123)⟩,⟨⟨(R Z783 u48 48),(R (R Z5176 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1595,(R Z6086 u110 110),Z1595,Z1595⟩,⟨(R Z2449 u112 112),Z7417,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3579,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z888,(R (R (R Z5243 u87 87) u96 96) u120 120),Z888,Z888⟩,⟨(R u64 Z1621 64),Z6242,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2605,Z7461,Z2605,Z2605⟩⟩,⟨⟨Z302,Z3757,Z302,Z302⟩,⟨Z1104,Z5476,Z1104,Z1104⟩,⟨(R u117 Z1905 117),Z6494,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2760 53)⟩,⟨⟨Z535,(R (R Z4344 u48 48) u112 112),Z535,Z535⟩,⟨(R u74 Z1326 74),(R (R Z5649 u96 96) u120 120),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R u57 Z2086 57),(R Z6789 u110 110),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3011 57)⟩,⟨⟨Z713,(R (R Z5029 u48 48) u112 112),Z713,Z713⟩,⟨Z1501,(R (R (R Z5847 u48 48) u112 112) u120 120),Z1501,Z1501⟩,⟨Z2295,Z7191,Z2295,Z2295⟩,Z3339⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3633,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,(R (R Z5299 u87 87) u120 120),Z942,Z942⟩,⟨Z1712,Z6314,Z1712,Z1712⟩,⟨(R Z2663 u123 123),Z7588,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u4 Z340 4),Z3801,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,(R Z5513 u96 96),Z1134,Z1134⟩,⟨Z1962,Z6542,Z1962,Z1962⟩,(R u53 Z2817 53)⟩,⟨⟨(R u68 Z580 68),(R (R Z4596 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1378,(R Z5698 u120 120),Z1378,Z1378⟩,⟨Z2157,Z6911,Z2157,Z2157⟩,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z735,(R (R Z5081 u48 48) u112 112),Z735,Z735⟩,⟨(R u78 Z1543 78),Z5978,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2354,Z7251,Z2354,Z2354⟩,Z3386⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3682,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z989 4),(R (R Z5348 u96 96) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z1764 u66 66) u100 100),Z6378,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,⟨(R (R Z2717 u100 100) u120 120),Z7647,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z378 68),Z3840,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z5569 u48 48) u112 112),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z1995,Z6594,Z1995,Z1995⟩,Z2882⟩,⟨⟨(R u78 Z627 78),(R Z4908 u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1419,(R (R Z5761 u48 48) u112 112),Z1419,Z1419⟩,⟨Z2217,Z6947,Z2217,Z2217⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z751,(R (R Z5131 u48 48) u112 112),Z751,Z751⟩,⟨Z1564,Z6046,Z1564,Z1564⟩,⟨(R Z2426 u48 48),Z7337,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3724,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1056 117),Z5411,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1825 4),Z6442,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),Z7689,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u74 Z476 74),Z3886,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1277 121),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2023,Z6661,Z2023,Z2023⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 (R u74 Z683 74) 78),Z4952,(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨Z1470,(R (R Z5817 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2246,Z7004,Z2246,Z2246⟩,(R u64 Z3269 64)⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z5186,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1602 u96 96),Z6174,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7426,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3539,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5215 u48 48) u87 87) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1610 64),Z6194,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7434,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z251,Z3732,Z251,Z251⟩,⟨(R Z1070 u87 87),(R Z5434 u96 96),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u4 Z1834 4),Z6457,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2749 117),Z7742,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z4104,Z493,Z493⟩,⟨Z1299,(R (R (R Z5635 u48 48) u96 96) u112 112),Z1299,Z1299⟩,⟨Z2030,(R Z6690 u110 110),Z2030,Z2030⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z692 78),(R Z4966 u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1475,(R (R Z5822 u48 48) u112 112),Z1475,Z1475⟩,⟨(R Z2267 u48 48),Z7028,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3587,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z908,(R (R (R Z5261 u48 48) u87 87) u112 112),Z908,Z908⟩,⟨(R u64 Z1626 64),Z6266,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2613,Z7477,Z2613,Z2613⟩⟩,⟨⟨Z309,Z3782,Z309,Z309⟩,⟨Z1115,(R (R Z5491 u48 48) u112 112),Z1115,Z1115⟩,⟨(R u117 Z1914 117),Z6513,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2785 117)⟩,⟨⟨Z544,(R (R (R Z4443 u48 48) u96 96) u112 112),Z544,Z544⟩,⟨Z1349,(R (R Z5680 u48 48) u112 112),Z1349,Z1349⟩,⟨(R u121 Z2115 121),Z6823,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3052⟩,⟨⟨Z719,(R (R Z5040 u48 48) u112 112),Z719,Z719⟩,⟨Z1509,(R (R Z5852 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2319,(R Z7198 u110 110),Z2319,Z2319⟩,Z3355⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3642,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R Z968 u87 87),(R Z5312 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1735,(R Z6334 u110 110),Z1735,Z1735⟩,⟨Z2671,(R Z7619 u110 110),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3809,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1153,(R (R Z5525 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1973,(R Z6554 u110 110),Z1973,Z1973⟩,(R u53 Z2822 53)⟩,⟨⟨(R u68 Z589 68),(R (R Z4653 u48 48) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1390 u123 123),(R (R Z5718 u48 48) u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u74 Z2177 74),Z6923,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z740,(R (R Z5108 u48 48) u112 112),Z740,Z740⟩,⟨Z1553,Z5994,Z1553,Z1553⟩,⟨Z2412,(R Z7279 u110 110),Z2412,Z2412⟩,Z3425⟩⟩,⟨⟨⟨Z175,Z3690,Z175,Z175⟩,⟨(R u68 Z1006 68),(R (R Z5375 u48 48) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1789,Z6402,Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R Z7656 u110 110),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3868,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1235,(R Z5588 u96 96),Z1235,Z1235⟩,⟨Z2004,Z6618,Z2004,Z2004⟩,(R u57 Z2919 57)⟩,⟨⟨(R u78 Z633 78),(R Z4923 u87 87),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1435,(R (R Z5771 u48 48) u112 112),Z1435,Z1435⟩,⟨Z2226,Z6972,Z2226,Z2226⟩,Z3228⟩,⟨⟨Z756,(R (R Z5150 u48 48) u112 112),Z756,Z756⟩,⟨Z1569,Z6062,Z1569,Z1569⟩,⟨Z2442,Z7356,Z2442,Z2442⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z859,(R (R Z5222 u87 87) u96 96),Z859,Z859⟩,⟨Z1614,Z6210,Z1614,Z1614⟩,⟨Z2576,Z7444,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z263 78),Z3738,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1088,(R (R Z5447 u48 48) u112 112),Z1088,Z1088⟩,⟨Z1871,Z6470,Z1871,Z1871⟩,⟨Z2753,Z7788,Z2753,Z2753⟩⟩,⟨⟨Z517,(R (R Z4164 u48 48) u112 112),Z517,Z517⟩,⟨Z1315,(R (R Z5639 u96 96) u120 120),Z1315,Z1315⟩,⟨(R Z2056 u48 48),Z6719,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z2955 57)⟩,⟨⟨Z706,(R (R (R Z4984 u48 48) u96 96) u112 112),Z706,Z706⟩,⟨Z1487,(R (R Z5840 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2278,Z7176,Z2278,Z2278⟩,Z3319⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3594,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z915 u66 66),(R (R (R Z5292 u48 48) u87 87) u112 112),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u65 Z1689 65),Z6282,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z7512,Z2635,Z2635⟩⟩,⟨⟨Z329,Z3789,Z329,Z329⟩,⟨Z1121,Z5496,Z1121,Z1121⟩,⟨Z1935,Z6522,Z1935,Z1935⟩,(R u117 Z2789 117)⟩,⟨⟨(R u4 Z554 4),(R Z4468 u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1364,(R (R Z5690 u48 48) u112 112),Z1364,Z1364⟩,⟨(R u121 Z2123 121),(R Z6870 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 Z3070 64)⟩,⟨⟨Z725,(R Z5047 u120 120),Z725,Z725⟩,⟨Z1518,Z5868,Z1518,Z1518⟩,⟨Z2336,Z7232,Z2336,Z2336⟩,Z3373⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3649,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z976 4),(R Z5327 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1743,Z6354,Z1743,Z1743⟩,⟨Z2691,Z7635,Z2691,Z2691⟩⟩,⟨⟨(R u68 Z365 68),Z3828,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1184,(R (R Z5544 u48 48) u112 112),Z1184,Z1184⟩,⟨Z1977,Z6562,Z1977,Z1977⟩,Z2865⟩,⟨⟨Z615,(R (R (R Z4660 u48 48) u112 112) u120 120),Z615,Z615⟩,⟨Z1394,(R (R Z5732 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2196,Z6934,Z2196,Z2196⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z744,(R (R (R Z5120 u48 48) u96 96) u112 112),Z744,Z744⟩,⟨Z1557,Z6010,Z1557,Z1557⟩,⟨Z2416,Z7295,Z2416,Z2416⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z188 1),Z3710,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u68 Z1013 68),(R (R Z5390 u48 48) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1808,Z6414,Z1808,Z1808⟩,⟨(R u53 Z2735 53),(R Z7669 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3876,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),(R Z5596 u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2009,(R Z6638 u110 110),Z2009,Z2009⟩,(R u57 Z2927 57)⟩,⟨⟨Z639,(R Z4936 u87 87),Z639,Z639⟩,⟨(R Z1443 u96 96),(R (R Z5789 u48 48) u112 112),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2236 u123 123),Z6979,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5173 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1573,Z6077,Z1573,Z1573⟩,⟨Z2446,Z7386,Z2446,Z2446⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R (R Z5235 u87 87) u96 96),Z882,Z882⟩,⟨Z1618,Z6226,Z1618,Z1618⟩,⟨Z2598,Z7450,Z2598,Z2598⟩⟩,⟨⟨(R Z277 u66 66),Z3749,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1100,(R (R Z5466 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1893,Z6482,Z1893,Z1893⟩,⟨(R u53 Z2757 53),(R Z7838 u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z526,(R Z4252 u87 87),Z526,Z526⟩,⟨(R u74 Z1320 74),(R Z5644 u96 96),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6781,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,(R u57 Z3002 57)⟩,⟨⟨Z710,(R (R Z5005 u48 48) u112 112),Z710,Z710⟩,⟨Z1498,(R (R Z5844 u48 48) u112 112),Z1498,Z1498⟩,⟨(R Z2292 u100 100),Z7182,(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3331⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3614,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z938,(R (R (R Z5296 u48 48) u87 87) u112 112),Z938,Z938⟩,⟨(R u65 Z1700 65),Z6306,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2649,Z7568,Z2649,Z2649⟩⟩,⟨⟨Z334,Z3797,Z334,Z334⟩,⟨Z1126,Z5507,Z1126,Z1126⟩,⟨Z1945,Z6537,Z1945,Z1945⟩,(R u53 Z2808 53)⟩,⟨⟨(R u4 Z566 4),Z4511,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1372,(R Z5694 u120 120),Z1372,Z1372⟩,⟨Z2131,Z6906,Z2131,Z2131⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z732,Z5073,Z732,Z732⟩,⟨(R u78 Z1534 78),Z5966,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2346 u110 110),Z7238,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3382⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3675,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),(R Z5340 u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R Z1761 u66 66) u100 100),Z6366,(R (R Z1761 u66 66) u100 100),(R (R Z1761 u66 66) u100 100)⟩,⟨(R (R Z2713 u100 100) u120 120),Z7644,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3835,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1197,(R (R Z5566 u48 48) u112 112),Z1197,Z1197⟩,⟨Z1986,Z6578,Z1986,Z1986⟩,(R u64 Z2877 64)⟩,⟨⟨(R Z622 u14 14),Z4676,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1407,(R (R Z5736 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2212,Z6938,Z2212,Z2212⟩,(R u64 Z3174 64)⟩,⟨⟨Z748,Z5127,Z748,Z748⟩,⟨Z1561,Z6034,Z1561,Z1561⟩,⟨Z2420,Z7301,Z2420,Z2420⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3719,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u53 Z1027 53),(R (R Z5401 u48 48) u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1816 u100 100),Z6430,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u117 Z2739 117),(R Z7683 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3881,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2014,Z6654,Z2014,Z2014⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 (R u74 Z679 74) 78),(R (R Z4945 u48 48) u112 112),(R u78 (R u74 Z679 74) 78),(R u78 (R u74 Z679 74) 78)⟩,⟨Z1447,(R (R Z5800 u48 48) u112 112),Z1447,Z1447⟩,⟨(R Z2241 u123 123),Z6995,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u64 Z3265 64)⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5177 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1598,Z6090,Z1598,Z1598⟩,⟨(R Z2450 u112 112),Z7423,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3582,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R (R Z5245 u87 87) u96 96),Z895,Z895⟩,⟨(R u64 Z1622 64),Z6246,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R Z2607 u122 122),Z7462,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z303,Z3763,Z303,Z303⟩,⟨Z1107,Z5486,Z1107,Z1107⟩,⟨(R u117 Z1907 117),Z6498,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2761 53)⟩,⟨⟨Z538,Z4352,Z538,Z538⟩,⟨(R u74 Z1328 74),(R (R Z5656 u48 48) u112 112),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u57 Z2089 57),Z6796,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3012 57)⟩,⟨⟨Z714,(R (R Z5036 u48 48) u112 112),Z714,Z714⟩,⟨Z1502,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1502,Z1502⟩,⟨Z2299,Z7192,Z2299,Z2299⟩,Z3341⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3635,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z943,(R Z5300 u87 87),Z943,Z943⟩,⟨Z1720,Z6318,Z1720,Z1720⟩,⟨(R Z2665 u123 123),Z7594,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3803,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1135,Z1135⟩,⟨Z1963,Z6545,Z1963,Z1963⟩,(R u53 Z2818 53)⟩,⟨⟨(R u68 Z581 68),Z4600,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1379,Z5699,Z1379,Z1379⟩,⟨(R Z2161 u10 10),(R Z6913 u110 110),(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z736,(R Z5084 u120 120),Z736,Z736⟩,⟨Z1544,Z5982,Z1544,Z1544⟩,⟨Z2356,(R Z7253 u110 110),Z2356,Z2356⟩,Z3388⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3683,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z5350 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1765,Z6382,Z1765,Z1765⟩,⟨(R (R Z2718 u100 100) u120 120),(R Z7648 u110 110),(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3841,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5570 u48 48) u112 112),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z1998,Z6602,Z1998,Z1998⟩,(R u57 Z2914 57)⟩,⟨⟨(R u78 Z628 78),(R (R Z4914 u48 48) u112 112),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1420,Z5762,Z1420,Z1420⟩,⟨Z2219,Z6953,Z2219,Z2219⟩,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨⟨Z752,Z5133,Z752,Z752⟩,⟨Z1565,Z6050,Z1565,Z1565⟩,⟨Z2438,(R Z7339 u110 110),Z2438,Z2438⟩,Z3471⟩⟩,⟨⟨⟨Z225,Z3725,Z225,Z225⟩,⟨(R u117 Z1058 117),Z5416,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1827 4),Z6450,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z7691,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 (R u74 Z479 74) 78),Z3891,(R u78 (R u74 Z479 74) 78),(R u78 (R u74 Z479 74) 78)⟩,⟨(R u121 Z1279 121),(R Z5630 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2024,Z6662,Z2024,Z2024⟩,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R Z4959 u48 48) u112 112),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1471,(R (R Z5818 u48 48) u112 112),Z1471,Z1471⟩,⟨(R Z2263 u48 48),(R Z7005 u110 110),(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R u64 Z3271 64)⟩,⟨⟨(R u1 Z814 1),(R Z5189 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u87 87) u96 96),Z6178,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7428,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3531⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29410 ok29410)
