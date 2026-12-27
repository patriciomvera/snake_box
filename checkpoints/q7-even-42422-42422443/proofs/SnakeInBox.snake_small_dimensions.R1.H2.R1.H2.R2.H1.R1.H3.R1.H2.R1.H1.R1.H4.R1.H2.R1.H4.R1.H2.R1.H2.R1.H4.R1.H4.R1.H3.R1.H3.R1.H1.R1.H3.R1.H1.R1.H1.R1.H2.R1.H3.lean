import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s25898 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 1008894837821472912) (lf 918821193858514974) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 927851487757353094) (lf 123153759010912) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 614443) (lf 14765555780) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 918836587491065914) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 11677974574) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898132676) (lf 14765096972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1007667)) (node (node (lf 10403111059) (lf 8456404999) (lf 10403111059) (lf 10403111059)) (node (lf 26941189365777) (lf 1080966172667199546) (lf 26941189365777) (lf 26941189365777)) (node (lf 12544308436063486623812) (lf 114359142055956) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3227925)) (node (node (lf 18143888236565) (lf 1026932871938015260) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178115550791936065562) (lf 16912449638) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 5839118367) (lf 107762877497376) (lf 5839118367) (lf 5839118367)) (lf 3457357))) (node (node (node (lf 1335435) (lf 9060401180) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 1026907584915603486) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 14496325720) (lf 14564270279) (lf 14564270279)) (lf 7315693613)) (node (node (lf 112711552835723) (lf 14630469637) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238057828838834188) (lf 12080300084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 131405666967695) (lf 91268994875406) (lf 131405666967695) (lf 131405666967695)) (lf 1693419988130267224)) (node (node (lf 84023517438318590189256710) (lf 119855693938778) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080961229026328744) (lf 13691191372) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 66526426882121) (lf 103364159832086) (lf 66526426882121) (lf 66526426882121)) (lf 3178785)) (node (node (lf 34636831121435) (lf 119855223881756) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810925) (lf 1135019264605601868) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013430876934635680) (lf 96768163708966) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3227993))) (node (node (node (lf 319495) (lf 981871589245796382) (lf 319495) (lf 319495)) (node (lf 783718705347707014) (lf 123156845821996) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 6107521035) (lf 7969687071156861091852) (lf 6107521035) (lf 6107521035)) (lf 8523751535)) (node (node (lf 6420178585566483398790) (lf 1032197) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 6936768500368374268044) (lf 98964100268084) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 101553901350691461298454544) (lf 5903633724897170210836) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16980476092)) (node (node (lf 5972959257) (lf 86867190202396) (lf 5972959257) (lf 5972959257)) (node (lf 103916265447573) (lf 16107044948) (lf 103916265447573) (lf 103916265447573)) (node (lf 12765696388194831515674) (lf 990888685379911706) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3178801)) (node (node (lf 4228112407) (lf 8855211861385427648542) (lf 4228112407) (lf 4228112407)) (node (lf 69823216607263) (lf 981897976518230094) (lf 69823216607263) (lf 69823216607263)) (node (lf 129757741613220) (lf 14765391920) (lf 129757741613220) (lf 129757741613220)) (lf 3424613))) (node (node (node (lf 1646727) (lf 94566926499884) (lf 1646727) (lf 1646727)) (node (lf 11879653541) (lf 94566456688684) (lf 11879653541) (lf 11879653541)) (node (lf 12249124496039062568972) (lf 7231970430594467725324) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 13577312605488510992464)) (node (node (lf 9731956877) (lf 1008919575154917454) (lf 9731956877) (lf 9731956877)) (node (lf 97318524477583) (lf 123157785346106) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609906966728) (lf 990883187419037716) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3227913)) (node (node (lf 50031738724379) (lf 12482723868) (lf 50031738724379) (lf 50031738724379)) (node (lf 1368215) (lf 14630715482) (lf 1368215) (lf 1368215)) (node (lf 6510305359) (lf 127553684439066) (lf 6510305359) (lf 6510305359)) (lf 3522875)) (node (node (lf 855771350710796430) (lf 112160789856286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042054213) (lf 1008926169741606998) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738633) (lf 114361826410556) (lf 66527500738633) (lf 66527500738633)) (lf 3482023)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 2886000675) (lf 1080950779504394270) (lf 2886000675) (lf 2886000675)) (node (lf 4899528773) (lf 1135032458745413732) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 114362497499206) (lf 1941675) (lf 1941675))) (node (node (lf 10403045515) (lf 102263641784378) (lf 10403045515) (lf 10403045515)) (node (lf 12550758563) (lf 8412643134799017001006) (lf 12550758563) (lf 12550758563)) (node (lf 8707854107422429315212) (lf 5903633721598635327502) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13651140117477859147826)) (node (node (lf 29139004497941) (lf 123154228576342) (lf 29139004497941) (lf 29139004497941)) (node (lf 11215841098488869093392) (lf 1008908579568877626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587207) (lf 14765162516) (lf 48934106587207) (lf 48934106587207)) (lf 3211543)) (node (node (lf 33537051025429) (lf 1008919572671741980) (lf 33537051025429) (lf 33537051025429)) (node (lf 104466222637210) (lf 16107159664) (lf 104466222637210) (lf 104466222637210)) (node (lf 12913288357932333383710) (lf 114359947362336) (lf 12913288357932333383710) (lf 12913288357932333383710)) (lf 3244369))) (node (node (node (lf 1597603) (lf 783713205641134110) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 1134993975972691998) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 5903624713299868942348) (lf 15638012101) (lf 15638012101)) (lf 16175177957)) (node (node (lf 918828891447050372) (lf 15033475168) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 103915460059301) (lf 138550545711156) (lf 103915460059301) (lf 103915460059301)) (node (lf 936862535504150670) (lf 990895281644470286) (lf 936862535504150670) (lf 936862535504150670)) (lf 1040507)) (node (node (lf 10671562903) (lf 125353252077668) (lf 10671562903) (lf 10671562903)) (node (lf 1080961228892078224) (lf 119860592590926) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426865737) (lf 107762206408726) (lf 66526426865737) (lf 66526426865737)) (lf 3178789)) (node (node (lf 2214846487) (lf 125351171489820) (lf 2214846487) (lf 2214846487)) (node (lf 139100906021045) (lf 112158642733132) (lf 139100906021045) (lf 139100906021045)) (node (lf 827491) (lf 104464745218086) (lf 827491) (lf 827491)) (lf 3391835))) (node (node (node (lf 1368199) (lf 1080950780913909790) (lf 1368199) (lf 1368199)) (node (lf 3825541159) (lf 138550008840236) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 87970325725196) (lf 13758980235) (lf 13758980235)) (lf 7449927759)) (node (node (lf 7600842271574514024582) (lf 927853682350473292) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8707709974640019669132) (lf 8855464075059188760628) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595533) (lf 6936669407425293664276) (lf 132505178595533) (lf 132505178595533)) (lf 8523735103)) (node (node (lf 12416393367) (lf 1134993975837704220) (lf 12416393367) (lf 12416393367)) (node (lf 103366442524820) (lf 14630469718) (lf 103366442524820) (lf 103366442524820)) (node (lf 120960977551514) (lf 7969840201240773361690) (lf 120960977551514) (lf 120960977551514)) (lf 3375413)) (node (node (lf 105014166282395) (lf 783713202218582046) (lf 105014166282395) (lf 105014166282395)) (node (lf 12819226783) (lf 1080977168723214414) (lf 12819226783) (lf 12819226783)) (node (lf 13208337187768711561254) (lf 104465953177656) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 3359079))) (node (node (node (lf 1646725) (lf 95666572017710) (lf 1646725) (lf 1646725)) (node (lf 15637815465) (lf 837765193840148526) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082829) (lf 103363488743436) (lf 114912724082829) (lf 114912724082829)) (lf 132507191877809)) (node (node (lf 10805715085) (lf 113258624122958) (lf 10805715085) (lf 10805715085)) (node (lf 96218744414351) (lf 138550948364346) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855446076609906933904) (lf 96766955749396) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3195149)) (node (node (lf 102815008776339) (lf 13825064988) (lf 102815008776339) (lf 102815008776339)) (node (lf 1405154423310975000) (lf 15033221216) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8523620439) (lf 91270202834976) (lf 8523620439) (lf 8523620439)) (lf 3195205)) (node (node (lf 53328528777241) (lf 119857371365406) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115943860034904068) (lf 1135026961187029078) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131957033566408) (lf 107764890763326) (lf 131957033566408) (lf 131957033566408)) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1008893184392740894) (lf 11476983971) (lf 11476983971)) (node (lf 5436416069) (lf 8456700006) (lf 5436416069) (lf 5436416069)) (node (lf 130857723052202) (lf 14765654096) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 13624369291) (lf 13825515598) (lf 13624369291) (lf 13624369291)) (node (lf 24741897609229) (lf 981880384734838830) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 7010456380421731205134) (lf 44535523106831) (lf 44535523106831)) (lf 8121131061)) (node (node (lf 83418980840614172431630340) (lf 8926462038) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318524526761) (lf 113263388508236) (lf 97318524526761) (lf 97318524526761)) (node (lf 5839151175) (lf 84672461881366) (lf 5839151175) (lf 5839151175)) (lf 3326231)) (node (node (lf 33537319477261) (lf 123151745466396) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 927853679062138956) (lf 1548349) (lf 1548349)) (node (lf 6510288929) (lf 127554087092256) (lf 6510288929) (lf 6510288929)) (lf 3391829))) (node (node (node (lf 303109) (lf 10604290078) (lf 303109) (lf 303109)) (node (lf 8412526040113757855876) (lf 810742499382820908) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663051) (lf 7969660049559096819724) (lf 1663051) (lf 1663051)) (lf 16980484325)) (node (node (lf 81604190059559036492267526) (lf 16107044869) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 97318390243469) (lf 927840485056823348) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071970524325265550) (lf 107761669537806) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 1711436586065756268)) (node (node (lf 1677910037) (lf 131950321844336) (lf 1677910037) (lf 1677910037)) (node (lf 1482805) (lf 131955220676686) (lf 1482805) (lf 1482805)) (node (lf 103972048137830297584074776) (lf 14765178902) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3162407)) (node (node (lf 17044242358287) (lf 131948912361500) (lf 17044242358287) (lf 17044242358287)) (node (lf 138551150198964) (lf 981897974504931406) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 101166881374256) (lf 57731139018789) (lf 57731139018789)) (lf 3539291))) (node (node (node (lf 335889) (lf 1134993976576671774) (lf 335889) (lf 335889)) (node (lf 7046766629) (lf 927836089694666796) (lf 7046766629) (lf 7046766629)) (node (lf 14698504387) (lf 7231916387398939181068) (lf 14698504387) (lf 14698504387)) (lf 7449731119)) (node (node (lf 3288473615) (lf 112159112544332) (lf 3288473615) (lf 3288473615)) (node (lf 34637904994343) (lf 1080962875072053300) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573265) (lf 6789122476433113088020) (lf 123709085573265) (lf 123709085573265)) (lf 3227907)) (node (node (lf 14563877013) (lf 1008900880973791260) (lf 14563877013) (lf 14563877013)) (node (lf 12819308695) (lf 16107044950) (lf 12819308695) (lf 12819308695)) (node (lf 139103053766861) (lf 104463939911706) (lf 139103053766861) (lf 139103053766861)) (lf 3227961)) (node (node (lf 87421577519247) (lf 783713205037154334) (lf 87421577519247) (lf 87421577519247)) (node (lf 13356277955) (lf 8456421460) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 14765457464) (lf 66527500755045) (lf 66527500755045)) (lf 3457387))) (node (node (node (lf 1384601) (lf 918833288956182580) (lf 1384601) (lf 1384601)) (node (lf 3959791659) (lf 11677646894) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301381) (lf 107761535320076) (lf 121510062301381) (lf 121510062301381)) (lf 1085498367919587536)) (node (node (lf 14027071633) (lf 113258154016775) (lf 14027071633) (lf 14027071633)) (node (lf 7010555477762724118670) (lf 927843783591706682) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5704933443) (lf 990895282047123476) (lf 5704933443) (lf 5704933443)) (lf 3162383)) (node (node (lf 120409073901723) (lf 15033171996) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 15033417824) (lf 12416622745) (lf 12416622745)) (node (lf 8523620383) (lf 7969822190140798730272) (lf 8523620383) (lf 8523620383)) (lf 3342661)) (node (node (lf 10625756950164884652056) (lf 131951999451166) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1026932878448541828) (lf 131949851967574) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957033337000) (lf 127556100358206) (lf 131957033337000) (lf 131957033337000)) (lf 3375481)))) (node (node (node (node (lf 1204359) (lf 1089564) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 9298140884738121613342) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 11811971120) (lf 7047094345) (lf 7047094345)) (node (lf 7584194637) (lf 127557845188696) (lf 7584194637) (lf 7584194637))) (node (node (lf 80999653353768227677749252) (lf 704517) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 8264979113515059462196) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302181903) (lf 7969714093854136991758) (lf 5302181903) (lf 5302181903)) (lf 7852564565)) (node (node (lf 98966046916740) (lf 1008926172224684122) (lf 98966046916740) (lf 98966046916740)) (node (lf 132503030849681) (lf 123158993305676) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332287348821) (lf 91269531746326) (lf 53332287348821) (lf 53332287348821)) (lf 3277083)) (node (node (lf 10478020865789331144716) (lf 8456421404) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 33539064438813) (lf 112158239785036) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890961569) (lf 103365099356196) (lf 123709890961569) (lf 123709890961569)) (lf 3408215))) (node (node (node (lf 1351813) (lf 927828393717252126) (lf 1351813) (lf 1351813)) (node (lf 10847144904496058220550) (lf 113261241024556) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214723) (lf 6789077436038792790028) (lf 5302214723) (lf 5302214723)) (lf 16980484269)) (node (node (lf 96217938927759) (lf 1089656) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 1026919677798547508) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192783) (lf 114358739402766) (lf 62128917192783) (lf 62128917192783)) (lf 14020088513050675347516)) (node (node (lf 2214797333) (lf 10603446300) (lf 2214797333) (lf 2214797333)) (node (lf 33538661720085) (lf 704596) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564262040) (lf 990879889286758426) (lf 14564262040) (lf 14564262040)) (lf 3375405)) (node (node (lf 2080595983) (lf 131949851967516) (lf 2080595983) (lf 2080595983)) (node (lf 1564735) (lf 113257751429198) (lf 1564735) (lf 1564735)) (node (lf 128108474179749) (lf 107763951239216) (lf 128108474179749) (lf 128108474179749)) (lf 3342687))) (node (node (node (lf 79791760605869320014184452) (lf 11543830572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 8855419034664868462636) (lf 11342766245) (lf 11342766245)) (node (lf 59928820162573) (lf 7231952416195958210572) (lf 59928820162573) (lf 59928820162573)) (lf 1974385)) (node (node (lf 5435957261) (lf 113258623844430) (lf 5435957261) (lf 5435957261)) (node (lf 34637770711055) (lf 113262180548666) (lf 34637770711055) (lf 34637770711055)) (node (lf 132506252353741) (lf 6936714443421567451156) (lf 132506252353741) (lf 132506252353741)) (lf 3514795)) (node (node (lf 7969822190145161576596) (lf 12080021532) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1515671) (lf 123159932829786) (lf 1515671) (lf 1515671)) (node (lf 1135030266232520908) (lf 114359544709146) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3391803)) (node (node (lf 720663361889681550) (lf 9297969747952281223198) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1613893) (lf 8456552532) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 990900782289698876) (lf 66527500755017) (lf 66527500755017)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 1008905281503756340) (lf 1006739467) (lf 1006739467)) (node (lf 3959775267) (lf 11677777966) (lf 3959775267) (lf 3959775267)) (node (lf 130306155323533) (lf 990910674673270796) (lf 130306155323533) (lf 130306155323533)) (lf 1085498367650955440)) (node (node (lf 1812111379) (lf 125353251864660) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 927843785873408058) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107586579) (lf 7674737328758622568468) (lf 6107586579) (lf 6107586579)) (lf 3293455)) (node (node (lf 981871590588432522) (lf 983068) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576115739) (lf 138553766936676) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523571279) (lf 990895282852429856) (lf 8523571279) (lf 8523571279)) (lf 3260743)) (node (node (lf 88521290481808) (lf 918821191039942686) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 8855464095949909688410) (lf 56630687948871) (lf 56630687948871)) (node (lf 909411) (lf 8560226106682844512324) (lf 909411) (lf 909411)) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 123156108083344) (lf 8043708244528061857822) (lf 123156108083344) (lf 123156108083344)) (node (lf 109964519030918) (lf 1135032458745266276) (lf 109964519030918) (lf 109964519030918)) (node (lf 109412288176133264657432618) (lf 127556503011396) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 927843786880041018) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 7600977388355065577518) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 127552744914956) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 811091)) (node (node (lf 84672462880915) (lf 9060728916) (lf 84672462880915) (lf 84672462880915)) (node (lf 62125695688749) (lf 102262635151418) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623764) (lf 990910675210141716) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3277077)) (node (node (lf 18143888236557) (lf 112158642372636) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 1032294) (lf 105016045559963) (lf 105016045559963)) (node (lf 8523538463) (lf 990900780410650656) (lf 8523538463) (lf 8523538463)) (lf 3490125))) (node (node (node (lf 1597579) (lf 123151744991239) (lf 1597579) (lf 1597579)) (node (lf 125905692565667) (lf 86869875146782) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 78074720927756) (lf 15638012103) (lf 15638012103)) (lf 8389501005)) (node (node (lf 774698310208405636) (lf 14630821978) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390292645) (lf 119858847760436) (lf 97318390292645) (lf 97318390292645)) (node (lf 113813078204559) (lf 96766553096206) (lf 113813078204559) (lf 113813078204559)) (lf 1693419988130267192)) (node (node (lf 10256777027746147745798) (lf 1026943869269082208) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8855234388183685070992) (lf 13691240524) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526426882073) (lf 990896381692985366) (lf 66526426882073) (lf 66526426882073)) (lf 3211553)) (node (node (lf 2214846491) (lf 123152148201500) (lf 2214846491) (lf 2214846491)) (node (lf 68723570810909) (lf 981896877409255500) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709823844512) (lf 101166210285606) (lf 123709823844512) (lf 123709823844512)) (lf 3277145))) (node (node (node (lf 581639) (lf 1008893186875850782) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 125355869110316) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 990876589812301836) (lf 13893214411) (lf 13893214411)) (lf 7584211023)) (node (node (lf 7600770206283894702214) (lf 1089662) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8707709976289488486564) (lf 98964502921268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 101553901350691461164236816) (lf 7969669061156398088212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16980345020)) (node (node (lf 5973155865) (lf 1008893184392282140) (lf 5973155865) (lf 5973155865)) (node (lf 101716973625493) (lf 983124) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510733373595) (lf 96767358402586) (lf 121510733373595) (lf 121510733373595)) (lf 3244337)) (node (node (lf 4228112399) (lf 774706005782396958) (lf 4228112399) (lf 4228112399)) (node (lf 12819325103) (lf 981897976920883278) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 127555160834096) (lf 57731273252903) (lf 57731273252903)) (lf 3457381))) (node (node (node (lf 1187973) (lf 11678031918) (lf 1187973) (lf 1187973)) (node (lf 12416524453) (lf 98967723868206) (lf 12416524453) (lf 12416524453)) (node (lf 12249124497688531337228) (lf 7674692288364302270476) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 13577312605488510992432)) (node (node (lf 10805715087) (lf 1026933973664432206) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221927) (lf 12483084346) (lf 131403519221927) (lf 131403519221927)) (node (lf 8265082710607389065360) (lf 91269397528596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3260681)) (node (node (lf 50031738740763) (lf 1008908577555300380) (lf 50031738740763) (lf 50031738740763)) (node (lf 104465954029718) (lf 138553095848026) (lf 104465954029718) (lf 104465954029718)) (node (lf 8523620443) (lf 990882088712699936) (lf 8523620443) (lf 8523620443)) (lf 3350935)) (node (node (lf 1318945) (lf 113260301500446) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 119853613269078) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642281) (lf 118759872987196) (lf 66528037642281) (lf 66528037642281)) (lf 3539313)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 1134993975838146590) (lf 3422871587) (lf 3422871587)) (node (lf 5436416071) (lf 125352782266468) (lf 5436416071) (lf 5436416071)) (node (lf 1958091) (lf 118760544075846) (lf 1958091) (lf 1958091))) (node (node (lf 11476787339) (lf 1080966174210916410) (lf 11476787339) (lf 11476787339)) (node (lf 12550758539) (lf 927837189206294574) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 6936651389728249266190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8389599349)) (node (node (lf 46732801187861) (lf 125353251864662) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494582086001678942224) (lf 1026922978078392378) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5973401671) (lf 127553281785876) (lf 5973401671) (lf 5973401671)) (lf 3227927)) (node (node (lf 33537051025421) (lf 113258154016796) (lf 33537051025421) (lf 33537051025421)) (node (lf 855787295844155546) (lf 16912449656) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12913288357932064948254) (lf 990910676015448096) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3260753))) (node (node (node (lf 7158066364012550996100) (lf 810734803271188510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 95669054717996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564335817) (lf 6051198665889813790732) (lf 14564335817) (lf 14564335817)) (lf 16980517101)) (node (node (lf 918828891648401540) (lf 15033171975) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95119232770189) (lf 12080627764) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781587041621250719886) (lf 103363622961166) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 1007707)) (node (node (lf 10671546515) (lf 125353386295396) (lf 10671546515) (lf 10671546515)) (node (lf 3959857203) (lf 123159127523406) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865689) (lf 108861718052886) (lf 66526426865689) (lf 66526426865689)) (lf 3195173)) (node (node (lf 34636831121423) (lf 1080989262411497500) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021037) (lf 113255469711438) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 108862791794726) (lf 843875) (lf 843875)) (lf 3440987))) (node (node (node (lf 1630343) (lf 1080950781048127518) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 11543756844) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 90169349013516) (lf 13893198019) (lf 13893198019)) (lf 7449927727)) (node (node (lf 1187857) (lf 112159112216652) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488437388) (lf 1026919679140855860) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 990876590349172756) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884832075838)) (node (node (lf 14563877015) (lf 86869874556956) (lf 14563877015) (lf 14563877015)) (node (lf 101167217803412) (lf 15033172054) (lf 101167217803412) (lf 101167217803412)) (node (lf 14698496154) (lf 990895282449776666) (lf 14698496154) (lf 14698496154)) (lf 3522869)) (node (node (lf 88521357582479) (lf 783713202352799774) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015844126878) (lf 113258154360910) (lf 105015844126878) (lf 105015844126878)) (node (lf 13208364209366475784230) (lf 107764488110136) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3424615))) (node (node (node (lf 1253521) (lf 1080959577141149742) (lf 1253521) (lf 1253521)) (node (lf 15637881001) (lf 112161863598126) (lf 15637881001) (lf 15637881001)) (node (lf 121509793849541) (lf 104463000387596) (lf 121509793849541) (lf 121509793849541)) (lf 132507057856721)) (node (node (lf 11879456909) (lf 1135020364721520718) (lf 11879456909) (lf 11879456909)) (node (lf 105015105904783) (lf 12483280954) (lf 105015105904783) (lf 105015105904783)) (node (lf 8855446076609772716176) (lf 7969822183543728963604) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3244301)) (node (node (lf 120407194820755) (lf 688156) (lf 120407194820755) (lf 120407194820755)) (node (lf 11511308765289616048152) (lf 131956428636256) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510272543) (lf 6936768493214165762080) (lf 6510272543) (lf 6510272543)) (lf 3227973)) (node (node (lf 53328528777233) (lf 123155906297886) (lf 53328528777233) (lf 53328528777233)) (node (lf 918844288368394372) (lf 119855223881814) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131957033566376) (lf 114361960628286) (lf 131957033566376) (lf 131957033566376)) (lf 3506547)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 93469629776035) (lf 1134993975838162974) (lf 93469629776035) (lf 93469629776035)) (node (lf 5973286981) (lf 792710506875322380) (lf 5973286981) (lf 5973286981)) (node (lf 1941613) (lf 127557308317776) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 13825531982) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 1080959576537169966) (lf 33538393350181) (lf 33538393350181)) (node (lf 7449747535) (lf 7969687072256372719630) (lf 7449747535) (lf 7449747535)) (lf 8389566565)) (node (node (lf 810731505810817156) (lf 138547391594582) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97318524526737) (lf 13690896460) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839052823) (lf 7969714098252183502870) (lf 5839052823) (lf 5839052823)) (lf 3162395)) (node (node (lf 33537050976269) (lf 6845808668) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 8043708269816829296716) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510223393) (lf 96768029491236) (lf 6510223393) (lf 6510223393)) (lf 3424597))) (node (node (node (lf 565253) (lf 10604306462) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 102266124582956) (lf 1368103) (lf 1368103)) (node (lf 5302231115) (lf 990873291277369356) (lf 5302231115) (lf 5302231115)) (lf 15906676941)) (node (node (lf 81605370651179753903570950) (lf 16107217008) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 130304007577765) (lf 8265069185507607035956) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 990900779202691086) (lf 1712209) (lf 1712209)) (lf 14020088513050675347516)) (node (node (lf 2214797335) (lf 131950456062064) (lf 2214797335) (lf 2214797335)) (node (lf 31339638579221) (lf 13825409102) (lf 31339638579221) (lf 31339638579221)) (node (lf 15034163400) (lf 127553416003606) (lf 15034163400) (lf 15034163400)) (lf 3211559)) (node (node (lf 34636696870935) (lf 8053899292) (lf 34636696870935) (lf 34636696870935)) (node (lf 138551150198956) (lf 1008919572671807566) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076773038304280644) (lf 990895283926171696) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162463))) (node (node (node (lf 598033) (lf 86870345105438) (lf 598033) (lf 598033)) (node (lf 3825606697) (lf 94563772039212) (lf 3825606697) (lf 3825606697)) (node (lf 1679437) (lf 7674638245168773726220) (lf 1679437) (lf 1679437)) (lf 16175194319)) (node (node (lf 5435957263) (lf 113258623828046) (lf 5435957263) (lf 5435957263)) (node (lf 26941189316623) (lf 98964503199796) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 7969714097152671875092) (lf 132505178595473) (lf 132505178595473)) (lf 3293443)) (node (node (lf 12416458905) (lf 94566456066076) (lf 12416458905) (lf 12416458905)) (node (lf 1564857) (lf 983126) (lf 1564857) (lf 1564857)) (node (lf 139103322218701) (lf 107762474844186) (lf 139103322218701) (lf 139103322218701)) (lf 3277113)) (node (node (lf 105014032031895) (lf 98966650126366) (lf 105014032031895) (lf 105014032031895)) (node (lf 13624713411) (lf 1080983764853276756) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 127555697705016) (lf 66528037642343) (lf 66528037642343)) (lf 3506539))) (node (node (node (lf 1646745) (lf 98964972666932) (lf 1646745) (lf 1646745)) (node (lf 3154468899) (lf 119858445107246) (lf 3154468899) (lf 3154468899)) (node (lf 114912724033677) (lf 7969885229540465754124) (lf 114912724033677) (lf 114912724033677)) (lf 1085498367919587504)) (node (node (lf 14027202705) (lf 8926183508) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 8043708259921224646714) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5704933395) (lf 103364025614356) (lf 5704933395) (lf 5704933395)) (lf 3211535)) (node (node (lf 120409073868947) (lf 15301640220) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716906541208) (lf 15301656676) (lf 101716906541208) (lf 101716906541208)) (node (lf 6107619407) (lf 990893083829141536) (lf 6107619407) (lf 6107619407)) (lf 3162439)) (node (node (lf 10625756950164884619280) (lf 10604183582) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1026932878649892996) (lf 8456699990) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992018976014504) (lf 7674737355146901635140) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3408249)))) (node (node (node (node (lf 1335431) (lf 1105948) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 981871588641816606) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047159881) (lf 11812167728) (lf 7047159881) (lf 7047159881)) (node (lf 7584194605) (lf 15571058792) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000833945388945089052676) (lf 1089622) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651620) (lf 837768495193604148) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912858300559) (lf 990879888481452046) (lf 114912858300559) (lf 114912858300559)) (lf 7852564533)) (node (node (lf 98966248267908) (lf 1026940570734198874) (lf 98966248267908) (lf 98966248267908)) (node (lf 132503030833321) (lf 125358016593996) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426882133) (lf 96767089967126) (lf 66526426882133) (lf 66526426882133)) (lf 3375389)) (node (node (lf 1302559) (lf 1008926169741606940) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 112158642438220) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890896033) (lf 118758262374436) (lf 123709890896033) (lf 123709890896033)) (lf 3424599))) (node (node (node (lf 1613957) (lf 86870344761374) (lf 1613957) (lf 1613957)) (node (lf 10847144907794660253702) (lf 11543412780) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 6107553867) (lf 6936651388628737638412) (lf 6107553867) (lf 6107553867)) (lf 15906480301)) (node (node (lf 113810124972175) (lf 983047) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915460010125) (lf 98964100251700) (lf 103915460010125) (lf 103915460010125)) (node (lf 62127843418185) (lf 118756785979406) (lf 62127843418185) (lf 62127843418185)) (lf 1711436585663037500)) (node (node (lf 3825410069) (lf 918821190502694940) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337380) (lf 14630469716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123159866572952) (lf 87971265249306) (lf 123159866572952) (lf 123159866572952)) (lf 3440941)) (node (node (lf 4228112411) (lf 8456699932) (lf 4228112411) (lf 4228112411)) (node (lf 34638576082975) (lf 113258154082382) (lf 34638576082975) (lf 34638576082975)) (node (lf 129757943210180) (lf 108863462883376) (lf 129757943210180) (lf 129757943210180)) (lf 3514795))) (node (node (node (lf 1187975) (lf 918828890909671468) (lf 1187975) (lf 1187975)) (node (lf 11879653543) (lf 1008900882987483180) (lf 11879653543) (lf 11879653543)) (node (lf 12249124497688531386436) (lf 7674674273965792755724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856913489)) (node (node (lf 3288604689) (lf 113255469662215) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510375) (lf 12482936890) (lf 97318524510375) (lf 97318524510375)) (node (lf 132505178579089) (lf 7231862348601457147924) (lf 132505178579089) (lf 132505178579089)) (lf 3383707)) (node (node (lf 1269787) (lf 918833285130780700) (lf 1269787) (lf 1269787)) (node (lf 12819161239) (lf 125358956118106) (lf 12819161239) (lf 12819161239)) (node (lf 138553297944780) (lf 990910675612794906) (lf 138553297944780) (lf 138553297944780)) (lf 3440955)) (node (node (lf 855771900802187414) (lf 810734802801426462) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530505150531) (lf 131949449314388) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500754985) (lf 108864268189756) (lf 66527500754985) (lf 66527500754985)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 98964502642693) (lf 1812045835) (lf 1812045835)) (node (lf 3959775243) (lf 131953073193006) (lf 3959775243) (lf 3959775243)) (node (lf 130306960629957) (lf 8560262104693537964044) (lf 130306960629957) (lf 130306960629957)) (lf 1085497268139327664)) (node (node (lf 1812127763) (lf 131950455947348) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 927843786276061242) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 990900779605344276) (lf 48933972369429) (lf 48933972369429)) (lf 3326223)) (node (node (lf 981886983952621714) (lf 16912449564) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 94905178124558541550665770) (lf 15301853284) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6107553823) (lf 103364830920736) (lf 6107553823) (lf 6107553823)) (lf 3342663)) (node (node (lf 1008894837821472912) (lf 918821191174160414) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 98530627489893313900199942) (lf 119855223980122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 8560262135479863541828) (lf 909355) (lf 909355)) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 2617548835) (lf 8265069173412979130398) (lf 2617548835) (lf 2617548835)) (node (lf 113263121064070) (lf 125352782119012) (lf 113263121064070) (lf 113263121064070)) (node (lf 1958125) (lf 7969930297422576746566) (lf 1958125) (lf 1958125))) (node (node (lf 11476770955) (lf 102263507550266) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 927837186387722286) (lf 11745452195) (lf 11745452195)) (node (lf 8707800064226900869260) (lf 7010429358823966933006) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 811059)) (node (node (lf 1220629) (lf 119855693643862) (lf 1220629) (lf 1220629)) (node (lf 62125695688745) (lf 102263037804602) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974708232082422267924) (lf 118757188632596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3326229)) (node (node (lf 33537319477275) (lf 113255469662236) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399583387) (lf 16107110512) (lf 103916399583387) (lf 103916399583387)) (node (lf 8523472927) (lf 108862389141536) (lf 8523472927) (lf 8523472927)) (lf 3178833))) (node (node (node (lf 1335443) (lf 8926511132) (lf 1335443) (lf 1335443)) (node (lf 125906229436579) (lf 1080950780444147742) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 5534689831825006821388) (lf 14027399365) (lf 14027399365)) (lf 8389500973)) (node (node (lf 918813498284261508) (lf 14630469639) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915728511147) (lf 123157382692916) (lf 103915728511147) (lf 103915728511147)) (node (lf 131405532684431) (lf 7969822180245194080270) (lf 131405532684431) (lf 131405532684431)) (lf 1693419988130136120)) (node (node (lf 10256777031044749778950) (lf 1026943869403299936) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1080961229026328720) (lf 13825114190) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 53332287332425) (lf 104463671476246) (lf 53332287332425) (lf 53332287332425)) (lf 3244321)) (node (node (lf 18144022421519) (lf 1080987063388209180) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570745373) (lf 112158642585676) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709823778976) (lf 990895283255083046) (lf 123709823778976) (lf 123709823778976)) (lf 3342681))) (node (node (node (lf 1171591) (lf 1026907585385365534) (lf 1171591) (lf 1171591)) (node (lf 2751782949) (lf 131952938975276) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 84671790792716) (lf 13758980291) (lf 13758980291)) (lf 7584210991)) (node (node (lf 7600842263877932630150) (lf 1032199) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8707655931444491223180) (lf 8855419039062914973748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 990874391325884436) (lf 114912858317001) (lf 114912858317001)) (lf 139104060407996)) (node (node (lf 10268893333) (lf 86868263944220) (lf 10268893333) (lf 10268893333)) (node (lf 103915996881045) (lf 16912449620) (lf 103915996881045) (lf 103915996881045)) (node (lf 14765744330) (lf 990893083426488346) (lf 14765744330) (lf 14765744330)) (lf 3260721)) (node (node (lf 88521357615255) (lf 6641611579735509680158) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325087) (lf 1008919574685155406) (lf 12819325087) (lf 12819325087)) (node (lf 13208364209916567371846) (lf 990895284463042616) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 3506533))) (node (node (node (lf 1253509) (lf 11678048302) (lf 1253509) (lf 1253509)) (node (lf 15637749925) (lf 8264952088618760306734) (lf 15637749925) (lf 15637749925)) (node (lf 114912724082885) (lf 7969840193544191967244) (lf 114912724082885) (lf 114912724082885)) (lf 13577312605488510795824)) (node (node (lf 11879456911) (lf 113258623975502) (lf 11879456911) (lf 11879456911)) (node (lf 105015240155279) (lf 131953878499386) (lf 105015240155279) (lf 105015240155279)) (node (lf 8855378520966094717072) (lf 6936768486617095995412) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3293449)) (node (node (lf 85231410240267290920763402) (lf 102263037575196) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 14630764634) (lf 1515577) (lf 1515577)) (node (lf 6510305311) (lf 90170691190816) (lf 6510305311) (lf 6510305311)) (lf 3547567)) (node (node (lf 18144022470673) (lf 10603888670) (lf 18144022470673) (lf 18144022470673)) (node (lf 97926090784102505085681668) (lf 1080983764853276758) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789388489) (lf 14765490236) (lf 132506789388489) (lf 132506789388489)) (lf 3359091)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 86869874999326) (lf 11208532131) (lf 11208532131)) (node (lf 5973286983) (lf 131949851967590) (lf 5973286983) (lf 5973286983)) (node (lf 1958059) (lf 1044956073117417542) (lf 1958059) (lf 1958059))) (node (node (lf 13624270987) (lf 102263642112058) (lf 13624270987) (lf 13624270987)) (node (lf 6862972516324592599178) (lf 1026916379263680558) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695823) (lf 82472901722126) (lf 1695823) (lf 1695823)) (lf 8121131109)) (node (node (lf 83417800140907063963435012) (lf 8926314582) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795094032) (lf 1080966173606936634) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5973401623) (lf 5903651740395191353366) (lf 5973401623) (lf 5973401623)) (lf 3277079)) (node (node (lf 18143888187405) (lf 8456405020) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366643761306) (lf 1032312) (lf 103366643761306) (lf 103366643761306)) (node (lf 1843297) (lf 118757993938976) (lf 1843297) (lf 1843297)) (lf 3342673))) (node (node (node (lf 106501) (lf 837756401169678366) (lf 106501) (lf 106501)) (node (lf 8412490009117514285188) (lf 98967589650476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638077641) (lf 6493920523659648335884) (lf 15638077641) (lf 15638077641)) (lf 16175177933)) (node (node (lf 1171471) (lf 15301910628) (lf 1171471) (lf 1171471)) (node (lf 103915460059277) (lf 8855355988668131672116) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071971074416656526) (lf 7969849201842958352398) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1007675)) (node (node (lf 711652314142883974) (lf 8926511206) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959840803) (lf 125358150811726) (lf 3959840803) (lf 3959840803)) (node (lf 103971162662587912732344344) (lf 114359276273686) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227941)) (node (node (lf 2214846479) (lf 125352379449372) (lf 2214846479) (lf 2214846479)) (node (lf 139100905971885) (lf 1080977167783460942) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 14765309990) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 335877) (lf 86870345056286) (lf 335877) (lf 335877)) (node (lf 3288670245) (lf 918828890037256236) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 91268860657676) (lf 14698537163) (lf 14698537163)) (lf 8523735119)) (node (node (lf 1140973581) (lf 981896877879017548) (lf 1140973581) (lf 1140973581)) (node (lf 1433647) (lf 1026919679543509044) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 84672327663636) (lf 132505178595529) (lf 132505178595529)) (lf 3162371)) (node (node (lf 10805780629) (lf 11543085084) (lf 10805780629) (lf 10805780629)) (node (lf 103366241058964) (lf 15301640278) (lf 103366241058964) (lf 103366241058964)) (node (lf 123709890977997) (lf 103364428267546) (lf 123709890977997) (lf 123709890977997)) (lf 3178809)) (node (node (lf 105014166282391) (lf 783713204634501150) (lf 105014166282391) (lf 105014166282391)) (node (lf 1597507) (lf 131948912230484) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 114361557975096) (lf 1908841) (lf 1908841)) (lf 3457383))) (node (node (node (lf 1384593) (lf 95666572345390) (lf 1384593) (lf 1384593)) (node (lf 1400875) (lf 113261375242286) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7305793435686459179020) (lf 112713566560397) (lf 112713566560397)) (lf 132507057660081)) (node (node (lf 14026940557) (lf 113258154016773) (lf 14026940557) (lf 14026940557)) (node (lf 131403384938639) (lf 7600977394952135344186) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 101165002326036) (lf 5839167571) (lf 5839167571)) (lf 3260685)) (node (node (lf 102815008776331) (lf 704540) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 15033368672) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523620431) (lf 990888685782564896) (lf 8523620431) (lf 8523620431)) (lf 3260741)) (node (node (lf 10625473221738958618640) (lf 125354929586206) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 8412634141899923931268) (lf 123153758814294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992018976014504) (lf 118760007204926) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3539315)))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 86869875015710) (lf 1351717) (lf 1351717)) (node (lf 7047028805) (lf 972858890016981012) (lf 7047028805) (lf 7047028805)) (node (lf 7584194661) (lf 1044956074325377112) (lf 7584194661) (lf 7584194661))) (node (node (lf 42333143965709) (lf 1089620) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055082509) (lf 102266661453876) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465167) (lf 84671925010446) (lf 5436465167) (lf 5436465167)) (lf 8389566549)) (node (node (lf 83572884127876) (lf 138547525812310) (lf 83572884127876) (lf 83572884127876)) (node (lf 132503030849709) (lf 13690912844) (lf 132503030849709) (lf 132503030849709)) (node (lf 12617969311018801217558) (lf 990879889018322966) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3195163)) (node (node (lf 10478020867438799962132) (lf 8053768220) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 33539064504349) (lf 927853681880711244) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287299617) (lf 101166076067876) (lf 53332287299617) (lf 53332287299617)) (lf 3473749))) (node (node (node (lf 1155205) (lf 918821194328277022) (lf 1155205) (lf 1155205)) (node (lf 10846892702916925472774) (lf 837764097147093036) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6107537483) (lf 81373255860236) (lf 6107537483) (lf 6107537483)) (lf 15906676909)) (node (node (lf 81605370723237347941498886) (lf 16107044871) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103915728511117) (lf 8855364995867386429492) (lf 103915728511117) (lf 103915728511117)) (node (lf 53331750412365) (lf 108861181181966) (lf 53331750412365) (lf 53331750412365)) (lf 1711436586065756220)) (node (node (lf 3825410071) (lf 8456699911) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286613) (lf 138552290541646) (lf 33538930286613) (lf 33538930286613)) (node (lf 123159866572952) (lf 7010483408616565243930) (lf 123159866572952) (lf 123159866572952)) (lf 3227943)) (node (node (lf 2080595991) (lf 8456552476) (lf 2080595991) (lf 2080595991)) (node (lf 1135011022429913260) (lf 113256543469646) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280612) (lf 103365904662576) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3277151))) (node (node (node (lf 598041) (lf 86870479323166) (lf 598041) (lf 598041)) (node (lf 7046832169) (lf 94566053740588) (lf 7046832169) (lf 7046832169)) (node (lf 44535388921869) (lf 7969786150348663422988) (lf 44535388921869) (lf 44535388921869)) (lf 16175194287)) (node (node (lf 2214731789) (lf 113258758045774) (lf 2214731789) (lf 2214731789)) (node (lf 34637904994319) (lf 1135006070600597556) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556937) (lf 990879888884105236) (lf 123709085556937) (lf 123709085556937)) (lf 3416479)) (node (node (lf 14563942553) (lf 11677319196) (lf 14563942553) (lf 14563942553)) (node (lf 12416508055) (lf 16912449622) (lf 12416508055) (lf 12416508055)) (node (lf 123160135155916) (lf 990900780007997466) (lf 123160135155916) (lf 123160135155916)) (lf 3309881)) (node (node (lf 105014032031887) (lf 8264952079822667284510) (lf 105014032031887) (lf 105014032031887)) (node (lf 13624729795) (lf 119855223881812) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 104466221613116) (lf 62129454243913) (lf 62129454243913)) (lf 3539307))) (node (node (node (lf 1646761) (lf 98964972683316) (lf 1646761) (lf 1646761)) (node (lf 3959808043) (lf 123156980039726) (lf 3959808043) (lf 3959808043)) (node (lf 130306960662733) (lf 108861046964236) (lf 130306960662733) (lf 130306960662733)) (lf 8892402629997261095088)) (node (node (lf 1204243) (lf 9060401236) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 8412643141396086767674) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 6107619411) (lf 104463537258516) (lf 6107619411) (lf 6107619411)) (lf 3244303)) (node (node (lf 120409073868939) (lf 835612) (lf 120409073868939) (lf 120409073868939)) (node (lf 1531963) (lf 131956697071716) (lf 1531963) (lf 1531963)) (node (lf 8523571287) (lf 101165807632416) (lf 8523571287) (lf 8523571287)) (lf 3211591)) (node (node (lf 123705863954585) (lf 138549069316126) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630279) (lf 138546921832534) (lf 1630279) (lf 1630279)) (node (lf 893003) (lf 8560181070686570725444) (lf 893003) (lf 893003)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 5771591685) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1008893186406088734) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512069) (lf 13959454800) (lf 13490512069) (lf 13490512069)) (lf 8389501029)) (node (node (lf 81000834017446539126980612) (lf 704519) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 112162266251316) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 131405666967751) (lf 87970459942926) (lf 131405666967751) (lf 131405666967751)) (lf 7852433461)) (node (node (lf 1237015) (lf 119855693742170) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 13691043916) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 101165136543766) (lf 53332287348809) (lf 53332287348809)) (lf 3473693)) (node (node (lf 18144022454295) (lf 119853613269020) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570860061) (lf 1080976068271849548) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 14765293604) (lf 123709622460577) (lf 123709622460577)) (lf 3178841))) (node (node (node (lf 122887) (lf 86870344777758) (lf 122887) (lf 122887)) (node (lf 11745435815) (lf 11543429164) (lf 11745435815) (lf 11745435815)) (node (lf 5302214667) (lf 7969669056758351577100) (lf 5302214667) (lf 5302214667)) (lf 1957999)) (node (node (lf 113811198713999) (lf 16912523388) (lf 113811198713999) (lf 113811198713999)) (node (lf 130304812884133) (lf 98964502904884) (lf 130304812884133) (lf 130304812884133)) (node (lf 62128917192781) (lf 14765113358) (lf 62128917192781) (lf 62128917192781)) (lf 139104127525053)) (node (node (lf 5972893717) (lf 927828389891653660) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 15033172052) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123159866572952) (lf 90170288537626) (lf 123159866572952) (lf 123159866572952)) (lf 3457325)) (node (node (lf 34636696838159) (lf 138546921832476) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705583) (lf 8265123242996786741326) (lf 69823216705583) (lf 69823216705583)) (node (lf 129757943210148) (lf 114361021104176) (lf 129757943210148) (lf 129757943210148)) (lf 3375461))) (node (node (node (lf 1253511) (lf 927836090164428844) (lf 1253511) (lf 1253511)) (node (lf 12416524455) (lf 94566456541228) (lf 12416524455) (lf 12416524455)) (node (lf 12248998395249496195084) (lf 7969822179145682452492) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 62129856716849)) (node (node (lf 5436088337) (lf 113258758062158) (lf 5436088337) (lf 5436088337)) (node (lf 97318524510351) (lf 12482953274) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353737) (lf 990882087907393556) (lf 132506252353737) (lf 132506252353737)) (lf 3178761)) (node (node (lf 32437673631771) (lf 1008905279020367900) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564839) (lf 14630568026) (lf 1564839) (lf 1564839)) (node (lf 138553499295948) (lf 118757591285786) (lf 138553499295948) (lf 138553499295948)) (lf 3473723)) (node (node (lf 855771900802187406) (lf 102265185058846) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 46734412161093) (lf 131949851967572) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642341) (lf 7969930291925018607676) (lf 66528037642341) (lf 66528037642341)) (lf 3441009))) (node (node (node (lf 2885787659) (lf 98964502642695) (lf 2885787659) (lf 2885787659)) (node (lf 11745468587) (lf 11677925422) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 118756651761676) (lf 121509793800333) (lf 121509793800333)) (lf 958563)) (node (node (lf 10134659219) (lf 8926462036) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 102262635135034) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 108861583835156) (lf 48933972254741) (lf 48933972254741)) (lf 3178773)) (node (node (lf 981886983952621706) (lf 1032220) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 94905178124558541550665754) (lf 16107044966) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523571231) (lf 7969849211738563002400) (lf 8523571231) (lf 8523571231)) (lf 3375437)) (node (node (lf 123156108132504) (lf 8855355976573503766558) (lf 123156108132504) (lf 123156108132504)) (node (lf 98531217785703672605851654) (lf 119855224127578) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 118760409858116) (lf 811083) (lf 811083)) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 2885984291) (lf 927828393113272350) (lf 2885984291) (lf 2885984291)) (node (lf 1646665) (lf 1080989263351119972) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 990906280519008326) (lf 1941707) (lf 1941707))) (node (node (lf 13624254603) (lf 102263507566650) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 927837186521940014) (lf 12550791339) (lf 12550791339)) (node (lf 8707854109071898132620) (lf 81373390077966) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 679987)) (node (node (lf 29139004465171) (lf 119855827861590) (lf 29139004465171) (lf 29139004465171)) (node (lf 62125695688721) (lf 981886981804605498) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308434414017740820) (lf 1044956069761974292) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3162391)) (node (node (lf 15944730714125) (lf 981897974504865820) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222637226) (lf 138554572243056) (lf 104466222637226) (lf 104466222637226)) (node (lf 12913153246644708950046) (lf 990906277968871456) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3211601))) (node (node (node (lf 1597587) (lf 8455946247) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 86869875294238) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 5682263784414951669772) (lf 14564270277) (lf 14564270277)) (lf 7315497005)) (node (node (lf 7527046280383705464964) (lf 14630838362) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390292621) (lf 12080578612) (lf 97318390292621) (lf 97318390292621)) (node (lf 1071971074416656582) (lf 101164599672846) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 1024123)) (node (node (lf 10256777031044682629126) (lf 123154228822112) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080961229026295952) (lf 13825130574) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 66526963769429) (lf 8560172038198548529174) (lf 66526963769429) (lf 66526963769429)) (lf 3277089)) (node (node (lf 34636831121431) (lf 123153758814236) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399665325) (lf 1080976069211586636) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709555343520) (lf 103365233573926) (lf 123709555343520) (lf 123709555343520)) (lf 3359067))) (node (node (node (lf 1237127) (lf 86870344908830) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 11543707692) (lf 3288670247) (lf 3288670247)) (node (lf 14698520779) (lf 6493974566855176880140) (lf 14698520779) (lf 14698520779)) (lf 8523735143)) (node (node (lf 7600842271574581174406) (lf 1106046) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8707709976289488486540) (lf 1008905281033994292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 82473304375316) (lf 123709085573325) (lf 123709085573325)) (lf 139104060407996)) (node (node (lf 10805780631) (lf 86869471903772) (lf 10805780631) (lf 10805780631)) (node (lf 103366442524836) (lf 1032276) (lf 103366442524836) (lf 103366442524836)) (node (lf 14765744282) (lf 101165404979226) (lf 14765744282) (lf 14765744282)) (lf 3309873)) (node (node (lf 88521357615247) (lf 95668115193886) (lf 88521357615247) (lf 88521357615247)) (node (lf 105015911243935) (lf 113258154213454) (lf 105015911243935) (lf 105015911243935)) (node (lf 13208364209916567371814) (lf 103366441533496) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 3539301))) (node (node (node (lf 1384581) (lf 95666437783598) (lf 1384581) (lf 1384581)) (node (lf 12416589993) (lf 102266258800686) (lf 12416589993) (lf 12416589993)) (node (lf 121510062301387) (lf 990895281510252556) (lf 121510062301387) (lf 121510062301387)) (lf 132507192074417)) (node (node (lf 14026940559) (lf 1080977169192976462) (lf 14026940559) (lf 14026940559)) (node (lf 131403519221903) (lf 12483231802) (lf 131403519221903) (lf 131403519221903)) (node (lf 8855446076609906966672) (lf 990888684977258516) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3326217)) (node (node (lf 85232590831888008332066826) (lf 13690830876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279119913) (lf 125359358771296) (lf 66524279119913) (lf 66524279119913)) (node (lf 6510272591) (lf 990883188224344096) (lf 6510272591) (lf 6510272591)) (lf 3178821)) (node (node (lf 53328528793629) (lf 10603905054) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 119854821228630) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388457) (lf 127555966140476) (lf 132506789388457) (lf 132506789388457)) (lf 3424627)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 981871586225864734) (lf 11476967587) (lf 11476967587)) (node (lf 7047028807) (lf 138546787582054) (lf 7047028807) (lf 7047028807)) (node (lf 1663147) (lf 118761215164496) (lf 1663147) (lf 1663147))) (node (node (lf 11476885643) (lf 13691297868) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 95665968037934) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 5903651735997144842254) (lf 5436465223) (lf 5436465223)) (lf 8121131093)) (node (node (lf 83418980732527781374738436) (lf 131950321729622) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124826914660876304) (lf 1135009369135480890) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 48934106488855) (lf 990876590483390486) (lf 48934106488855) (lf 48934106488855)) (lf 3293463)) (node (node (lf 33537319477269) (lf 119852807929884) (lf 33537319477269) (lf 33537319477269)) (node (lf 104466155389082) (lf 16912466044) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510288977) (lf 14765260832) (lf 6510288977) (lf 6510288977)) (lf 3375445))) (node (node (node (lf 172037) (lf 10603446277) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 8855247897879028072492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 7674512144379207122956) (lf 15638143177) (lf 15638143177)) (lf 16175177901)) (node (node (lf 43433863667727) (lf 1089638) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915728511141) (lf 918833288486420532) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071971074416623758) (lf 104463134605326) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2072701)) (node (node (lf 1253401) (lf 1135039056553410672) (lf 1253401) (lf 1253401)) (node (lf 3959840787) (lf 13825261646) (lf 3959840787) (lf 3959840787)) (node (lf 103972048106303450790821912) (lf 118757322850326) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3309861)) (node (node (lf 4228128799) (lf 125352782102556) (lf 4228128799) (lf 4228128799)) (node (lf 103916332548268) (lf 113258154065998) (lf 103916332548268) (lf 103916332548268)) (node (lf 59930430971941) (lf 127554489745446) (lf 59930430971941) (lf 59930430971941)) (lf 3490139))) (node (node (node (lf 204817) (lf 1134993976442454046) (lf 204817) (lf 204817)) (node (lf 3825541157) (lf 8043708252224643252268) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 6936768482219049484300) (lf 13893197963) (lf 13893197963)) (lf 8523735087)) (node (node (lf 2214731791) (lf 1008918475643289676) (lf 2214731791) (lf 2214731791)) (node (lf 26941189349415) (lf 98964503052340) (lf 26941189349415) (lf 26941189349415)) (node (lf 132506252353743) (lf 6493974571253223391252) (lf 132506252353743) (lf 132506252353743)) (lf 3195139)) (node (node (lf 12416393365) (lf 918828887084204060) (lf 12416393365) (lf 12416393365)) (node (lf 12819308711) (lf 835670) (lf 12819308711) (lf 12819308711)) (node (lf 139103322218715) (lf 7969849208440028119066) (lf 139103322218715) (lf 139103322218715)) (lf 3211577)) (node (node (lf 105014166282383) (lf 9297942726354516951070) (lf 105014166282383) (lf 105014166282383)) (node (lf 4765294659) (lf 8053768276) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 118759604551736) (lf 62129454243941) (lf 62129454243941)) (lf 3359083))) (node (node (node (lf 1646737) (lf 12080685108) (lf 1646737) (lf 1646737)) (node (lf 3154485291) (lf 11677630510) (lf 3154485291) (lf 3154485291)) (node (lf 121509793849485) (lf 7969876222341210996748) (lf 121509793849485) (lf 121509793849485)) (lf 132506789224625)) (node (node (lf 11879587985) (lf 113258624172110) (lf 11879587985) (lf 11879587985)) (node (lf 131404458745999) (lf 927843783457488954) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107603027) (lf 7969840197942238478356) (lf 6107603027) (lf 6107603027)) (lf 3326221)) (node (node (lf 120407194820747) (lf 14630469660) (lf 120407194820747) (lf 120407194820747)) (node (lf 12416622761) (lf 138553498501216) (lf 12416622761) (lf 12416622761)) (node (lf 6510207007) (lf 96767761055776) (lf 6510207007) (lf 6510207007)) (lf 3293509)) (node (node (lf 87046200935750735069642768) (lf 10604036126) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1026930679425286276) (lf 1135039055815114838) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108407095464) (lf 14765506622) (lf 128108407095464) (lf 128108407095464)) (lf 3252619)))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 55528894308389) (lf 8265123216608507674654) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973352521) (lf 120956211978260) (lf 5973352521) (lf 5973352521)) (node (lf 8389533805) (lf 14765719640) (lf 8389533805) (lf 8389533805))) (node (node (lf 42334217805837) (lf 1106004) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538393350157) (lf 7600896326860307644468) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302214727) (lf 7010483402019495477262) (lf 5302214727) (lf 5302214727)) (lf 8389566517)) (node (node (lf 810731505810817156) (lf 8926511190) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 132503030849705) (lf 119860458373196) (lf 132503030849705) (lf 132503030849705)) (node (lf 1777753) (lf 87970996813846) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 10478020867438799962124) (lf 138546787303452) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570860085) (lf 112155958083660) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961617) (lf 990895283120865316) (lf 123709890961617) (lf 123709890961617)) (lf 3490133))) (node (node (node (lf 1220741) (lf 927828393583034398) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996939) (lf 6493929530858903093260) (lf 5167996939) (lf 5167996939)) (lf 16980484301)) (node (node (lf 81605370723245044590043142) (lf 983045) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 130304812916909) (lf 927840487741177908) (lf 130304812916909) (lf 130304812916909)) (node (lf 62127843434573) (lf 990906276760911886) (lf 62127843434573) (lf 62127843434573)) (lf 1711436586065690684)) (node (node (lf 5972893719) (lf 138547525828732) (lf 5972893719) (lf 5972893719)) (node (lf 31339638464533) (lf 13825458254) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034163352) (lf 7969714100451206758426) (lf 15034163352) (lf 15034163352)) (lf 3309863)) (node (node (lf 34636696870927) (lf 131949449314332) (lf 34636696870927) (lf 34636696870927)) (node (lf 138551150149804) (lf 1080977167783477326) (lf 138551150149804) (lf 138551150149804)) (node (lf 107598678076771388835266596) (lf 104465416306736) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163))) (node (node (node (lf 598057) (lf 11543814188) (lf 598057) (lf 598057)) (node (lf 7046897705) (lf 94566053756972) (lf 7046897705) (lf 7046897705)) (node (lf 44535388872717) (lf 96766418878476) (lf 44535388872717) (lf 44535388872717)) (lf 16040714415)) (node (node (lf 3288473613) (lf 113255469662213) (lf 3288473613) (lf 3288473613)) (node (lf 34637770743847) (lf 112162668904506) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178579145) (lf 87970862596116) (lf 132505178579145) (lf 132505178579145)) (lf 3449251)) (node (node (lf 14564139161) (lf 1008901980485435420) (lf 14564139161) (lf 14564139161)) (node (lf 1515687) (lf 1032278) (lf 1515687) (lf 1515687)) (node (lf 138553499295962) (lf 990906277566218266) (lf 138553499295962) (lf 138553499295962)) (lf 3359035)) (node (node (lf 105014031999119) (lf 8855247890182446678046) (lf 105014031999119) (lf 105014031999119)) (node (lf 111063963566275) (lf 125352379449428) (lf 111063963566275) (lf 111063963566275)) (node (lf 62129454243881) (lf 107764756545596) (lf 62129454243881) (lf 62129454243881)) (lf 3285391))) (node (node (node (lf 7379454317793767374980) (lf 981883683739484212) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154468875) (lf 125356003328046) (lf 3154468875) (lf 3154468875)) (node (lf 121510062301325) (lf 114358605185036) (lf 121510062301325) (lf 121510062301325)) (lf 1085498367919390896)) (node (node (lf 1543675923) (lf 119855693643860) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 8855364999165921312826) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6107586627) (lf 107762072190996) (lf 6107586627) (lf 6107586627)) (lf 3260687)) (node (node (lf 837756402512576650) (lf 16107044892) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576115755) (lf 15301804132) (lf 34638576115755) (lf 34638576115755)) (node (lf 6107619359) (lf 7969840204539308245024) (lf 6107619359) (lf 6107619359)) (lf 3227975)) (node (node (lf 123705863954577) (lf 10604232734) (lf 123705863954577) (lf 123705863954577)) (node (lf 56630687899719) (lf 1008926171754922074) (lf 56630687899719) (lf 56630687899719)) (node (lf 892971) (lf 108864805060676) (lf 892971) (lf 892971)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 5771591687) (lf 1204363) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 8855464062964560855070) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399367) (lf 120960775381080) (lf 14027399367) (lf 14027399367)) (lf 7315693645)) (node (node (lf 81000834017453136398098436) (lf 1106006) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 90673421238059478307651596) (lf 113261777895476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858267791) (lf 90169483231246) (lf 114912858267791) (lf 114912858267791)) (lf 66527500640313)) (node (node (lf 10256524826167014998022) (lf 1080983766262743130) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 797232803100295312) (lf 131955086458956) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 66526963769431) (lf 990895282181341206) (lf 66526963769431) (lf 66526963769431)) (lf 3490077)) (node (node (lf 18144022454287) (lf 1135026961187029020) (lf 18144022454287) (lf 18144022454287)) (node (lf 33538661785629) (lf 112158239801420) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709823844560) (lf 127554355527716) (lf 123709823844560) (lf 123709823844560)) (lf 3211609))) (node (node (node (lf 188423) (lf 86870478995486) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 119858310889516) (lf 11745419427) (lf 11745419427)) (node (lf 6107521091) (lf 82472767504396) (lf 6107521091) (lf 6107521091)) (lf 7584211047)) (node (node (lf 113811198828687) (lf 16912539772) (lf 113811198828687) (lf 113811198828687)) (node (lf 130304812884109) (lf 1080962874132316212) (lf 130304812884109) (lf 130304812884109)) (node (lf 101553310987325458780586000) (lf 127552879132686) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16980476124)) (node (node (lf 3825475609) (lf 86867055984668) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447589) (lf 835668) (lf 103916265447589) (lf 103916265447589)) (node (lf 1794139) (lf 91269800181786) (lf 1794139) (lf 1794139)) (lf 3522861)) (node (node (lf 2080563215) (lf 94568603549726) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705567) (lf 8412697195586731589710) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062977070777794724) (lf 118759067680816) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3391845))) (node (node (node (lf 1384583) (lf 94566926172204) (lf 1384583) (lf 1384583)) (node (lf 15637749927) (lf 1080958477025542188) (lf 15637749927) (lf 15637749927)) (node (lf 12249124497688531386380) (lf 101164465455116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 62129454063665)) (node (node (lf 5436219409) (lf 981897977390645326) (lf 5436219409) (lf 5436219409)) (node (lf 105015240155303) (lf 119859250413626) (lf 105015240155303) (lf 105015240155303)) (node (lf 132506252353681) (lf 90169885884436) (lf 132506252353681) (lf 132506252353681)) (lf 3211529)) (node (node (lf 50029859676187) (lf 98964502642716) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564823) (lf 131956025983066) (lf 1564823) (lf 1564823)) (node (lf 6510305367) (lf 14765211674) (lf 6510305367) (lf 6510305367)) (lf 3506491)) (node (node (lf 855771900802154638) (lf 837756400565698590) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55530505183301) (lf 8456699988) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454227529) (lf 990906279847919676) (lf 62129454227529) (lf 62129454227529)) (lf 3457393))) (node (node (node (lf 1812062219) (lf 12483338298) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 138550143057966) (lf 11611234467) (lf 11611234467)) (node (lf 130306960629901) (lf 1044956069225103372) (lf 130306960629901) (lf 130306960629901)) (lf 958515)) (node (node (lf 10403094675) (lf 8926511188) (lf 10403094675) (lf 10403094675)) (node (lf 26941189365801) (lf 981886979388653626) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327403610133) (lf 990906277163565076) (lf 64327403610133) (lf 64327403610133)) (lf 3195157)) (node (node (lf 981886983751221386) (lf 1008918473160097820) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124558541550600218) (lf 983142) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8523538511) (lf 104464342564896) (lf 8523538511) (lf 8523538511)) (lf 3440973)) (node (node (lf 123156108132496) (lf 918821193455861790) (lf 123156108132496) (lf 123156108132496)) (node (lf 98531217821735768226848774) (lf 1135026961321525338) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811051) (lf 1044956072983199812) (lf 811051) (lf 811051)) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p25898 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118404982c9042a16da1bdc6ad06f50df6356837c87031ab41c046b18d4e1ac235bc6a70d6d150635585408b6b16a42da45b78b5216da36bc6270dad3c960228f249e2f18bc78b4ec3808a3b0a78ec4c91e393c663168f189d9b09f476642e384b60b8a051c0eb01453a4e1408e929cff195c73f4e5f84b2397a72bc0371cad044e01b81129e4f020c726424180920902201c04b080510060258400880b012c202422d807208b2718c5511c6102a601a80a8814b00d40524119806e046208ac0370229031602280c481930114064477f806e1dfa096c0470259031e02280c68183011406040c3808a030a053c035014d02ae01a80aa822f00dc08b411b806e046a115c039045508c601c8230845f00e411743ed80760fb21f5c03b07d50fc601d83f087df00ec1f743f380760fca715c6a71c553c160228f26852f18bc7824293852e0a4c62546cd8d9a003a046c0c1011602343084f2d9a7e35a40cf8ca09e57370c6df869f1b613ca632385c69e4f039c24d8f25811a030a791c04500920bd2790c62104320a6a78bc31d1e2d36a665782d31b513b8e6a1818318ad113e011844f1dc53c7e0aa8202988706040c68c429e3b194c22184ac9e37005c00c81789e33194c26486769e2f194c26986768eaf1a9c3ab4f1583fe1ef2722c6a71c893c4e349861d0d671a9c359473d8fc21cf2788cd9919e60cdc6e34f0f8aea228a786c6530ce53c2e32984cf095d1ad635386b49c4f09d47134f09854a1842783ccd71892061c69d4e6d8ca6133c33b4e458d662036736880c8eaf39143ab4f05806a00e418a827d05891cee3e087f70e753c0e30686768eb71d6c3444eef80b23bbc04f4f018ca6133c3384eff8caa0a1c1e182fa8f871f843e14efd8c8e1712370c7ef0dc20162767c4c11d9e016277dc9c7077a2772769c0591da6086a77cc7c10fee201277bc14900ed3bd63ce87078ff61c1a76cc1531db13bce0f78edf9dbe1c2a778c79f0dff1ff437f4eef9dba1b7a776c7470f6e1be2775c0f702412fb65f6855f0ac2158c5dd4bed9dd62f142b98bec9dd715d42bc8bb297c32ef42bf8be09dd32fac2b38bc29dcf15a42b68bb09dcb2dc45ac8575169539963a887428dd339943744ee3880612c226fc4df00ed29fe5c783bd14fd1f9e3fb87e70d111e863f787a09dc31c84378c7fb0de13b7e3f787249dbb1ff43744edb82aa3b6607780769daf03c403b49258f1e140a491c923124a01da76ac059043a3b4e39586de8dc7016437187a29d9f3b3c3704ed18f423b3e3f787888e5b1fbc396492b925224ac03b417d81ce01da0bdc17d003e05ea766c3150caa0bda3b0c7610eca1ec23cdc7f70f353b2e07980768d0f1ab40b086869d931d943b047cd8fc21f3273ac6031cea1d72406c80d1d053b1e27387fe9d8b03cc275807506513b0e07280c29d830fe42e24ebf84ce0dca75ec09707c6118275dc44309013ae621480768e271fec3894eb78e4e3ad637180588ea31fbc3a847558f6e1d52759c12900ed3ac632a86768fa31f443014eaf8c5e113474e48018a9e1b0a36ac6d510013ab625b86649d570a1c3084ea9817e12b2753c2811ce51e9e40787a69d4b0a2c0ba838c9cd7194c72e436d80b239ac1b6416d851605b4751c3c5071d14de1e283888a6714cc03985369d4302ec18f432584d20c7a190c32500da0c8274fc62f076d3a7632986109d37113c225802a9d331aa43588e790d971aa432386ca8b9716ac2e547cf88863a1a3d7c69515751aee34a86ba8db71b6c3e786028d731ae430187ff101e1f3a36cc6d90f5d1ea640187a89d2f02440b9845100551126224844500553a5601381789d270eac31c82c28f031f843c04e918aa638c2747c61b096e10cc04b845e9d1b198c745c80110061f6a744c1ff0fb13a1e31d8e5c9d0b1904741c6a90d953a066bf8cf5031a31aa73fc0bf050e0f1c17b4e7d850e0bda73dc6351cb939e6736880c8f971fdc3e54e7781d60c9a73ac7e10fa139ce1e283869ce31e9c407877c9cdf1e9c736c80f0ffd39ae3a986e38fae1b8a171c04905c60902734c03904b208341174e6781de080a051c035056a028a0f8c13901f204340f886ff1ccb1ff43914e6381aa07b2026c051009a01ec04c4e61806e053c03b4e5f841a08b272ec2810c210006004800109fa0f9272dc04904ba01da089c0ff0225396612983689caf03fc0a781129cab09f431d84470c21394e0a981f89ca3012c21180769c9f364432f8d889c9b0aec7244e4b8c760b0a724c03501451cae3fe872a9c8f054c10047738ff61dca722c6db0ffe1ae2343c3810d0e150236bc219073e1b5a721c6310d81390621680768eb71f9c3fb875a8eff03f408c46d787c61a6404b85a90b6e1f0436b873b0efe0a8430084609c7f01ac29a4e3d8f06180c36c87d29c77195c2584e3982d605bc01544e7901e1d5a270c4e100de139a150c627054138de11482c49c4716a434d86211c4538d63d384ef07c61b6c3c785009c67085417e829a9c6318dc3634e2f8d520efc0ae839904e20dfa716c44d0a8938ae34b862507421aca710c37d0cfe3882714c8110eb3200c3ac42a1812e0a82713c32b06f5389614383869c4708642db4e2186fe17dc3594e1f885217c270ec6f10ff61e120ffc80f101907f60fe806b03fd17ae0358071065117a62f480750bd5) (q (ReplayFast.packedGroup 6 0x7ea832c08101c23924052901b0182418e2218657209141863bd86fa891713f4241c0f7022111fe2458607090511be23f846f0c21417e144838ca0bb053408a42378b8608da82dc6350b79416601680d90da5415e0a980e31d7141560c6810ea0a703e40c0810ea0a30d0c08b44af8ef61c42254c4a9095d1bbe3b886eea09f11dc2754fcb80e23f2a005c11f001608d2826c1530405412e211840494af01bc1014a558c0a182c2434a5394aa149c28f8a5294ab295428c8a56a09318ec7d850478a2634ba822c1550a753b5601885d50b9e3b52821c0fd022941060748f1e9d1b185c746503f8c721b1a81ec46908f2184281dc24f006200fc09a8eb4a07309ac21785f2a06f1e2481ac70b024540ce07b810ea063165c29a502f8b7217ca816c10d000e0262815c0ff022940a62dc83eea04f11c41f5502581f2061c08750238106029211cc2390e531cc4394502180f202cc04d901f9dba1bca80ec10d1fb2048205ac07901693fe67fc86f48e2f03ec0b381210e161c5a80dc08101c2030a80cc1ff1d05405e35690150fa2205474150158d0a404e74190119c520dea807c0ed01494036226854aa01709841174e8d9d1a1ac2804c2630459401e0778e46a00b06940998ffb01f61bd438581209d7300ec75c5003882e165406e8ecea00316e41f94ddd8f221fca55dc6990d361a3455d4d779bba164c6bb4fff9df216ca7fec0fb023d3fee03f80b29ff31c2c08f4ff7848e08ea7fac5190a3e2d0a7f9c4f509da2f527f8cff115a61a745ef4ff18d1e1a4455e4fef8ec61c427bac6971ee91fb620e87ec9fdb1ee44094feb840a086a7f4c2e501ca0c7a7f3c3a312993f961d28fe38c4a1ada7f0c15102350e2e140838a94bf2f745d38ad1180e1b5c52f4fdf8a32042c27685029fbb03a40554fdb821a3f6637f87089faf020c0bc4fd581c202aa7e9c3a90d8218241c64fd184a23ad27e7c68b0d693f361d28f3b8d2a3cea7d6c61f1f593f2e03583269f930f0c143838e9f8f10d42304fc58216141a7e1c7a70e353f0631c83ab0d813efe31186b69f7b0efc5724fbb8c721b027dcc2190d3616d23efc3970fbd3ede34a86b49f6b09f41634fb384fa0bda7d8c27d0c213ebe0b183809f5b0f8c2db4fab84520d327d4ce9b0c213e9e31985ba9ec71a5c7b14fa58a3614027d1c2290b793e861d186970d692f6e345869517b53e7e37387fe9d6f3adc0f64f9d80ea01c429e4f9b8d163bba7ccc60f058d3e5e07484849f2b01ac2754f9382ba0df27c8c38302f50af615e86109f1f1bfc36e4f8d845218d42e04f8b8bea1ac27c4c32b07013e1e138837e9f0b13b428043338f261ee43f3850306661a927c1c61d1f031a4c3584f7f85020e1a7bec0851c911ff622387fc9ef715342d24f798e3e065a7bbc7650f113dd608583a30a0e1acc7b9c79710113dc61e884009edf1acc763837c9edb0f8c280845b0f021e527b5c15d1c4d3da62a98f329ecf06746924f65820204b27b1c3a30d653d8634a8eee9ebf0f943b880589ebb18c435f4f5b9d821a847acc78b0fe13d5e14382fa9eab0d941a34f538c6216ea7a8c08901813d3e36a87f28d7310cc35c4f4d89a2169a7a5c68d0ba21a8a7a4c7470dbd3d1e0a781169e8b02240644f439b22363434f8d749e8317443f7c61f0fdd3cfe11483469e7b39bc3594f3b8c4a1aca79cc3e31c013cde0918f358e0e1b4a799c6370d7d3cc604480c29e5316cc77ec5010f2e1f12777c6230d613bae31b85510d7d389e13a8e269db311342a785449c4f0e743598ec706fd388607380c6901f18dc360480381e207ea3fec54d0a891ae63538275073a1ae23fdc26104611fde3c987aa8feb1b7c3a3830e8fdf0f8c2d944a98c1612a23f6c3d108051fae28d86a08fd300b4777408d808a0232227c017089d1a1e21a868683e306040f847e58d4e38823f0c5ab1e511f7e3568e268faf00fc77547c98b563bf23dfc2671db1000620980008b9316ac2e4437f8d5a0dfa2d9c5a90b650436017810c8b8b16ac2e2421d8062087210fc031043d086e018821a87cf00cc1f343e580660f9204ec02d013902660168098813700b404d409f805a027a091c03f0245048601f8120824f00fc0934125807e049208fc03f023d04460178110816300f405840b5807a02d2059c03d016502de01e80b6846f010411b4239808208e211ac04104690fa601983e88477010411d410f805e043a1fec04307f90fee02183fa87ff010c1ff45c78b56171a3c8c8030f211eee40187be8dcf203c373478b901e1f223b6c7d70ed91bb63eb86ec8e8b1f5c3a246f78fae1bda3bcc7d70f151dde3eb87788da31fbc368476b8fde1daa39ac7ef0e691c2e3f7870a8e031fbc38047658fde1dda3a5c7650e951cfe3b2873e8f2f1eec3cb47838f761e0a38fc7bb0e3d1f463f087d08f831f843ef47b98fee1fd23c9c7f70f251ede3fb87c08ec71d8c3dc47718ec61dc23d2c7630f491e363b1878c8ef71d8c3bd47478f6e1d1a39bc7b70e6d1cbe3db872e8d9f1ff436747698ffa1da238ac7fd0e291b363fd86cc8f671fec3d947318ff61cc2344c7ed0d111f563f586888fa71fa434446e78fca1a22301c7d50c051b963e9860280b31b9c02c46df8dca016236ec6df00b11b4e36e8058801f1b4c00746d18da2003a367c6cf001d3cbe1f1861f0d32) (ReplayFast.packedGroup 6 0x1c9a048c2691c81023e048808f0c2147262299168a32703b48c951c787a2409a8e2c0e709c5470e3298443238318b430851bf8c4610d422d4ed7828e3b5a8dec62d08863c748ddc2dd2373039404651b78866116a8dace8b0cc946ce5dd8a15140e15cc50d4bbba3662eec2bd8beaa36716042bb8bc2a25705340fc50b3819e42ca17cd12b01f63fe2003c6f10e0e02cc003811e85e30be430682f0a36318c43634c858c121b1a057c3c1015e32128d3d1a7090146be1118212a35b201c3e185b6a357038c79851a9810639227adc51b1eb5469e31d8e4908fd451e20883cf091e451a819c13120651e8e75a87a30a6146963f684a8a3470fac8b483d3094d46861b59157023d431603890c4a33f18cc2de400d801a08728afc3cf22bd46761028234a07b40f4052519b8066104475a46e98dd2026a8ccc42100ed44c603f9130a32f06dc8985195883e127c200519388e602928c8c19b03f1463e75a918d8e4e07ba878c0ed21e1443e19b910ea31710bc8c250559d6a0b2e386811e85830b0430482ca87bb01e40c680531dba1bfc04d83dd20a946261988368a30f009c8145111830244428c2c1552239460e0128240a303071c832517f803e39228bece1d098145ee76f81f2a287055c8a15179830e45828bbc423080545d6074917388fa02928b8c15722df10bc29c516d81d202928b5c359069145a61e8841d07d5459e23984e2a2cb109c29a516381b2115c04d516180f6026a8afc40b07f53bce099819d1de604828aec26b00ed456e0aa915981c608028abc7550e1d45560668457092a40828a9c1c51ec9454603c80cd0165453e3148672a29b1084200514b81020384052514983a244828a3c51307f521561328e5090a721544298076a28b104425f514384d60dca8a0c42b0b3a14ea89fc0ff2219004e009801900ed0046008801700ed44f6205848f097d40b676e902ca2770f4c1f6513988fa0faa7afc043079e3d7a89bc1a913613d1e1a08f46a0a704e48294e578682395a042c085010e184281ac0f7206944d62dc83eca26712540d680b2a05310a481450af84b242ba898c491016544be16980b0a25b008c1f5512b83623fea894c1cb20c9449e1e785c307f944960ea8f50a24701e422b809c863b18bc18e512182963d9288fc0e11c91447601a80e900ed126e24d84a10c21129634586b289470eb481f42e78946129430842dd85ba0b9c308511b8a1e048288cc0f9066e043288bc029048140be214902e8dbf1b7c88ac75506d1444e0188137007e106c7e85111826603ec0ce8ef3023d3bc60878ef10a59443e1278368a21b054408a4e3f80de38fa10fc245040a087a001c7771d6a000c1fd4e4181e63902885c03308263ad2813c425204d442603f80b0a00b033c8025107808a016c17d8326a20b0cd409d810ca20704c407b811ea203038404080c0859300e401a82c8a1e71a7c87950ff81aa43f603d8098a1f7054429e50f9822a0d2252bc07314ad43de0a29042a1eb053410150f38ea60daa7bbc3cf1eed43c623b80a49da7081476950ef829e40aa816c6ff205943b600f8114a1d703941728326a1d3020406250e78e1a0482872c06d00d60dca5b9c5d316e5438e2cd86bea1c3053408d50df8e3e1d7a86ec5cf1709436e09b850d21b3048477a852c9eef142c7bb50d78b9e2dfa4d4c5d30bba26a286ac0cd1d69434e07f8118a1a31bc405846e98dd207ba867c4e70e913ca600f80a4936304cc09049ab936217444d540bb817612b24dbc61f07c63ca218ec31d0ced26ce21283ec86370c6c1358672935b26b44db85cf136543360a7811aa1971094076847309d50df6408875906f9413e076904e9e933d2418450c981da138a863c57f14092ece2c28bb297c32fb45f050c580da080a861c42d0cde03cc27450b1807e42c464646e38dc614b27bbc4170b1e123c1fd8f77097d4306302860905ed42fe19b90bd822e321a85dc3d107dd42e60a590b7884214e285ac44d095942ce39281f2a16301041b08ca0a15f083411550ad85120e1a855c5c104ca16ea854c63b0591429e0a88112a0d71a348354f9781e23e5a852c0e31ea1428e33686690c214286023804503c1426684c838ca13f111c2a68548a13b05c484dc38f2133183c2a5509781de3c7a84ac025045d1c6637b8718a12718ac33dc3a90d8119e633d86050cf1424631684d90ce13b062d58ec0a11f051c0964e6f9cde1502846c6b11e9e1a82845c3f50966129a7adc6430b56174c7ad478b8f161ffa844c8070f821982843c635058d42162ee86a0a10705c48065081889a129a834d0690b6941fe130831ea0fb05c429b507ba0d21a8283ccf590b890dee74185fb06f541de35187b90fb941d636d8738a0e71f443e94f4d83ee3d32838c7c30f591e0e2d9845b0f061f12837c26504613e0621483ec9eab09c41bd4ebb898e3aea531c6171f02298a534c81510261f0c3dc85b50d4608547aa4a638c2e298c35b86b1073a1a545344a638c2e298c1c886b69d4b111c7528489090203b4724505b869a0d1c0a7811494c7185c35b8fa1074a298c51586170c820a041c383b91d0620543e0905b0b9a198c17e8a7720db08a431a82c2a0b7416c1148a76a0b7416c53b47bb8f761f6a835c5dd0b6541a63dd87f28fc71cfc3f150678d2e0e5c3594fa38c6a3e8a0fdc0f10b3a))) (q (q (ReplayFast.packedGroup 6 0x21405452858ffe1e9c92c84ef100a1e4c4038781250a3f1a2ddc6290b75135624384d509114b261e2909ca58f05c484f52c585020eda938d27107014b0e0b08540a5831a5435384ed25314afe0b1815d13414af62d883e6a577106437052b98cae12b295bc1711d454ad62e683d90b7549262639248a56710cc3e852b19f460eca35cc6230ca21ae2957c161248d4ab611483b2a557183c162525b8c7e496a954c15b1f914a9e1068240a54b18fc2e985c68dd301ec06a81830dd14a8e07c810c9fb73f6c08f52a1805e00cc283529fa206145294ec5d30d454a6e31985bea53316ac3f3400f8e6e003a94bc44d0a914a3e2268ea8a4971a6430c924b0fdd196e1f186990b5210d430c87c30f021f443f7865b08b549b6223928f047e084c2a482f1067e49b2801c12902b13ace2199002817307740ed80b91d654a5628087970fa94a4e32486daa5231e9c92c47eb8d1e1faa916c68f24593e962768fa49bbb18041c047e38cae113430847dd87c641aa39fc5c107b21cfa3e3c16124b116d62ee85b48f6f07240fc47918cae129a39fc68f0b7a0d2c2e681051bb91a963f186648bf71a3c1b2833f0d4a17043f983d90f2214022dac61b0b6a1f1c3db873f0fba0a6c2fd86629bbb3774282528fa13e47e471c4fc3a4b23f0c0cc528d896e19823ddc6430bba18541f184b720d61eec33051eba3d64962945c25d05e14a262a085fd0fcd4a1e0b08a1aa50b061c28352838a36140a940c42707d5491e277843b0a8111b613e92470c7609f47c6822908d9491e31a8f8d248e49e293fc039006a0b0293ec52b246549de2e092770b7949ee011802702ed135626a83eea4f33e347d1927788520faa93ac4c724e7110c243524d87c64932938c6850fa149be1db8e24a4db07441b1526b874e48da872d0e51ca549a604b8627053d499e038806b063d499607580a6a4c7189c3e8526184ce0c7a64dcc9b037e3452645c1a9035a322a92fc281074e0e3292ec3a71efd3ab63218eaca4b7174c3314c0f8bba303a838c69907c641c492cc4ef24a9495e7e592269e5f1f0c3c08f2ea4ab10d42a05253a03e02d2928c0850149493e1d58ea6a49b18542ee906b24971eec3315071a0e216da924c4431d51491e1e98610a48b03ac05552438c0a49063058480a47f0f4c1f8523d8c6e3aea2d9c6990c2a177427783e3086a16cc8388540990b32141c6523b8c8a198a91cc225005548de1e18e24a42b483c90a83ea9d2b008c74a5235878e3892919c0590f1a12fa918c06f245f01cc0fc522d8a361a92673cd6d19ce06046a052119cbe0bcc17d8261242141e683c86a2a457052c09652298bd6489e07781f8a44b13bc2a05223858e452c7d95221808e01140ef50aba2d216ec21190aa9bbb3774350521f81e60ca290ec1710a8d486e5fe8bcb0ae62fca761c2f31d860bea90cd1d7071d42ae85585f10b75485e29c814b02ae0d8a90ad20f00ea10a411585bc9c3f16f470f85c0a42701c412e81150695484607283289eb71a3c7ad520f8b8242ac115520d862a39fa905c62d0ca6110c78e84a7223e42ec2424ea98cae3aa2904c287078e0e3a903c4430c5a3c7488f84868c0710d430187d11d921eb4343520598d2353487cc0830151402687c80ff069a40241a450f9a0b608b4038826321f1480e317867682930524096520181fa04b2109c285047e084a8ffc2fd0cf147f630e86930b6947ee2238548a3f311442a251f7888e3a1a8fac6530959417e8eb905ea3e709ac2f950a984fa18bc3084e6b8c5e1134735500b8c7642a480582c6a3af00840128178a0eb0c0c1379075053d41de83b86629fdb3fb474244df874209bc1818e2b1e421cfc40544dd89ba137a5e9ca090afa2f4a763d0671d8e1f7a7c9c32b072a3e4a7aac32b07263d5281ac13120693b562eb8ed4a16706ac85943dd82720f727afc4091ebd468609a91a0a20f017c88340038086000a801c1412005027e208809ea3ab105c8eb5197883647527c2c6951f090be60d882f89de703ec779501581a6465a2fcc5f9202907c601781f0a3cf04dc8f351e3881a478a76bc0471dad446609d9118a263034c898513381a644ca893c415224d446e09b911aa247034c891431b8c5e0c6a810c0cd204107ee0a681faa0af09ac82b448b826e122a11bc24b046d3f9e1d08fe6a3b3109c29c514184ca476289cc155228140be132902ea26b10a489a50ff884e44e27f5c2451fd541ae30a906aa1a3060c87f5051829e4142760c6491d8102d606680b48faf04c43eb474181a20c348688740a23f020488f51f1829a40aa858c03d216142ee20e90baa1d303848744f71883a3dc272fc0391cbd47be32b80bf05f511b6824846d05893bc609e8ef0a3db0eb436051eb8ec20e028f4c41701be1b4a377c0ed0155027e06c845707d21bbc04f51e78a1e03ec09151e58cae3d428f1c50b091e0fea8f0c5bb0459087612585b1040a08728efc653064d477624a81bf016d476e30384aca00310a480051d98b7208ba8ebc58f092a12fa8eac25723a7050c37051a981d646a28e8c0e51ea1387670e84bea39f183430784b0a39b03c410151cb81da11dc8115029833e442202ac2650b720154147822d005240a202acedd04ca16e402a8053080e40b404f833108a608bc01491348587181430682c29c830f4c1f547458e8a) (ReplayFast.packedGroup 6 0x31e60af9258983b195c7d84b698ca646f2570c01915c12d9e3478f2296b3185c3584ae180ba045a559c34d01fe416a54cc02502ed1b6e13a86da94cb177483d906a94230ea41c386090cf525fe35682710866498a4b1c68f1e81204e2e985c4815f02bc5a5857516e11cee264920a86ef0e64138861b24e107c61dc8e84815f07c45ac80af06ee2d2c77584ed0a363bf458c45fb9c523a12282c61506063ee439d8f2089c313b496743fd810645b20f8c37703e218e45ac80af0cb225c45b383fd0d5a1414552810b072a0cac5b88eeb12ba2c6453a827d0fc62cac27084b7183a258a282c4a3075a154497c41f183e20ff65ac837712e22d9c5708631169614cc28d867b154a042c5b885051a0a204c86983fd1f9229d20f8c37506ee2d9c0f883af1c8507c6520897106ee18c45ac8b4b0a6613b428d81f11dd617ec58c41f19c860dda057c1f116e202bc5ac467587823a0a057c97f06ee2dac57080af25aa39ac1e28a10815f0ddc31589710b5a1a3c5208675154a042c36b821916324b74223855113d6299454c8b2b0a92434c1c18eab14ea3d140574a998ca6132472a90bb090129962a88a410c4248dc7528a7507b20ff478a85b68ceb0ddc34783a90d8648dc5a5855114ea13b428d8b1907fa0f8c33a49a3865609c410c8381219e0cf24bfc6a90b520ddc5b589710c5625fc8f68aa502160cac4b1497f86ee25c43478a41073209c43108eeb16320f8c04b8b4b09da146c28087950f861e0439e87ef08c649a42e684b323fd255e10c839f19b1250e0ae8e2f21be06620f8c94306ee2dac4b88b5916ce18ac0f88ae107522a945a5810b16e21414409857f07fa2cac53a844d1d55141628d84ed0d1e1e4c3dc89570a0907c64b886ad03e225fc552473f865625720f8cb6b06ee07c42a88b190c5625c41d68b4b0a662904276851b0bf7025c63e85fb21f23f7439f8d5d1b1a0d140c08d0483e31ab44b881f112ff042c1958b690b56258e4928b4a92bb0ef43278275202507c61bb8b710c5625c455284a314822d2c29984ed0a36160c4ae8b19012e17ec63c873f21f23f741a28d5b1b1607c4681495d86ee2dc42518b4b240e15fc5954957a56a1faa1fec64f1d060ee41e083fc92a3023c0bb437d82ba0efc1be8e829287250c1bb49258d1e13b428d86e71249250e7218b668fcf02fc32b87d59d52183c17b475b8d5216ac32390728e67397c1b146db8ca210cc36d437786ee2dba2fec4ef0d1e0cac0b083950faa150430085fd0eb60e02333c0bf03bd10de76f812486ef1a3c7728377077210dc1e18b7114ea193c74188110daa199c5528fa112e1199e7778b19088e25c47e68f830d621ad45208b670c2e0e441408e7b1f4641b43338b6a8bf31834163443786ee1a3c5b8930b07722b844f5897107924bfc3f38a7486ef3b94985837707fb42744f54377a6162dc4772868f169613b428d930906ee0ff44b18a991f42042c98643fd8d1e0ef41fe8eef25fa4bfc4bf895112ba255c83386170bf226921fec51b09da1a3c40287930f361ee491687eb0afe095c281813b12860ff40858a6515660da405f844d0e9a38ec38383f5253d0ff64ae832b2582268a1bbcae126122d2c9858b710d1e0ddc97f897086ef0cc428d84ed0d4e1a3c40388050f9a1e4c3cd87b9245a1fac2bf825725421404281841502760da43a6874f0ee61c1c3b491030a2a1b2402183cf224e0ff498285ab25820f9c1bb832f065a188c36684370fa110f631782c48873191c2d583bd0f9a0ddc197832d0fa210f421c84970d9e3e2c3e48733049608d2986c8050f26140a985cb710b062d2a984c5331696146c6f65307a46e418c1db53058ba21f82981c62f058d4a4e2d59292a6032d645b8857d13d53e2e32385ca8f531ea436a8f8b24491f56195868f0bff1ec436c8ec9070217fc3ea52ff873a1ad297ec39b1e754bee1958f9f20cd3ebe2738fae93ab038c061494393aa042c4a1523fa47e152a33ac67510254be693c8f3f1f56009c1b88114a5ef025c62b52f58dde491433b52f38c561afa91cd27724714bc601c8037069948063268433202d05160a29200a5df02a487c828b1d451f767428f150fb94bb605f82f0a5d7342470b84fd1c014ba6074904c86f71aa41bd52dd888e05c42a88548982b434c60a52cd817e3c72863c64f1d05395626492cd25b92ece12c8240942328442c190c694232ecc5084bbd8c82185c72247e78c9e2032344c10b19ad17e632a8e5486f717e434487e71d92204c1bd45f98bfe17e250ec5d11e963d643f04a17942e28742c2857d177928765fb857b1789285e50e8a170af22812755c6551d554b9e6f18dd709fa33ca972c079019a0272854c6552151096e12d831ea37b46f478c52e39b1e34240c68c80a5c332ac0df8d20a58b4b141c752df870a1842903c4c9240d4b7631684c924e54b6e26492d9888612127edc0f702623f6a96bcf3502414b561d58f7ea5a738fc78f420182aa08027d8c6391f6146de21383f29c7b38f48db52d18c621702941c68f0fba177483d5277807600e42e05239a47249da77ec68f07c63bf43ee4f2389da4a0a74bcec3047e3a5a719c2870caa0c54791829707863f24179823f1d2e42a233ac7930a01003e00782348b7b18a433a8e330b794b3e28d87eb256a14023a5c74b10154b3688f84aaa597)) (q (ReplayFast.packedGroup 6 0x1d029e6c48d0ada285a9e5c0f103f14f2639b86f8a3a710348e953c781d244aa9e2c05d04053b9e2c6820297c33b9c5f05153828e454a80fd01f01311c6638c8166a78711dc2ae53c182a24efe215853aa77b11dc37750eda1da39229ddc14d23994ee6038902aa2b3072c8ac53b78a5a4cec298510f8276443a892c2e522494ed607493b382a61eda9d8c0e31ca54ebe0a99226a75b0aec88f50dd8ba24372745c6631d164da29d5c07103f14afe071912aa50f4afc943894aa7531c840f653a7a74e0e8c1ca8b0ea74f26f41cb8964a72b4e545c453a582a6399a8d6c61d0d2646b47c150cd868243329abcaeb26ae2e3a9d1c0111c91218614b8860a7431dcc1fd539f828e07e29cec1e712f9190e31f8643178d4e6e5b2939996ae15cc59b53978ae62d929caca810606292a9c9c55f16c9492e2e7924a97ab2f445d7cbaf0ae62f529c8c0e303f14e3e2cc81fc8a0b09bc282538d8c1218343394a238ba6288a4dac9b51376174c4dc538b81aa04e40c681eca4c303bc930453d8856137429e417d885605f29c4c09303314e1e2b1896ea70b29cc1818a3ea707363c2c98e10a703363c70b85951c214dfe1db8e72a58b4b141c451db8c0a476a9bec3b7246d467e2e6919ea6f7188c34585d321123bba9bcc4c70951382665c84991c114c8e3459322a6ef018402e8534a6eb31dc6ac81871a013a867548ea0a6e7108421584a6a6e33aa48088e3ca6df47e471c85468e970e8c7d0874b0679215601c8854a6d74dac5c48b510b0627c29b6c54d098e11fa9b5cae5213a0f145724ebb8c763aea44bc895112e01da8ccc0a5015618bc0425021892a40827c3c04b23310ace1cc809705660e647c34e458c9e391299bc625074a1aca352c6190c8a0c0c3529268a023107c2014f8985fa0bc21bdc4ed06f53a0e1ca81611f111d5e3ab838088c709d499b445d88c617d422e4e459c8a3a0c33f9010a63f38f498f91eea6d3185c35953678c3e1a4c35946e58b52187c21986e487af11441eb53658d3a042c19e5363a1a60e329b0c1ff1d093eae1d3925f1f5643bc79f4c01a676300428c8bf2a6bf00e401b834a9dd32fb4774521384b2484a944c4432511392e14083a71c954a362ee85d116f908e610282391fd53b4e0208ed28fb31f0c8fe46db8b521b6c3ec864325194d761ec84808db71ab436d535b841e0a329acc9f70af62cda240c62d09b2111c2a6848088cf119c3385343a6861fba9abc39d12f93dae1dd8f6aa6ab19c433980f309c54d4e6dc85b11b25096e07282e104b546ae0e391aa8adf15bc5e153518bba19141818e8c83cb079404a8196a69f17443e4534d90fe218c4068818a6972cd42bf8b549727133c5c94f738a363dca9a4c579164d4d1e2ba8f858afe2ca27b9c3e31ec23dcc7c253458aea29ca9a1cef91ec14d0659d933f8afa279233ac64f0ce94a362ee928ca67b194c2535115a22a1c3a99dc527015d47d622691f4a67318ec240533787760dfa148c60105214a1607590228fef0f8c30e8fc7250a1acc0c5819324b21fdc9984acf87c62b3a8dfcf83100a1e4c403878109de0f8c8df858f0a014cd614083a71ce54cce2f78678a66313bc1f18506a65f133c94750918b520e6c84888071e254cb62e78ec09bf3173c6fc532b8a3236fa994c4470a95203632783bd101a4b72993c04300823e2a7a7cf4f1ec14c96836862f062a08f43398677085a17ba991c6170ba64232990c617254a1e2c358531f87ea08cc7c5531d8ea60da298dc6430c8a2a2a98ccb610bba2d6a604c5d30b9e3022148c29108c14c5e2108402a62b03bc194515d885a4572989c44d1c794c4605f8ea91c76132c201530f850a1f8a3eac0bf0cae03c407787d49da70914769400b8e161cd400551df80f202c28dcc0e52372477c06353099b7e33a427e8db89b0336046c684fd19ad4c160a681129f1f04f407c8f8ea5ff17342df45b382b616ca145c0a921f20a2c1c652fda3fa3be47c152958c5a4a5297cc4350fa14b7634a92fea5b7105495e5219851248628fac4cf23e9475606991d4a3bb034c8ee501580fe40527d6c6991f594b3e31692da8fdf1a643f74fb98c423ee282bc04520ad29a63468a6886671a4419952b580da17ca518c395073228c2236c655062a11b2959c39507322aac5c792a1a0e6292a94fcaa320e628fa94ac4d90ced4a2626484a6a44701cc911527185be096a931c63124ed490603584e29c7b02fc71d4acf886638f252ecc0514ba3e8c567522380d61392905cb7b0bba2e2280ec0f720393ab630c8eaca40b025c90246c58c561b121f6c3d107d947fe2ae9296a3db190433051bd884a0faa7d4c6531f51436609b90d8a1bf08348a050cf8c464aca855c60b0911424635682710c361f42842c68d2109421e29c862d09b210bc2139241212141ee13e9222a0e718e48f64be98b062fa2836c27d0caa0c54179506b812e189c22f4f8f9f1e0442833c5d31d81416e18a90138c5639b27e6c16124a93ec60b092889ef315fc5a44f4599e6335c0c28191199a408c61a4f158a9a3c5217ac27d05e93d06303860b0ce50ace7bc875e85470a8c15986109e47062c6244f218a2e169a78ac4d90b493b962d483e325291d0e3a183089d570fd428a4ea58502421a270c68f09c139ee85584a89cab0e7c6adc26f060649a266cc281063d) (ReplayFast.packedGroup 6 0xa5c412885b0fb62d6440387c10cca12cc0328063006a00ec0338069088e153424286090c664adc4918571108920ae31686170c8221241818297104a216c3ed8b59100e1f0433284b3006a00ec42e8877088e153424288790c1215c495b882a90bb15d443a47db8c2e00d401d847f096619943ed86d51c5621ba424c62d0cb20a5c42d87df10ad209634a8693104a23e23efc84100c600d401c80670c760a0419382c4852f0a5c430888e852f1f7c42e829707724bc49af925d1091218640c886f0c5a210c42e83c1052e3d84403873d1caa20c43ef88570502226c95b8f0e90bb18b4430885d1d09218e9b087fe90c31a2c34a88fc9087210443147df9082218c316861710ce1f7c1de88608fbf1f7c421487382162d9a3efc8851ec21ffc27387df10cf18b430b92f1072221fc42fc3bd10bd210e316861711020ef442f8ec70722210a42dc85b0c5a185c4208867110a0ef442f8ec707224bc4439487185023a8a430cec710dd0b26164828110fd217e13a8e448c5b0a5c459862d10b51f7e43f87df10dd216e420934c8c5b18b4978935f074e21261c88365107b22e442b8f3b100a1ee4916889a8c5b22e4437883d1ec238ac42b862d05020b241c88fb6907b00e401d88050f72226c41e87eb0c524bfa41ec035007620f4456889b259e15d444788a3109239ac42b47df877a1f7a316c62d0c5e216a42ece7916b121261f18848909b190433148499c563be471148478c4e3af201bc21900ca018c01b803900ce01a444b88190216337a421d2f110e12106033806500c601a400a483d912215fc44d483b807e3cda41bcc831c06115c709483584324bf23c1c6170d6d17b60da8c888b7f0e7c0b089a2891304fc6754481817e473c8f7429780ca018c0338069112d00564208077052e23fc2408297106a210403b801511ee15d44794015802a17b2240c481052e210403b88d30afe23ca240c297108223fc03b42f78d3226da14bc835108201dc01a803b052e0bdc2df8489106e4b3c3c1883b11de24842b38481124d20ee01a803b259e15a42bf88df0902238241bc8d10ad215d42bf88cf119a4cbc4644489908201dc41a829705ee16fc00a848911a215d42bf88cd119217b620193128913210403b8835052e0bdc2df8015106e10043c185ed1076122441e857f11ca173c473483d9262173c4964489891223bc49689210ace0fe4493854d1c19122634c8035007615a42bf88df11c2239447384470a9a191c24486370c7623ac42e92fd1d1a0a5463f483b925615fc4714837906a210403b8015107516fe46585bf121e242c48b80150806243432385ed0b9e20dc41dc44326e120de2df890f122e00d401d878311b224142b68447121215349638489110e18dc31d891310be424424b8e0c8b7f245c01a803b259e1e0c46c89050ada120448442f7852e210403b82f7104a232a17bc84100ee0a5c41a88370afe20f401c803b0be20bdc2df8633119120de46888258c6649da14bc835108201dc00a8297104a20dc2269370906f20dc48b88d9121a20ec41e890e9077498c489864d096e4dec4884837802a10042298037106e23bc49683f9107a1394498883b096e33e427e85391c0920f63149276906f15fc448482585ee1e0c49089050afe237a3c1c7830aea15cc4774783907a245a17bc01526e2181c93b4297906a0f244208077002a100c4128297106e195c05f8e3d239e0bdc21882fd0f0615a42ba89191236247478586472496247a3c1c4a909662414485890d0ac60f8c30f86990f0624242e78f0b121d20de14b884100ee20d44128837120a20f62bc88d8852f210403b8835104a1aa400a8403262620dc46c890b121a10cc1f1861f107a0a5c42f884325261ef44b18910908709b413892b7110d20f6486890b11b2114c01d84e50bda243c25b8df8906f210403b8835104a15fc47183e311ca0054201803b106e142c29c88e90bde17446fd483787c600ec6fb4825802a100c01a803b122e24b449483e3106e248498988ef07f231b441d8861012e209241dc8ef08a600ec2728931096e37ca41bc6990c3e0f8c21a85730abe23bc49380bf0952133c25993df126120d64208077002638ec6fa8853106e195c226883b025a20f42b4884326da20d4426884507c6211441e80150076100c42384a7099e21242f68d26909b195c4268846909f3d3c3f5484da4c6213c00a86470806129c25984cf10924dec4264837906e15fc41e53ed86561a7431193ec9beb210403b93ef1185349e2e78df50a26349a9b6c03500764db29f7c58311354fb61cb8f6e9d33185c74c4e3b908201dc45188c30afa20c2420c841118d241e02480450c1e182c17d48419082224c2bf889e9073241c41f857f1071241e2c1858511b921060258049008a195c71d844d239e0bec1e488410b0615f44834841907e15d4420400d8b62003496d53e981ce4fa23a2c74503e50fb620e83eca7d705a490453e9883e127c27250d5805a00f486a53e795024f961df8a66a7c7034c8cd53e1854e3df29efc5cf0f054ca62ae93290aad1d3e3a78368a7b7013c02993db02414f761e783faa7b71c343bb83faa7b3102c75a53d7881e3ad2892c0e522494f5636e8edd22c3060c8b053d384d63ae2768c417097e3b4429653d1833e44c23a2c74506114f3e07d90d8a03b04c480e474180f2)))) (q (q (ReplayFast.packedGroup 6 0x3d3e076842522cd1126079866f085a1392214c20d05c6012421485b91cbe0a8c224913a829304040a44f3d81ee44da79dc6a725f53cde012801f05193cd62a785469e1f4a1c4ef4991932215d44cd4bf797ee4c0277cc5b920dd3bde61a86ef1a01197604b861b04e210d43e3816106ef1eb43d887810e7a3b2422f92690cba0dda12fc04904be01da71ac6991c6a4962009c58d0025203e40785549deb134426580769de7181c3028045009612c2774c6990d3a2b32772c5750af2261276fc3e30f5a1eac3c087931f8e064c47f4edb8a1a37ea76bcd431ab23b4e32f8d609d9702fc860403b873200ea5fbca1b0ae22fb62b5856517d5286e5078a1b0abe2852507c5690ac6283a5f0c5930b22383a488cbed1221004e9e685630ae2280a008c011002605fa488cbe112222fda01dc2710c4e00ea175c2eb1e0a18422dfc10b0b7d32161d48c849d8f194c85a473f872a1cfa75ec54302f13a6e13a83bd06fd1f2e2e78fb88a131f2c3dc92990b8a14243504e97831e312273cc39f0216025c7e146a584de1a92737c4ed0a360bda72dc03b0d0a47aa1bdc69d06560dea72ac0731f2939466968457187d3916132826b06952f5e9b88acb8792183c494823f23dd2aee55d8acb0d3a2f5a71dc33f045538e613f91ae9c47099c13182c0855703b415580852079383601680d71d69381601f91e7081a3cd2701c1f31dbe24726fdc1370a623bd43ef48d9950223646fcc57f14e1236646c8a6c9beb29cc6f9c57514e123666f98a6f14e2146c46c928307b223ac5354df394ea2a04483c56914e122be1438fc90786241c4574dd9834e0492693c495016d3436130834699f3107c24f91c499d710d47378eee99bf096495340bb89a602ea66ec42d09d5336e3f684aa99130c0c91d4c7f8d564be2639cd83030a3762615c02d006200cc0178cdd185611f466d474b8d2e1d2a636c42509c92db63138fc694cb07d40fb8076945b00c4019869b0b6d05f60d98135123a455c72c4035806a05f229ec0350a7926de01a8f86934700d49b74943806a3ea2498c0351c7102e601a80b8925b00d493644dd806a1372495c0351dad024601a80908f7f00d43df4929806a3a6a224c0350891249e01a8e5a852b00d4728402b806a00aa03bc03500ed08e614a8238924731a414a8d9892430e0c1d8491f806a10ac765491d826a047a3fbc6990fed246e34c91be91c7191447148c98086232236dc4170db50036128800c8b7f1a6c2df49198086474a48bc68b26a1244e0188ed29223163477442918bee0a42487c39d2565243634a8f6a921700f49f1490987824f92482c68f1f4908e6122823891ff1a6499848fd8d164c823d4c6950f5123e630f9070914703e4451486781ce219a47bc40927b923ce122919c91df033c81448eb8aa648f2474c6412635239e06691de8d03071c85244398d0210e2472c6991dc90dde356837691c7186c83a48e18732250a2dac68d0b69237e35390ce91b31a3453245fd8d5617f232dc6ab0cb5234e0198f5e91a3012488348cf806a10bc1348eda919b44cc2c98ee110e9232e15891a8919303749ec48c388ae211245ec1bf026203dc289887f21cd1b6e2c786da917322e46bf81c3193922e60d781ad195d220644083a5074628b2057cb6d015e2cf2459c69d1fbd22be01a81750c16113474b446382ba118a456cd31036232f2454c2dd2371002e06d81a705a2002c3a148a383124412005c2d1048e002a44dc34b076d225e205841718e5022e78280c7018613a4271808b0caa470244ac48d279a285c2b08a1a912300d48ae488f8a263bca443c02d27a9221662f8c830d3e31f2440cfe712b121fe37b8777016600241fd487984c60d0c84a905090ef104401980dd027e1b7243ac1ad03dd21be01680cd0da5219e24f80c290c301bc03685f090bb00d4048866f0bd5216e05f8657078e3d5a3d7c68b0d2e1eba42bc57f0b0a283a424d09f2295211606a9160908703c4895484181be1b8a41ed15702490a6e30d826f06060a6a418ccf3031a31a2415c023004e05fa412c41307c920660c79104901700c47e847df826e04822fac75f1d921b6440585410bea1ada3edc63905820b1c107822e8db704f428681bf276e3bd43eb467587aa45da319c035008e3bda316c1872231180e126849505a602d437a87352339137e34a8f3d2449119e6da8c570532364a164c6bf0c720eba14bc6150db5019e0df8d0c806b00d446140638216154c683403b8d56180a01cc653099e420201ac8b9059220543e0884100c6019c01a8327052e498c421864f007222cc45686150bba198c1818857007649fc749886f10fe0e4439f42c9852e210c33a90c710620ef443f889b0ad215d445488a300cb153c90e4037830e350a01ac035117a498c45688430c9e00dc43792f1075221fc1de90190fe222e49af83651e9622ba01bd263115a00dc01a8065117a18ac23382c910ad119e421806525e221bc195895d072a2062032c03500ca22f214bc03511790196032885707560e4443f886f0e7e210a034c46726a901961d68856807721040318067075a0c9c93f40359086216c3168659052e1f7c01a92f126be0e441b2883d112900d614b88250c5a190442483031d1a173441584df006a00ec48d8575121500ee01c803b253500d6424862d1056137c30b86410606) (q (ReplayFast.packedGroup 6 0x19541e5530183be0e0c0ec52ff8c46217a97ecae5077a29ea3a0c2d50e812a660108a98a5f73f74640475b84e21d6a94cd2991a2d4bc630b885ea36b185c8da8782992f06e464b4da99b520b4416a8ca0a53707040e18c8c837b33d463581871aa100de01b8ce883674a6c0de81b3036e32320decc95037a344294dccaf1a4a06c46a848cd80fe2332680cd0119d14a260c38ed690ff1f5c43f870ca497164c6de521ba5e24a6a100c0e904013f5e0808fd6942f1c1c86748958aca15c44d04013912a285c0098a0690eb033c43a4e8d8d163a32466c0dd1199122609c84888d27187434940bb8ca602ea693c0d31a4d37660998dd89913186c644486f807a21ba42bc57910ad120e09884829c0f03a470350cf8262433a661c139198547be32992889c77098c71d492d8a9a24b28d3c65526493e3e0178f8e81730f2405c488781aa221a8bbc63f26f5348e65e8d8f033e357a64dcc9b035e06a46914d199ad234640d28ca0a12347bc6f5456f942e004c2b74e459c8a01da776c97d1c9b24e4484c57d12dd0eee9f3890907762baa042c0851c9933f688f82ad0935269e1d6911e93371adc34a930c861303c427440b785aa034405b8eed061126264c4899b1316158c4c3499b8ac215b44d04989934e26242bc899a99ef33dc67e8cc70a2623da75dc48f1b753a2606c91769c9b492c7244d7987924302116c2bb1c9a01b41164cf199e23b944c3857f131d33c64cc89a10ae6262a5e0d21b178215e42ba8bb897832f042bf8be6909b3a14744884c99b7452c75d911e99ab181430482f2999725f44b783138aea25b2188c313062201da4c8c991134e42444cc4991a70e2642595cb2b19b633540c28cca99b72cac0c791a6965733c46bc81811a9512e625c8b2a94ab110c52a8cdb08fd49fe93f8d3b036a345a97cc0e71ea149fe0d1927e9e53363c64081831abd381e794905c996f32dc70352f1835a06a464652c79246278a704cce51add248e4918e08a5770ecc1d882bb0695170611185c0a567034c06f8ca2a557103c706529b9a2e06fc64e526585d602328efc42b23bd487686b81f89ca3035c06c8dbc906320c46bd4d299ca234a2783d265199d323e7838c8f243a3332164c2c907614a6661f818d198d4a4e0c8818f186932de24c8cb6a4ff06a468852779abe34240c38c80a4db0e641ce8a489917322c6bd5265a3ce06348e95245819e03546114d01831a315a243cd8918ee06346804445a48a34221f7c47f0c6e3d74243844507dd498e0c0818f1a99492e31d82ad0c213476098813b1a39170e2e18dc2a48b363c0c08d5ea47b061c0c48c68a47718ec163521d831a3112696cd331a36197c69645c39b42170c6dd51ef8cbe37c2855c60521552cae5958b18915b22b46af4f679ece34ec68b81b31afd479e62b8c830cbe31da7b3cf671aa2069c6884f6783423d9a8e9d1d319d1477e72a853aa3a7342c32f8d00a38b38446e0865f1c35393e7d489669ad70ad4922406780ce068c64a81a51a21355e9a98dc299ff355c67f81811b0d30ce6198d8e99cb33a40c08d42999f393c6b74c4f85c20d8a623cc47189e30b40c88ce4988f35ac6238193199d313e0c6818f189d074e0e99120814f020c0534f259e4a152a8e0c383076546fe4a6830312a9469e0c48d38988701d462150d780de01ac29c4f09885e17c4621c0710a710ade15b8f089867310c6658183186541a64ee839d13e93e661ca83a315d10db609f836c935b469c05249a98c0e3e622fcc6050bf1101632c89a913590af6210840485530aa415e4a778c2a1a34834908491b3236453b486590ca291a321c6410c85422630392aa981f04e475b4c098c2e422486b4c039812303c60150d78d2e4da25b9d0d716e62dda4e3c9c7060626fa25cc4b9097a2c428d7c07f2169435e2ee90d6a31b037401f8133233646328d4c51301f64f6a21bc4a90896100a0f6c133086e07b28d0c86f0de202d28cec13b027a373a244ccd1091145de38186ed22f1230e6a18c57118636e28b3c04900ed458607d91a0a2bb328c8988dbaa2af08b41a5513b808a038403b513784c2099c1a5513393e617744f64fff885e14ea745c6170d163a2a349cf130d263ffa432c30314f92166432830310b1446e09a8cc69a2704e46894b2b896e2caa883c47322694416025841d00ed436e07d81b521b5439e09c81eca03f407c8a850cf81ee048a689c13d0262344a85ac0b30de24ea2661c1330282330a319c36f0c6529d602193d6948329041818a74a14b039c0bf509581da13aa0bec0fb02f942462b4855f134142063eb8fd9206541d6210814b0a7541c63839102a0df0cd480e456f8aca15ba830c4912262418447b505181b21b4c37086f10dd6454425a809aa07b0ac49324da39b46091c6d8502984ae4aea257c50f223612bc1ff4fe7826244548814fdf812e3f1a647c183030230d245ec499117917b64b0893902c625ba033c067037217b2033c067191d3f46205848f11793f1609b82f89f53384464084571c013e9665184911b75248e24a848f1969119e12782531b250a4e2338293124500de01b8c5682ff1094275402b82fe0f5c0154f958d3a3f12448c15301e222427c3c27d0c6a184201ac04500693dae07d8417279e4cec6fd4cd1827a05040a18cd09ebf279c4fb857513d13d5e00f812b0181) (ReplayFast.packedGroup 6 0x25604a85752691025604a8b49012a3e12278c5752801129634186850bfe1502236c09516c90fde2ba8b28812b02549a58b8e865b0f8c37287971209025604a8add15b22baa04ac32d012a2d5c3fe839d07922c543118b390d2a1acc40387c3167219545938b530c9a2d3c2d5896312fe2d3451e862908da0c541d8907a865b1ff4196839d168e1a5459186230d6620143c987b907ed11063e18b8d166e2e0c4828b670b5619244b183d9021625fc5bd8aab1f1a292a1fbcb8d120a1fac7b983d90b9a16ec5bd432d8ffa15fc588839d1f7e20143dc8793164a2ccc7b9832d1659025604a8a7116ae0e741de83f7213e10e60ad8e2887ef0e7497f880d172d025604a83f6865b18a42704095812a0cb421c8b230a9a136478a859f03ea421a21cc43917be4f8c5ec443f86561e2a21cc6950d7216ac5c143f794da15fc540432d8ca20e741de895d203219fc3ff86b4812b2cdc1ce864f077a203442f90c72032188c40887ff0eb21f940ad8b90809f146c991400f87ee2d5c1fb8b5507ee02bc0279403094a2edc32385ab073a185c42f80951772236c46b8bb10872174c0b084ef09be3a2c47e8e41088210fc123832d065e003a04ac6470af202545f344398c2e191c5dc88db11ae1a2c2e993691d164c8c47e8807100a091c3e687c10f7217148f688412539013e0278b0115e22b8c58186430c2e1a2c2e9852b16b1013e5a8853f0336190c5a7804f0a11025630b868b0ba614ac9b4404f8b560e7430b885f0f06201c3ff87810f9a1f040ff93270d9614ac2e985d70baa22dc5e784391c8213c427987fd173e3a3c75688df012a09ec13c804f0da21d0a295c8070f821f342e2848f23d9142630b839d1772236c46b8bab0ba61aec7458587264623f440387b30a56091c3e091e923d912965f1857917690fde59783f7171d0f4e93c8f8d07a6152a1fbc0af165e2e24575839d07ee142447686170ae612945fe48ed8ae62fea284c509073a0fdc47688f1100e1e043e69067265a3b0460585cd1f46298474787fd175123c61ce92dd26d21a2c5ef48ed8b56185c7f886b3100e1f348338ad317be13b479d4509873a0fdc30b8c110d161acc40388050f021e4c3dc8bd90a361fac4828b67210a17341ec810b180a29747d38e8f17490fde30b86430d4e2f1c47888ed17961a2c2e98e8b0d66201c40287cd0f821ee428492a50b8a198494e86a1065609241fb80df0a47148c36f4e418d4e1a547cf86ba965f2cbc9004be59c82152a597cad91f6215fc1ce8b2f27e22cca5c8d09f17212ede5f28579176d500e57f94018af22bc29ffc57916914ac69588348a40315fc59a4ad98afe2b627d8c57f16613d2630c920094c70e7430b8e8510be204436a8a6288671ffc3d388050d4e13d47d840958c2e10cc25b8ead1d1e117c04a8f488f17042c49244a5a0ce1e2c25253fda59e1fb48f753fb82b64b129fcc3ab1ce538760698e1d1ff54fde1d4907c8a0b0e7c2824fb98bba3ee29facde30a1a348295bc281256d4fce19586910bff1ab42ff53ef89ea3f329a7cf13100e20143e687b90ba24fbc9a753f18d164da440388050f9a1ee43e445fb877a17ec74d48418286103442047c98ba61f249f7c50b0d413cee34b8f3aa7cf24c480653e5a652151a9f1c68b0b561ae266cc28719b13a5e0c98e96a407195418a9202a7bf33cc6bd81811a994f767718d6e96d70eac1c54311817e0c4235dc39d0c2e1aea520ca4116d512e625c8b6a8623195c1888fb29c53431c7148e9aa6e334046b74c4fa6e23792072ced7199e060c8f340c583be022407281d1189e03129edc4371d51468601e91a0a7b3181c30586709d63430475853d784ae3f9a848d0911b6d4a268e9928923cd4f566f78d311ba237040be8d5ea79b330c6898cd2a76f09241298da09f6f49140668c9c896b12e425a4a098f063edc50444b5966212d458f535f96e62dd49468b84a35b2e1c8d68b749c47098c1b1452784c608aa28cc5190a4d3626039806b09d1149e5cb8527173d35f65aa8add072e2a8269bce230582324e1a183728d271a4c5f08d888d272f846c645e18bce179403b43e18bc20f8434941b7992606dc6be4c99884a39020dbcc931a6e06dc64c51e580f601fc61151af9e0a19b433491baa32b129c8f284a8a29f1324329914f13650b6e10882db0519219e433802323293376079866f19b936262c78d88973304f408645198a3e14645cc4d4f9a7632740db8d7e833f067c8d74cada6be2d5c2b38b369927324c6a7819f1959324e0d081ab1925407e03c901ea753142c206853094d317745344ee19dc23fea2e0c6350b814dee1108346a6e3363c0c78d0895374e9c54d839d15a94dbe32b8f86a6db03b481152b580de4ad285ac0070e4141c606790b49feb41c43904c01a6aa02ba5b7c56927252a967fa8b390a4e2d4a524cc0117a2147c28c8bde91032dbc4b883a31549136e440897b14920e7c554439b873649b451983a515d10e6e4b0894d073625ea26bc4db09ae01da920c07324814d7e2b68569164d4d566c785911c2d46be06791aea6a32b7c2ba8aea9d3b18bc74e534d8c0e182c33b4087a23e02a4377808709594cc664382d319c54c869909332a65f0f241b1408b81ce022a992c65309614c86217842b0cf10c66022804b09510c5e18b831900ed4c6e2be89e2a61b))) (q (q (ReplayFast.packedGroup 6 0x23d436289a3079208fc83683ae8a93153c5d688d50caa268c1e48f5d050a08fc10991a70ff60bca21cc43917a22fcc5f585fd158510e65d793970871088e11183f796ae2cdc5a38b8d1eb62e0a111c2970446152414b822307ee17d65d58ab1177217f45d844d587321972196c575164d088e2a7832d04460ebc71891b10bea15fc59c86751629088e2a785f50cfa38c422386390a9e47e42bf85090446135233ec57f16722c5411186758f762d32196c54f065a0ebc71891b1164a2a7c51c8b110dae2cb2196c54f0cea18e42a78e31088e47e4196864309ab0aec26a467596662c9c592832d16222cb428d92828ccf058427a93f327dd19367ac929c8a13227c28446499126190c11289a28c87224c284c2131345088e44f8222865b224c111c9a30446084a14bc2970a120a5c1968f690c8510e621c8bc28c872d1c13a8b370ca2243c5918b6502c247ac321832b0c4e4a845554439979617f455b432d894a0a5e775854f052e0cb421c92f3152510e6196854f23f23d741f8843914de29ac700857f07c62a3221cca83150a3ce4544432d887209d42a786ad1eba2d1c59b8651171a2c8c5ab832d16f510e621c8391100110e61de854f0872151a2fdcb310afe2d4214bc8e9052e1924284939b0c9a17ec31b83bd20321e3c3f88bc116921fac27093188c9b2cec2fdc5fb07223a422fdc1610bf5192614b88e9094a243c3248a8b151e15cc548464984ea2c8c30c864396ca2d1c0b08e5a8baf28fc2eac5751479129625285498afe4ffa252c3f7164d0a5e775829711d22a042a7827523f21ab45c68b2316ae231c5a386191346129401080250c6248e45558119087e042c60b44a596462cdc5a38b7b096e0dee2d48ace852f23a414b8e31213e0e442eb815b077a38a214bc54f052e0dec2eb42978a9e0a5a1bdc37b094617540ad85490862129430d8619146d0dee1de827506f61cfc7a48a9c8beb15fc5a9437b953e2c9c1bd8b248baf37e453645d59d361d7439e85d50afe28f46ad8b148bab2c446ad8a388a1329cc536857314e10a5e1c88399236240fc51b8a39148e28ac14b8a42894b09d41de9016889f19f4252404f8952108c9ec400f809e003c574444b9af631a40c18d4c86233d1474b8830802b43dc647400f801e142432b80af249202fc166848d03360f2422584d10996113c05285d50ab611b465e8c8103ea454400a86f500be08f439a831125da36b447983b324da09846cc45d5a492134405f86570996113c05283c9089a4c4c988804b23f2166c33390f702520c441d9926d1061161e6408de503263422225c0af001e142492480bf1d524a3c254844b0ab64c5c2cf4509801e02bc284804f099e29fc5c78b8b17022e1c2e985868b133f2c048458796aa2e2c5a28587170d14260278437015e003c02785090b12167c2a68a7f201a07240e281c707fa12a43f68deb18d637b46928de90a1a115c5d04589815e003c02785090b4d161e7f687ea8a13161c2c48f7b0a111626621844d0ca647d401c9373262e445c2a581d5242d14268068c4321ae0c9c7849023227e14222c3c599252e47e40e38515a62e12a2284cf07170d13ce498854a88db0f2405f922103ba13cc0ef4437971e10ce5aa857516c50dfe33a8f0a812b1a2c5a88b4f0baa4da2027c09515d6003c027809516ae02bc1bf8437171a47bc1fa8ff303362d945a3851b086605841ce8fcf0f5220143cc87f30f26145491687eb27ae2d9a21bc39d171a1a2c59186230d661ffc3d393ef16c90dfe1ce848d033614fc01c87fd07ea2e343458b23168e188c276851b0d6620143c9879b16ce14542c48fef2205025600780af009e0254236837f033600e43fe83f515ae3bbc40287930f361ee456d8add09da2b9c916851b109e14245b34095809e0e7400780af099e194c32c848d0336025405f92cd07924a3c7548ecd0ab610dc1d980871952101c6338ddf22a2034c8be4095812a29c44068b38812b161c3fe934504ea0ef440680951675161e2eb85872689175e1ce819b00720fd42c385d71f7e20143c9879b0f7229f4537851b109e2d9c91684ed0a13142428a45d794d6161e1ce885f101a188c589452b8d161a821bcc2fd1d95013e1bc804f15c9142608593d6809f0de45718add15ce013c56d437f8d2a1a2c57e43798d4e003c057837906fe30345f88bdd170a16ac96e843f100a2b443c987b916ce48b43f5810506ca43741a58349255a301a1bfcb8d11e220143dc87930a562d5a1bcc379170a0dfc9248b510aea0e74353819b16822df458f8b5f09da146c96e85ab0c46213c989899b100a10fc2ed83f50f361ee428a8fe724590de61ce819b0c2e217c1bc868b26d22ef4403880507721f343c9879b0f72175c92485c5163a2d3c59f884f0b0e13b428d922d16ce178c989810b0a11175e53893f114f10de61ce861710be29f45a9839d24921e0c3ff81ff100e1f3440283c90b0e3a142268b4316fe2c8498f92c104fa0de41d99205148d175640387cd0b8b18fc2e992a50b8a08cc1fa84808b0f0e742ba854196c24fc45ae452b968e1fac9168b670b9a482c1b2810502164ac455545099fce3aaa279c82b02022f5a219c68b065610cc7d0437f94f64bf44068a63168102561ce84f502c217d41bf400f801e0254057446d95be15d456e409588da02549cc446d88da) (ReplayFast.packedGroup 6 0x2e249ca839f04250a5e2a78171252d09be137830325ed09de6fa8a8084df17545254095801e0254137427386320cb211ec2871cfe195c468832127d6216c11e823f243e09ca137c3c5213a10da109c0971826025c21a88e2812b02540578223001e084c13b84cf06320cb40078223015e19241e2925d213a37d42eb8625074a193c13782970aea3f8c58a8b4f100e16ac63f42978bae09bc31283a50ca6133c198829711422d844528b5d0ae62c5c345934f100e201404b8b5b0e7a1ee414f85bd06020bfc2e682d08537194c88f8f1d010d09de1e2925d04ee0f1492e909d0bae0e9416b8df3074a3f8c40387c10e7a15d45a98b51122e0a6c6ad8c89169a08548cf8b1485af0f1484e82970a822d7a109c0af001e088c04a8213099e0c6416b832d850e4fac05f885b047e476c4a142d7801e088c04a8213078a497484e8a4b171a2d94540862504de1a2c99b88070c922e0c59185ab0c9631fa168c68b0a561a8c290852284ef0a1c9f58e7f10b6195c11e823f11a217ac77a827392523aa2109c3c524ba0f145c48a4b171a185c1d286b7100e1f341098a810b8a2e0a109c3a50c2e1adc40387c10e7a245c6ad829b19122dec5918215233d025604a800f04260f1484e843284272e3c04ac0af0446123400782770426025426786530cfa0f142fa92c51e0239b40ad826905ae110c1394095815e003c11182130aea186c2e086b5100e1ffc3e687c103fe0f145a88b530c2e3a145a792a524b60b4404a8a7084270ccc14b83c5213a2d7c10983c5213a150213bc22304ee194c05784cf001e11b42fa8f011cda09a416b84430ce90b5e2568e5d1d4109de555832d100a1e4c5c68b5710e62d1a139c5110d2e3e842ba88070ffe22645a98a71169e227458a87cd03fe192c86385ab0c4633ac63f84f709f209dc13982d70d9e171c7c587750bb20fea288c57515410cce109867d099e0c6432986a70f5e0a5c32483c50bea4b249628aa314e62d745b08b171f9e05a43258807100a4d3c3e68b5b06660edc0438a3f012e156c63343338b560a044a18e390466172c288850b06662cea33ec3c7241a49ba33acb8d16ae2c8c34584f5078a4fec67546498ca63c749fe87cf223d190e2ba8b508c371a2c34b8ac08bf70e8c555432d9f422b44569868b16b1088e111832d273117d6304862f26fd0cb61118579065917061d18aa0865b0cb4111c00f08da003c9648f79044515ce7f28a3e8a130c5432a929488db4b245b2444f9fc63f3c7df8a4c852f4b245a44223a5922ca2109c391074641f4551400f815e003c1098223052d0a163159013050a3c021bbc0d924650a5e56e8ed926a10a1625b83248447084c00780af052e0ddc5ab862b202612dc7808269099e0a141119073089e2d1a1bbc29706ee2d5a1bfc27124d21ce43d384e70d0d0dde14b80af001e084c111890f06fe11b47b4837688db088c839844f8d5a2aac195810b089e2c8c2a986751719113e27a81610bfe1f1a1bbcb8914960ddc591437f852e2d1a1bbc61b04e205849f78435012e0dda14bc0af001e084c111837f052e133c31590131e0209a425b857508da0a1214bc37f015e003c10982230a120a5c7b4844e8a13088c14b846da0e62d4c2fe8aa0889f05845a88b15147a190401dc43500760e6422744418a1229ea1bfc0af001e084c59c82978aea088e76c8b651db2088c267862b20263c041348297096e0a1214bd01320e60c5414b42239db2088c5af4285863e02fc1bf8ea88447088c2208ed9050a2d92220c6370aa6131c47592751d22269c8d2428588823b6432c8b611692146c2768b171dfa2d6c3188285017e11b48718e7a850b3b642b9938516c22c5c5ae8a730c32174c14245b5a27e350a2b9d073044515261818a708a13236453e422384463b645a444f18dae2d6a111c4411db22d942768b6104462d72188d0d320460c4225bd0d71e99110676c8b3a87ef153c59d437ba5c6429c794429795461cfc5394285877a2132111caa30b561ab419586910fa61b9c3e687f10f91084e109800f015e0a1414b8afb161a2c1432e8222852f0a14109800f015e0a5ca0080af001e084c1428575052f0a5c580865d15fd0a5e2bf8af70cba2bca142c21315d6084c2788213001e0a147758ade850b02bc0078213050a15fc56e428595de2bc44418aed15f22bcc276851b0a9e47e477e89a315ea00840128631236248e408c83af152e170408592811a05088e2b98b068427003c057821304463da459b8bd516ca4abc3d687ab0f262d5c2208b2284471294109c223052e153c25192f306f60fdc49983c913463d7435f828504261814908437b8a9e4bcc2fd82230a920a5c2a784a3096e190432c85f516a6227c2848a3d13460f2410a820f044a48441cc861b169a18141bd85b50d8e0bf449645f5852e153c2bf84b78c922c9c5998643165a146c10a84398bba29da1bdc6ad162a28f45a684b704e20dea111c2230872088c33e93ff0be917fe1ca832b0d3a17fa33ec223268d19d628d8925182e3f8460f4549967215fc592422384460a5c356854f0cba2e142a48bdd17e22b447758f5d09da146c1958ba711ca301a2a4c65d0a922d4232ec54f25e515262bf85490a9e197455a86c51eba0ebc1e491a68cbb153c356832b1dd63d742768b1116662cb428d88e48a93153c2a4857f179a)) (q (ReplayFast.packedGroup 6 0x57c78749318afa27c2496c909133215dc4d049259f92274248bc57d17d123c687b811b0232434c035801f201a030c03348138c7e204a476c9ff13f62d9c4fc48d991b2174c4a248d7936a235a475c3b30736322a46ac8d51446289a474c44d25712396468896c91c7160c9b58abf17de2f345ce83bf27d9237e2c18b5491b72d6434a89e490e724f44a0857f129515262a48a3c909b27144e58873139106860d0884d192e34d2426c1a3035a3242353cc8f0d4e452c42648d9928e250449d893f109e252246bc9bb137a26644c1884f131923565918a2713ca28a44278a1491a315fc4b448b392720efc4b048a18b0a160c4c2489f93ce15fc4f1489d93ea22661d189d291070ef44b048658b062d3a42dc5830b0a2c9a0d2c133034921361dc81a08d07453c33c41a78266069a005c247001519be1b286828b1319bc2c44841819a407a232c4651931181e01e905080d3181c034483d826e38120d3c1a71c0512be20684ae9057187c76f47d38fa61b723fdc0e3039607e23f9d06912711fc61e08938834b06940f947eb84ca0d1a3f2c5690ada23723edc4fd02211f5619f82c48fa71cac3b4800c8f9315f459447bb857638ea3dac2d31a310e6605481f886ff0e641bf47b380c2016c27547a9856241fa3cdc01900ba04523ccc34717660d8a13bcc7d04ee34123a0c74106c51e2e530809717511d5e55285588e8b057c0ae8ade830735446bf818318d51d0e7ec84828e834a9c1a545598ab2363239fd35b06950c36129830d1cca0da239cc4710ab91b9641e8e588da30abc9d2834a85eb0f2c1ae82f4887f18ac21f867683574edc6d141a19a9e06ac0d08c948d9f271c4f846c7987e3444362c187198d1aee35e8e9e8d7309041b142838042005c00f828312851ade0b089e88d5b107c3504649803e04622fdd3df0c9217ec66b46a79afe33d40c08d508d4311dc864467d9ac2061c685444b8cfa112a2f5c5eb1c1d1a1e1258a748d0b390c3ed46378aa618dc93a46839a3a446a33fc58f1b9919f633e8f231a7519f60c28191188919d606e919a8ccf155c627464f85023df2284d11f2296142478c90e88c97472c32144338b1610cc3da4649a4c6062469d4643906218969498c490326335a311d2451f6e312230dc18d1a0917ee0c28ccc8beb163c2f5c65f1c3117666848d5f031237922ebc135107517162e28dbc8bab36a46db8da105b2328a2e5c09718a917166dd8ca31b7241846a145c18c123c0a2dec65323b619da2b9c40d082637da2accd5d030631f221fc0eb087e49422a0c70b0fbd14c608d811900d645fa291c2530e81147e06d874485f3125417c451980960f4449844b7998612da288c865170913e606984f7892a3fea278cd071c2a13f46ff44b9897232da264ccfb0302355225cc48f092a32ca25bcd13279a04dc6604489891233446b8813b027e334a25acd4918ca061c67744a5896a12e2237c4170a6111b614086390bf226a4308443f81d64f84237443799da351c0c38c5e88671bdc8a8439f80b64f12196d2671ccd0c0675a870d12390b5e28c809714a50a5e72a91cc84ef061c6ae42239ce2211a054c0a9195a088a137c2d716ad02a6054827704de0b5c0548b6f04ef0c0413b80a90b1a0a6c14b8533154a0cb42a89206865b0e7c2b48b15065a28f21cfca4b16460cb604b8c7c86334e145af4301863202a413782d7063202a4180826e86330a5c054858d04ee3bac2998aa5063215a458a8b51147a12f404b8e0f0dde31f218cd2c9086d0a5e0548277076e136c2c68533154a378a13bc27701520e7c054827708da09dc14b80a906323c6418a84330ad20cb455044338ca61f3a18cc2970152163478b82770c5e194c18c855905ae1294928851f1c2e3c7c1bd43198b1a113473591ff02b615a418c427784ee0a5c0548aab16ae493c5758395087e2c8c2199392887f2aac9278aeb072a2d5c5c6843f0cce2d9221fd24f15d61ab45ab80a9171a147c555858d0a662d1c806843f02163052219c4c90b1a3abc7638533149240340e393fd055a35da14bc29708660e7c05444a58aea2d8214bc2971dd610cc05492b70ad2163429983b1154a35f46f14433815209bc14b8eeb04ed0a5e0548433073e10cc054829708db15a4550844d183a420c1964297815216348418433052e47fa219c433015210de2c68a490a662e345558b5715d62d1c3568c21087d10ce14093f9256e2d9433a8b8e873f15a416b43339f322a541ce8aa8865b2b7439f8a7086332d545508b1515ba35f434b86230656217c3ab8a7104e242a451e43018ad202a216bc56316910a5e05482970ad22a8214bc3b102b616347cc856915ba2d5458a8b5106561a5c31184bd10be3dbc6f0829714e20ee472a87d504050a7e022804b26490a5e6bd85910b26378c6f08fe126da20c213bcaab01522e3c5ab8fa1100a1e4c4598b4684e717ec5c7426fa7262d5a134c095001e02bc03280a9094a4e6a11ecb17147e2a8c2788b3a84270c0c537416da0464db486b85a68153025400780a9078a2842054c0af001e025405484cf0c56194c8098671096e09a47e08273063d02a614b8fc104de0f140b680a9047a084a137c6370aa6131c47592730fda447c9bc4213853e09dc19082130c8609bc168c57516290a7e1908b5f147e2c5c9c292f684271aac5558b231496) (ReplayFast.packedGroup 6 0x5748398aa302160e547c9875f0e3e066404981830b0a0f2c82d8b28836f153c2a9843f16ca18ac22f8b3b15be28fc33283bf02ba05ec32c8e2f012e189c13882b30eba23840db87810e7a00bc27e88a524d20a84230845d049a3aca21fc5530a9e10fc23189e513ba278483987c702c213bc325446382f62784315845f13ca27744df8161012e00ec7e1863d020a4b2c647443f8afa10fa22fc3910d8106de620914b25ea4c340db443f8aa62c8c21f9073168e13bc0af9259155617fc575443f8aa62c8c5a3815f0a9e05ec92c843f0722243c4158e43161510fe0af92590f623b243d68781086a292c04b86271fbe3f0c22f84fd096631042318655087d0466015823d0a9e16cc726802b047a16cc2a785530bfa192408c8b168ccb16145c985a68233153c4f485b30a9e3f04849862b0cca042c2c285a7099e293c04b86d702322efa332d0931545192611e802b0b6615f42bc85a7099e278a2fec02b0a9e4d022d9c54f0aa625f47e0909313ee2d1c5b28b231556292c0af8e78847b00ac11e85b30bfa192401545fd8b66154c2a785fd13ba27a44f889e513c2058426a87c709de26fc839864b8bfe274a2fec54f0afa2b7c5af83bf1d0a20443ac8e2f1f264a7a2d9c97d0a9e154c5918b4717122d945c68aeb09aa292c83985fd155508f611e802b0b6619262a78e4c8b6725f411ec02b047a153c2a98b23162e154c270451f8752417c2d944e18afa278211ec02b0a3e153c2a9864907560ea435e89e9147e2cec551823d012e042c2d381198aa6153c2708665004a475c08c864a8ccb483c90a87451d2a192e61481a3184d192682f8e431f8216cc11e451f8a3e18ce2be86258aea279a2d9ce430c65147e015854f16ca154c2a785a7096613845a38625144e289428f839107520eac4ed89c30216025c3528ef721a6249228fce430a3e16cc5104625896610d40af92590f5a1e0431283ab0c9518960af92590f561e4c3d6843520be390c312864902be49643d587931c8618943d68781086a112c8048a4b108e2b32325d06b1495192631c828120e63cbc5664633a0123f4a312c10b11fe2dea28fc44b0bf61bbc87890730c9113867e086ee889f192c2fd402b889e00ac4bd444f889e163404a444f889e00ac46f89f489a33d4490d444f80562e3a1d2d27b08a100ae2d3802b09b2133c2c683a5012a23944cc898d1376260c7b98f61135e201431487930f7213821e9c9990b02262a1d2c5a70056133c179c2f30623227c4fb42f390b6219a177c857129107fe71082ef05d500ae4fd85a70b1a00ac2a684c703fe263c4d0857f130d07fe04a899d16c900ae2d384b3005625dc4b3897922ee25d20a4c58312d900ae2c680950f1600ac44f89fb0b1a025401589e9029240320b9c86311b505262d384b313f6163404a878b005627a422684d1239605243d7889921a60c444e483b1076e2484403880506ea0e1474087c10f264dac3648617236a198417e913326de18d497c89f3109a0b1466f8da88293132c2c6809509660524321862513e228243ff81ff100e1f0425986170c8246d43308e8505fa173489983b91f461b3c1d9865702e60a1c179836106ae484c0ac8ef48293025481580710be227c4815812f012a185c32088db100e201440487c10f261c7c330866504aa44cc7d186cf074a0b340ad8105032a066447680970a3d00ae2c680950b4e258c3c5858d012a27ec2d384d1134600ac47881490bf61a9c1c883b107721ad41ba87ff26c24daa0a4c8f10966056c8e583110c4a0ec41db892111c61ad41c288b90c2e1904403849b0f8218d45b986608057169c26884cb005649fc87b8633140500ae8e5844f0b0600ac0a48f6506be01c474085f1035e3d0c5a9402b8c8611344fe838323820f4c015444f82b6041487b80ff243602247a88177246e49ac1c8844f0ffe20240ff871f032a1b2c4324963a446258a501cc8f0bf60d2c15d86ee930b4be490d478b8b1a02544fb85a70f16488c2c6809512c7280c93f90f71425219e5ab8581166d1e2e2c6809513ee169c26884cb0b1a02544fd8b65201a11348e5878b24f60fac015810102ee02241af88b880572a6490d88670112128401580ff0c8627f41d883b305520d4c1a5478b82e61e2c87b812d0292190c038838311723a0443381af1b1a36142f8850b1e862fca3c5c15b24363d4491b83c30722261440288090f261c7c4fe810511e206644b1925d0f1527f64fe9298942704b4647801f201d280e4ff8f65243527fe0738f3093fb070474049fb93fa169c4fd84c71dca25f24fec9fd0b4e27ec263858d012a15e498d49fd8b4e27ec263858d012a4d624fdc53f0ab527e64a98e2b12bd1ad635a878317b527469c492d8933b268c4f4494782be276a46cc8d9128d25164a2857d1339272e304860d0ce127265ac8eef13f900ee0b0803a938f025c5b643d387a649ec4dad27907e10f4e1e9923e88a311442a549a38b062d223a2c1190236009c3a2495d9dfe48dc1ab889a922f245c4ae4791889a1e423a2c07307d51ade3a286b713b91f663ec8814930b3f3c7df8ba892ff38cc9be46cb835e1b2a1d2c9bf074a27d2231ca8108c62baa1e0c3c114f9258e5a38b6716ad25765fa857717fd252e5098575143125265d88583140525060a783431d7d24fe991850b1025193632688129277))))) (q (q (q (ReplayFast.packedGroup 6 0x16348bd87d6801b00242598f20801316343d48dbd0012350c07d8dc10b3236fc0da850d082e43643ef87090e1a3b7438a86f7001a33a4984848f18ae45d423e808122d24572247c0fb1ca201ec0c390fd02ca4074147839306ea0cc41d78db4801b37042cc8dbf0a1a00246a180fb036a1f7c38686f70b1a1ea46de814d0f36003462b8e51091e038c27b8ca2891f105c09b803f0a1a1f7c383905904861c343bc8dfb0a12115c6dc91051d7236ec6e1848f0bb612ba284c243227a130c6dd85e3052a370a006cdc10b3236fc2c680091a8603ec28687a91b7a105c0da814d0236417400f87df0e1a1de438487690e1e1cbc6fd80e922da45d487684531b723e3414791d5194614242f48dc31e5600341a18d9287ab008c1ea89ac8f1736ec3c2d1691b711a9e8f88ce8801337048f88ce9001236e43d48dbd0b1a16646df850d082e1a9c65192b3037e22f43eb8dbb0e1a45a43bc845323a91a9e8f88ce91b7a038c0e391810d0246ac62b8657091a39443538453245e468a353c4170a1a03dc0989037097d00261ec91f100124c242cc8dc0801347c467481310f5236f43c5858d0f6200248c08c571ca237042cc86a71b7d00263d48dbd0f621e2c208858d19464acc25f87890f0a1dac37883e5001206fc05947b1891a46ac24a8ca28f17114c22b878a8f53166c6e0478b87fa315a3afd14b19451d6e06e80cf1b7a00d46514759a27e33a21cbc39712c11d0e87b8d1a811302240d48d1a8113066c0d681a3035e328c6a18db721ee1d0c0808351011233a46d8817707060d246da833512b11d0e87b90651a011cf609981391a36051467440ed81da11cc8cc46efa2023c148548fd48d9701cc364cdc1050743c49de904f0d4218bc14146b582a603a467486b51a8603e46e092e90b1a166c2cc81f91b7a36fc0cd80a9027a105c19886c90222436c37e8d1b0de2072c65192b309ed1b26984917308fa008c4da80aa8d6b37048c08ca301d2472c6de84952566020c8ba83fd08a633a49748e530b1a16640e28dbf2612346c09e86a78a1a3b422b7c26b0529013e266804e802715bc00946a58a661a4a332cc490b2231f2325c0a912b1181e32a84dd062e19da2bbcb150aee2802300c54b054117fe2ff897a81d703ac3d445ff872e25622fec88312ca0ef61de897c8b97025415045b3815216340078fd30129168603c803d01aa00b4303918e8a5700ac2d144d18e861f5a243c4b1214a129a21fc3a9015105b60b6809487ef1a2c5de43a594d23a12188c02b0b410af60e4925e834305341a4417385a608d49e488e682db02a4642800e81cb1a2c8464021804200ac0608c4321ae15342cb851701ca0c9c0d089f7057a0dd49b58173227e05b449c89f311b64dc424388050cbe1ee42954173a1360ee40b942bd93e23bec0b941a1a1ae118c89085fd06be426a072c0210056030486b854d0b2e1abc0d0831106ea3f241e1936b02da236407282bd1e624b1a072cc4311d21e4421085f1242e0b840724311874a0fdc18841a18d5e0084060843f0a9a00ac2cb85170b0606841ba8fc907864dac89f912102da27f44ca9323132510fe2a6802b0b2e172c0d08fc9078644fc890816d13fa235a0d0d0d7074a0684890921b1e620fde98b87908343435c93f90b924561e4400f80c306be0682063d28712ca24ec58340c187ee3d7a010c02b0b2e1abc86b85ff087e15342d9860109a2008484c816d1ea2190c7638872804316cc86b86af0042031c4f182bd1245008662190d70ca647d401c8e6b0182023485b83b7004218a41b8915689a31abc2cb85ff087e180426890d708c518062d98c4321ae195490188af078648dc7e4828725be05d431493210c023cc47618e5f12b9180632a91f526e60b8490b45ff8b2e1964357858d087e15342d984d1074a4a042ff86010fe637846bd8cf31a42375c06e910308221c343bc87770982451c2468649a29a376a300c597087e134486b84630b2e10fc26883a521ae1abc90188eb24fe150c7989317267917fe2d98c4321ae1abc1d983b10c5e480c93c83cb26421d048dc81571d8e42dc23192c6887f1abc21f45fd87963d9c0d08f572455172e46a8a2489a3052c7b284d08b67054481584d1a2de4f642a5446389a249fa230c0bf27b50fde1fb89a316c9117e6bf81a91a490396072913f1e0d11761288d98887f156c5b482a087ef15f4177c57716ad0b46468897c854346cc17791b310ae4c6a14ec6290bc219c211ed20321523c14766418386561d6a08cc1630d2a0cac1cb86b309be1ffc3008fae8057060c015854f12de0464015823d0b1a02a4849800e847b060c015854f12de060c08c802b0aa6153c0db80a9078a0ea496a92ef1c4a2cec1908b1716c228fc18c8b490a36172a0c1c1830056153c66541b78b1a003a0c1c1830056154c1688b22830704642c6800f005604640c180a90752424c0db853683e33a148638a7a836f02a41d4815b1566496410a86d911f2205c0db822924ba2dd40f88b7a836f02a41d4923502b649643d587930f7206dc3d6873d156608547398a3d16a209b431380970a920a720dbc1b7245a2d9c1b28105069106de2ba8b8c83072d1c0aec57516710466015854f047a04640ae896f005608f408c815d127215f44be415d887e05742a789e882bb10fc2a7817b16ca06dc56f83f7077e) (q (ReplayFast.packedGroup 6 0x40ac6748d01181d02ae06a802d1b76010c2058ebb0b2648ca053c4531b76010c006824308ee11f46de8db9082200cc0a08d6f027e037405380ab0da6364c2468fa50e62099412c90e91b42170c166823a828336ec1e7800d0336116468d81351d7602ac95981c72352350a053cdbb079e00cc2088043001a090c038806d00ea04fc06e88770da61da439892db1b86097c6d08205015612347d290e9059a029a055c043082200cc12186d30ee6234c03880750012457c91985352655029e1218234801b01c403680751b62249c131826b1b42364c6e182050b1635bc2ed8415001a36f40538dbb0156114c6e0847d1b72355c1e783e70ede1d9c39b8773046e449c166848d21d23e92055cdbd04d610541318d9300da01d403889271b42090c03690231a8602ac09981390866346a055c0dd0062010436986f127a21d7a053cdb10b1635bc0068dbd01ba09ac2ed841504c6364c018806d00ea01c44938da10082090c05386dd0e5605048b48dc31b2636e410e828f015505066d8826304d6176c6e08dc3028211f49a941419b6209ac2ed841504c6364c018806d00ea01c44938da10082162c6b7800d1b7a037412180a70dba1cac0cd821f066202a42c9918e814f002409981410d0500362ed8075001200343508dc0801b36c42ed80ed00ea00240cd858b1ade00348278dc0801b1234131826b1b7210546c9803100da01d403889271b4201046e1824300123c64329831b014e00347ea8d4319463fec37a87650dc2449c09981411b761a0e68d90751b7d03b60048f4f2196194c07644159b86002420c8415081e36f46dc8dbb1e9e432c1e886828bb736c42c585db0c33315c6b78d0127ba064472b8db48bb736c42c58d6f18ae03541318d93006201b403a8071124e3684020826b1b86090c0cd85db0b6a36fa2edc141083616448c745b580ea01c400485348b1700248624515a1f633a201bc0090d9200da284cce9080e10ac212841f1b7e36e49848dbb027a0f3c24c850b07f61dd437f810f0fb613fe19880a888b3002427d8ca3028e13dc101848f19d207146a180f90336002407480f118ae00dc6de8459204214fc6e084530aa913ee0a3915889ef00240fe448f81fa4172237c0cf1dc221d222cc19b0396328c959807f092a115638c80b2886743dc6744009801237020c1c25714e9003606a80cf18ae3f546514009801a36fc2cc85971b7a002468d90f719d2060c65191491c1216346b780dd011204e40f787231dba1154393877908b202040708433091a33c222cc0091a3600346df85990b2e36f487b8ce90306328c8a48e090b1a35bc06e8089027207bc3918edd0296476446144558b2e36f42cc8d6f08a221242a69281118510ce8a5917308a645146dc41839ade04e40048d1b029616340618d431eca074c0c183ff801e025450880a88307002468d81d31b6e052c7b28d6f0112163443a87210de2332c4be8d2702e2220a061c13903022332006c0091a36011c28b802b0b3600342858dbb21ee002468d91531a8636f420b81470a2e1634674802f027a03e40618c5701d244a48588ca3256612540dc8ffb1c3a1bd422987010dc202ac12184f7220a4c2408740c3805e002468d91531a8636f40a38e51030e030c0cd81f7039642c465184951ff6455437a8db90dc2090c88240c38012346c8a98d43211e007c0618ca3092a06e40c1893c8187038c0618183a01a3bb2006c0091a36011c28b802b22a6123c0048d1b008e145c015859b001a43dc6a18c571b7a105c0048d1b028e145c2c68ce9027a03e477884ff261213ec0c187fb1945060e07c807b092a06e4810884122a210cc229845508b21bd437991690eca1c0438a8dbb254605940c183fe801b350c24780091a36011c28b802b0b3636f420b858d225242c465192b3092a01fc0dc8e1d01661bd437d87010f421e343b184c10b161864320800d19d200bc09e86e108de14b4951868f0bc60d9c83b448f8012346c02385170056166c6de84170b1a123c07491292162328c959849522a6350c03f81b91c3a02cc22986f522da02ac00f905d09ef33a435a802f027a36c40c48db50576119c370448f8012346c0238517005600348a98036801b1d0c004c58d023a00246b78dc1011200346de85971b7e1434247802b008a005c878883f18ae003c0c893011b69123e0048dc1001a36f42cb8dbf0a1a2084015400d891e00340048dc10f3600aa247c48f194600340048d6f227e05446a18495200a144c85b8dba891f00340048d6f01ba02246e0858d008a123c88f9065229603840158fe108fa44fc0a8925f1b72350c007918d111e090c4db8dba891f011400680091b82315c27b848f27b913de022800d001235bc06e84b3026602242c681ef0e463b7427b9163013636e422991691b76169c44785b489ef00246e0807b1a86123e89f802a801b00246b780dd026602242c68ce9001a34040d3cff503dd003667480091ade03742c6800d1b7e444400480f71ade03742c68d43091e144c6dd84f720ca07546db81a71b62055c85b44f78012350c6b780dd026602242c68ca3092a13dc85a81ee89ef00246e0848f0a2636ec210804b1ade12cc044811d0b1a063c6da84af2602008427b90f905760e9c74989d90216282a27bc54d1d2a100a257c00f24f614548a6448f801235bc06e81330112) (ReplayFast.packedGroup 6 0x36d49d68c56813710cc0068d6f0012041404d80dd01aa36f462b80ed027236fc9848591167904e60068d6f000e052c3ad409b827200f465181d11a8600346b78181013504e60068d6f0272041401e8ca303a2350c0cd80090e461c9437f87a120a6067c6df93090b224cec6e093a91b7645a4229847d0dd2315a0cfc03d194607446a1800d1ade06040038009029600d46de859312e100f601e800902cb02bc061c96d0ad225f2056c4710aa902ae0068d6f1b7e029e2c88079801202ba01ec0791a8600f468d800d1ade370400490f7014e340201ec00d1ade370403c8d43001200f46d88619014f472c10f403d801a35bc09980a90662370403c8d43019e00f400480a7227e36fc0558dbd2396315c0c88db5068a364c233931d2076442c2068db9238e36ea055c595015d029e03c8d4306ca00346b7813301520cc46e0819b001233a4680802f031e440c04191cb1b6a1c243868dbd0dfe120c05381ab04ae119c6e18f27041a08b4037806b0b7214d498440a7807a23240f7890b0f1501e6056800d02b6076487b815b001a35bc067819b19d2382403c86ff0e46439a03ccce9001a35bc09c815b1c12067c0068d6f19d2056c70480cf0336439c674800d1ade04e40ad8e09254602b403c83b903b901e6006815b1c12066c03f8ce901f21c843898167087601e40b282750e463b74328848d1ade002460d8c19018612646de8dbb1b821ab462b884521a2189c73a8f548137066c8734079801a35bc0cd88ef0dea1c2c03c80371a3501e687b800d1ade23bc378872102b6033c0cd8ce91c12439a01bc1331ff9003622c8d1b000e066c01b8dbf02aa00346a180fb00f2328c02280e3006a26dc03b8dbd1b76109c2898db9228e1dec388812680f300dc6df84591a36002403c85131b7610848224079815a003401b8dbf033601e421584270842171203cc4591a3600346a180371b7e0554003819b001201e403b9139019636f424a8ffb0dea1c2c3eb851480f3003422c8d1b1a8603ec0cd80090096016c6dd849900f21c34053904d1b6101e637b877722a244c447b8c571b7a03b46dc400d8d4e071c651800d1b7a125495980371b7e116468d8007033604c407b8fd11b76012c210918518ae3fe48a8400d839236dc0e38ca3006e36fc0aa84591a36001c078842b136e459c03b8dbb1b420bc4289800c806f116468d819b0012143401b8d43038e072465180ab029a054c67487d70db61c243868dbd1dba1bdc03c86cb18ad01e6003819b001201e4066915111ce1234166924108a6026c3a080a8815700dc6a191f1015500de22c8d1b0a1a066c00481411b7a116468d80fb0fbe1c2437f80f102b6145c0048203209a295c9dd8db1006e33a44519033203a44646e08db526120cc46c9847102fe400492086530d7619ca0a0c50d0b1e3daa055c1c91b6e071c65184591a361434003800919d203dc36d8dbd01e2142403b91671b420bc4006c2d910d1001e004806d00e2080c0558d430b6a35bc6e0800d028233a40178dbf0286001c121806d033600242c888ab03da074465180cf03e61c9439386e1232e442c20b8dc31b7236f41e884711f02179c0bf41ed8b6a36fc6b785910012346c2868b4a828302ac9dc8d42815702ac0f68141047611dc6e0423b8012087e92580ae83df11dc23e8dbd0cea36e20f6c14108a6056c006819b18ae162c6b793dd027e211476e87231cc505060ad8007001a090c0368075033600240f690b11946162c6b7813f019e07bc271821f091a315c9ee9151005a11bc37a86f30b221b846e08dbf21f605020f7cd6f019e04fc0ad824300e201b403a8dbd03de097c052823b003e12347fd86f50dc200bc08a8ce884bf35bc62b93dd0b4108ee05280230801087e84a90c9093a46620f7c4110f0907b6038806d001207b41018d6e83db001c0048cf91b7a0034121807100da017c0cd85932296056c771813f001233e462b8e51005a36f437481ef1046115c392918f205236e425d8dc307da17844d24141a38e33a46dc80f907b9001e00380ab8b1635ba053c4591a36066c48e4007800e36ec021800d0486066c09f80ab18ae3b8c01680d5014e36f42058eb6814f066c03a805f00da01c4121800d1b76029c0038d430156315c77180d5005a010c00484eb0282370c13285e11b2607b420684091b7e46dc6dc41ed81aa00b409f8009231e3ad42c887031b7e18b428a4141801a04fc02182430336103c75b40ab9b8201d400482831b7a02bc2ca8140800f02ac0538dbb00e201b4004902318ae07b46b78007081a10246df91651b7107b662b80d5005a346c00682430336144c0f681d5194612648a886f50e16246479e87591b7d07b60068d1b026a090c0cd8db71bb207b438780a90eaa4622055c0a71b760034036819b08b207446b78ca3027e12648118c5700f241c487b8d00814f37046dd8043001a090c0cd80a718ae00b40558d6f08b2346c09a821f1b7a39442058eb5000e1c346a180fb1239087e00680ab1ade116468d80a718ae114c6dd824300e2066c00484711b7210241e780071a8603ec48e87090ed20f947ce8dbf26124cec08d833122c105067ce8dbe800f003422c8d1b026a090c0cd81c7194603344378499000d02ae0538c57005a114c6dd8043001a090c038819b027e03540558dbd08e236e420488871a86))) (q (q (ReplayFast.packedGroup 6 0xaa13ac00b1121097e00584f2846b002c2c4422b80162992104c00b27cd05de00584d6822f002c18b40b980163912055c00b27a50256005891e8123002c8c240778016233a033c00b10b90186005853c80bf002c4a1405d801602e202dc00b09b9012e005911c8093002c8c5404780160242022c00b1d71007600587be8037002c49440198016398200bc00b00ed004634586170d6220143dc88070f821f342d5863f0ba623f4991925b253a00440558661028610c48f487d10e620b3c1048234802318fc2e9881321161982006d0c514ae17c2005c04b00160114254817680170074419800b0036206c02e805b009202a42c68a11001d002e023800b0b1a025440d400b803a005c02e805b00be0184274800b001a24cc445892f1096019c008801880cf007400b884b1036012c989829f10d5003602d800d00360174024c2032441006600d90a0801b016c030800b003612cc00e881b00ba0124022805f10a2214c41686170c820e7442f91b51f1220a2005c05b002e006c024804500be002c92e832905e2019a005c01700b60184274801910360e7c3d9801d01520edc83187cf001a002c4144019802e006c40d805d00b6012400c804500be0e7c18d811724ba38941918067800e36a442c886a8037005c02e805b00be018400d8067045613a43d9825f04ea00441c182d905f50c6e2278c4e85f7206c3cd866685b3016c02f801704561ecc03084e90036097c02e881b04ea0044779867b015109d6221804b1c7a056c1dc81711dd6005c40d82751266222c435892f053f203447d4275903602bc13a8937111a21b448186170d2a389a13ac2750ad223d213ac81b0ad22224434880d1229097e115805b00c2007402e805f13d6214c2b4883e8457011c2c6801b002e206c02e805b00be018411580110706097c2728e910129097e40d858d1de61b0404a422b8b1a206c0b8800e80cf006c02e805b0f6d006e40d805d00b6006c033858d0b3605b40fc4067873e006a023c833003b007402e805b2321005e023805d00b64644033858d002e1abc40d805d00b6017c030822b099e025441c88528457019c02580451e1605de491889280cf0e7c023c8c7008e019c2b188a6808f011c02580450ca611342584047808e1634033c01d002e1abc40d80951065011e46387e5015d007602280472435006e022804703b2019a00bc8bf0032006c00b801d02ee016c02e81f900cf011402380671065007600e92f30a9e0e7c2a79377015e01842a8805b008a011c0ec8543053e138c349401d80b6017402f801b00c2004400e8047008a076200ec81b00ba016c2d982028037206c00d90930151006e84982d91e3609d402e805b03f2006c00e8045008e017c03092d50456097c4198c9b0a86153c2a8829f07d6138c968933285b309d402e80191036045c02d81f9002e2dac7248c8e84eb017400c81170c5609d41c186c084eb016c40d805d03f2323c02e805b00be01849d1864f07560e32006c05b00be018433484eb001a13a20e8c61f03a1002e0248045008e002c00387b51065097e02d805f19b20c7c02480450caa0bea122cd7f0346354211dc321272a001a116c97917160e74573403d803a008c0138029051a00f210fc7ed090d07be288809a83db0ccc0eec97b06660e5c199895883a313bc21a8f6c835b11348fa8653237639b20cfc45706ed04e623e8e0681db35d40d18d468157094c12b8662814f286c4f5409b8642001a044d2df12a100f63158942806b06b464a400b9036022404d800b19560174030805f00b600f49d18017014a00d4653818f0312327464a8cbd209a4ed42a6925d0021026e02e8019022e321c02d800b006a329c655809b193a394c054881a8137063c40d400b9036006c01e8035194e1eec02e806100be016c9d182b5002e02940058c9d25d2394c2c680a91c96003a005c0491942006c01e8035194e1eec64f8245008e323400c8f47190e04c4017805d00c2017c02d93a3056a001c1478017014a114c0258cb52162078c06d800b030232bc65e8c95070611dc0088cb912463dec20592330a6a2f8201ecc23011200f440d40898f36321a01ec035194e012c65a8047191a016c0c68cbd193a41342cd84a90a26248c46e4035807a1e6c6438047191a00d402490cf026a3284124911480f3105c82c403d80ba006400d805f066200f464f822b00f20aec6558335217901e602f8331003600f464f822b006a01240238ca10492323409a804b196a42c4611802d00f2321c86783350e1a32ac157800701ae383453a8409197e4504658403d866200f203cc33115c100f602e8019217d00d60258cb5008e144c646400da0c60c9a004c343215d001e0048d6f000e13da004c00d006a350c0538dbf000e1cf404480091b8244fc6748d01031e472c8328db51b7a328c24a8593140a12a489084af1a360e0c6db90b30e16440a01ac0a71b7e001c39e81e30012056c01a800d030a4f7467290651fc236d488690b1068a433487d801f1b2636c40378407084e10bc0528e490062093c6dc8dc308a60a3c3e94035814e36fc003800901ba03540678dbd18ae328c2158dc108ee1bbc827400d811224e4003c0ab00f200346b7924b001a35bc04d8d1b007a328c003819b006a05440ab8ce91b6203dc881870f0e121c1c3aa86ff0e42443c40c938b1b26) (ReplayFast.packedGroup 6 0xa3c6798457013e085c05485871a9a150c0bd92372305085e7449024841f1094239912d2325081e2cd93ba83cb10ac8184091884e01dc8a08ef904ca00a41078091247644d20e8d1370651066617091d082c7494c9724119a37e25da085d2232795041e4b4897d0afe25b2063d1bf000d028684e8cf0813303ec76d409392d20fe44ba407d8b3600aa031c31504fa10f2009c53f013225f4054817b1276018c03e801326ae0ec405084d901262da40638cc8802701f47b4807d00c625f4054853f002502869ab85570762352a009cb69002502664be85ad00fa018c050873b0131031e0548b470216276c2bd8ab68143018c03e828123860266054935881273f8487085a680c72e2403e8453168e2aac03180930c2a13bc5408b8f118a25f45c688c104e61914054810b0bba3a3406383e1181227dc4cd8307060a16342bd927c812725f40318aab00fa16b42208b89171a02842ee85051495018e5558b4700fa16b404980990bd23f24869897d26be018c063c97d16e202a42b289f6813302645754093955602645a384ef00fa024c5868b0f0c2a031c083863b12ca4e9c054810b1ec63dd426f89df0aca20241ec843b16121c7c57d84c713a1041e5878a35106a173c57140c78a7e259405480c681272aac5a385ad1dd201f40838b8f0c3a046495484ef02c6262c054810b1ec60e8c7ba8a070aca201440484df07b22f143c9871f0862140c0cc81951d0e145c04981e3005642aa0b1c43b02c504665c7861d020e2aac5a38fc902b6074408c8a5083a3056c30e83a11c56137c403843b0f862f243e58bc68233491c36c88090231058e7e4923702b60e4426f41199ec627e2083d30700f902665a3807d020e25f4054816113b6289419583950b7e02644e187ff1e260284514410782c6041c08c895f12a626e4195839304e20e043ae87c31f7226ea08cc10706ea14fc0cd817b02c62d1c03e8a3102322aac2df856514b6154c1d78d4a8233041c51883750a7e066c0bd8163076a3532083c3750a7e066c0bd816300fa041c08c8a9b0762353208cc0a11711041e5a3807d12be26e430a80a1023226f204cc7a709ce377413c407d968e2c8c1f184ef00fa074429f809912ca02a47ca80c725221e3a04ccb2307c610d4277821b03a21a6c14081070f5a1eac36c87c30f2620247d680990a0e0ce49b381e51379041e10d8281164610d427781d124b2056c0838ea305020f8c30f89391f2a3dd43ca8a2903cb0eac31c8f2e820f14fc0af892c80fb081c0e881070b6207943c7807d1736260c04cc4ef1f2901f60f2878f0efa081c08385b103a2085c2d780310656086c147869b086a2d1c2778fc71f2a23fc17b850108b6036419c841b104e1b7476e90fd013201f48f5427989de4b0a083c10703cb0744195869b168e16a435584ef0dcd041e14c827904f617dc0e8832b040e1a6c3de871b0e920a442db8a2d1f5a0f7c1ed898d120202a40b08395141a0cf419d8109020e095c36681e50da50a6614c84ef09ea2f4214cc1d106561a6c2d486ab0dce07443de82911f5a26347e687611d050a463a4832b1736260c1ca9364843725f40e88b23168e1b5c5254207968e2c8c0e887ef0f8a1e5c1f184ef1f2a25f20e8caaf157a07443f787bd0f4e086a0e8caaf03a22af410387ad043749644af80a9128d081e2e685ad157a3ba430f83e3086a21ec43e87c30f023eb422d8fc704a2036420c821b00fa0a44103872b0e5a1b7437582f701321e3c05487a718f2276a10dcabd07c6187c3c08fc7086a116c06c84b30f863eb42c685ad1dd221ec43e85a918fe196c31e849315a21304767821b0f0e2b5476e87f705ee1e3c3c987a7100a4894359829921f90bde27783e311fe04f4280421b8c5619c2103c2070522086a0e8cabd08b22abc5638561156e13bc2d68ee903a20bdc259844f0b9a246c5688ad50c56194c3384459957a4cec553444f958e12f45574415882a2d1a219d267244d105620a8b3a8427084c51d441592d602a499f4223815210542198ac5155a28bc4eb8ac909de10d40af822324a910ce2198a1f0afa2fe2219c10b12ae29642be89c0882b02a45e9437d8822067a18bc68f0d221a3455c41e79fc2438401540a7862e2fda051c1cf270102867b484530142028c77590730152004a051ceeb08a62624050c37d014225f405190730151028e0518b7112fa27dc05181e703fa418c32c9073014e0eac1408e4326c617a4321831b199e1a4c7ce8e76814f0f2c1dd8d7e81430df405180a707560a04739838d03fa02bc8398e311c86417c80580a120ca05e4080921b141d029e1be80a320e6029c05489711dd64e1a053d06307960f7405780a70aa237ba053c1fd1afe05ec6a880a703ce17b2051ce910c6e028405184c70aa619647ae85e923890df6591837d20e6259c054857113c10df658c837d20e62a721becb2306fa0eac1408ed91ce610062708b1686fb0df44b3839515ad0df61be8b2287db160c58a437d866219044b38ad701520cac1be89e087cb24c45af43dd87763bec4fb425984b2388a1cfc14522d50e5e1b78227068d0dde0a388028647039c932431781522642188c5c104ea4e3204dc31901350236306860901ce023217dd1212019002e005831085b3002c30342cf801614aa14fc00b15950a76005829c8043002c010402b8016)) (q (ReplayFast.packedGroup 6 0x33cc098802f007e463c41885fb00fe447c05481d524ba003a00fc045003d01fe0049065106101460cd80331a4246ac34084a105d607046ea401f9af600cc0d48d208013007c0048de1040e3792004c01f0066348403f8d4d0012032c07780e301d2001c6558c69036202646f18137082e027c24684911bb63dc46eb80510e121c3476e86f721aa448c17f910880a301fc6a68009003e038c65580991bc600cc690813700a1027e0198fc51a41026600f800900de03746f24009803e0024022cde50b3214ca004c0331a4201fc6a680fb007e378c09b84170012011463490590e0e4fd40da87de80a303ec0d8811e808b002400f8de51bc600cc690813700fe353407d81391bae011465581b112160b2a022cde300fe007c0199065223e073c1c593f512da163c00740099bca378c00f814d048601440228c690272375c04c84530012379c14a8f771bb5002612b80091b8d0266703801e808b090c00f814d0132114c22b8dd70e8a0014022834308ba379a04cc0511bc6105c0198d2100fe353407d8099013e130c9fa8789036a150204fc01f029a3b9a04ccde30b1e01446f184170066348403f8d4d01f6007c0a693f5036a02643ef85e30e1a41746f38779013e15bc89e8dda81bb05342cc853481ab06d40a0407fa3e2007a004c25504a2092c6da8d991b4e0ac4004401f9af6007c2c685930b2237849e08de2803f02bc6bd809d01aa05440198d211af606a408a913f004e007c07a8d4d262e376c4478513089626c46f290f10e1a43fc6f08777228e375a019c07f025600cc06ac2cf015d00ce0a5853901fa04ac06a807f1af6101c2138421085610bc6eb8ddb1bc2379c019804301ba03e48c7813f06b2371a095c07f1af6164c2c88de11bca378c0a581e481f3095c12580f881fb01fc6bd819b034644846a6409d81ba02746f040d580fe05f489081d307fd013606a804d18d1033e2cb8de4813b036c06a80cf01fa36d46348cab098e027207ec0db01aa033c6da8c691956452c874846908f20b7207cc2351b8d02ce24f8dda80ff04ac10d80fd1bc603e40a28cf3027a00bc84791531a9a378420b812d216232ac03f81b901a6125405986f50dc20d6404f412d81f20514679908f003e454c6a689d5201a3bb4894923c825703e48a98d4d01fa378c0958de10b1e27ac0dc84fb195504ae1bb80f9a2a6353407e8de303960734655848f19e63794095812d1bc203c40bf80f9247a11dc9de8fbb0ab903e667980f91bc604f403f819b021e1bf4389816682ff4b9c232842508e205fc2719169264904b62c780ae825737942cd858d1a9a33cc07c8de3027a32ac0cd8de1082e034c24a8ffb1c3a1bd42298701025602a4087896925ce45a4254412b86620e240078b9881fb03f42cc8de481fb03f48a98147025a072c095905d19e504ae8208d4d01f232ac03f819b18d248f40ce40fda2a635340a380fd19e604ac100839f22b631a40138cab0372060c8a8848d093219220c1cc6919560334858923d004a1bd437981831dba371c87e9007051e149c1494201a2a635340958c6900f603f4679923d01ea066c0e58cab033b03344b8896d0ace157c22a412b825608020b3c16712e2157c4b64183805e0d9409d809f0dc2101c29a409f9b8e09241298257049e00146d38db51bce366404f8dd6800b371c12780051b3105f687b85fa824303ec01f819d01ba4152048c0f109d619648a58c69005a127c6ed8513094200fc24680fb036a0484387870d0e8e1ddc47b8dd7043a371c0be91af000e024406b8dd503060c8c3358de682fb123424f8ddb0a2603ec0da81210e1a1ddc47b8dd70e1e1d1c32c914b039e37540488cdd1bce103c1fd83cd23790246634802d000e035c129817d03060c3c41e83311bce0a4c0488de2843b09d400e8de7000e0954955409d9faa0a3c04080e1207a0a9c15c8d99093643a422482cd062a0b846f38c6d27d2369c6eb8ddb040a08743948236809b037406d80cf1bc236d4655914b223e18ec23482a709360b7487440059b8e092412982571b4e36d46f39187085100066f08c6901b2054c07780011bce15bc05580771bb6375c6f184571eed00063b68de118d2036400e81530002366411782611bc633cc88990431a4100066348de102a60074133800519260002002c76d0dda1bdc6f08c6901b2007420381531bb601342138dd708ae0f3c1f385ad10f233cc8bc8004809b376c026894119e501366f186f71bc231a406c802d02a604f453a86871b4e0d3c6ea804d000b3534002809c809b1bb437b8c69247a013480a828f04b632aa04ed2270336071c8a88caa800b123424891ab195500063b686ed01b233cc2038421083a378c6eb92e7027a115c00083e9104a02742d68005051e442c72f824b1b4d09863b680d9003a101c1178de3027a444c4058d21008208d61aa8da6845f101c21084271bb6375c1e784572579019e11a806719ba418c8614217881a104c6ed83d11bad027e10b809f06ae371a10bc0771bc603bc130814d01fa03fc42a80471a4235348c18ddb1bc20b8416f850f195606cc830409f80ee378c0a18365082603d410682e307b20984679834925ce42bc117828f05620a8c2d68c69013e378410b845319ba086e2cd8de4842f0fa43b587710dd61c14972810f195602a4782409f98d2083411785ad215e) (ReplayFast.packedGroup 6 0x2483280092296000c8fd911f0032011431d816d0b1a244467e93828007000c0ed8009223e0064054925d094603840288203209a053495d403187a20f5200cc019008a43dc595401980124194004800301c2076c0548051040641340d040038012447c8a5863b01c201ec832819b0152073c0eb808121d200dc68a8031072e2cac1ae8003098a12841558019068d000e6b383971a2a110c99c87ed1b0e03ec2468c73267a129c289840b064e049c1618d6d0e1a0d0c12380df000604d46b9403181f6452c221911f0c7603849d682ad056a021467e8d6305ce35b49218d87006209346c180df0a2620f42058d8b1076109c097813522760dbc6b94037801201ec83280a92296038488f84a324be020487484430c76060401b808519fa490c03f807925760d3c670407f80120204874911f229618ec01b8cfd088603840429243055a0b9c15a93ad00f6060483281cf0152075c92f80791856339c2648cff198a091c2058133024101e60078053014500de03d81850012452c83281cf223e02a40eb91fb0662066c1478b2b00fe00dc387872f06ba36947f58d9706860ac46e280791b65020600483c920c901fe68f81851a2901ee004906503ae343c8a591fb039e34e4054819b223e01ec1a98d4480f70cc41b280791a820ac415a834680f304cc06d825306d21d343a887070e4a04945b781f28013357c0048f2880af1284175808d0935014e0a891d88013002493b80e3029a073c0fc404d8e0e01e2004d2771e5232040c58009009a0cc41a090f71a620534071811d27aa399c0fc80518b1a05b2026c14d01c60e62022c0e303964e7a019c5b92175007e03693aa800b203c2ab4001800200140268d7a800b00040028cab01a236d40668c6901a63784065801f006634840048cf327ea4b846f293bd0b360ac49d2817f1e221342002c00100a6032c00f8de300663484004800523020204832914b1a9a066c9fa8de508ee45cc6f092e70b1e4f3a002c001003e00cc690800919e604c463480d91bc24fd410d80050336071c6a6923d00f63794840871725ce14fc0564005800231a406c8de1043607f2000c01f1bc60004002858f1bc100160028cab0002163400f8de3006634840048cf301ee04c402880571bb64fd497085910fbe35ec6f287090e1a1c44078817f0d5a1bfc3d2908109a231a4022852f066243541b380a91c8e371a02bc0051956007c6f180331a420024679840d117901460028cab003e378c0198d21001233cc246805100ae376c28792e110fd015e2468005195600042c6801f1bc600cc690800919e603dc20f93f525c21f7c6f2870d0dee45441418c6880a30014000801f1bc6002467980331a421474292805725c24202002c0010b1a007c6f1858f1bc202640028407081a02cc04540058132007c6f180010b1e37840738de50b2235ec01993f50b1a34840048cf3026200bc01f805125ce10942389027000a022c8b483cd0da612349d08dda80a3007c6f180010b1e378404c8f0501ce37942c88d7b00664fd42c68d21001233cc07b8131005e00fc04e848d093e12846ed807f07f623dc1e68dd7084a11c4002821f1366024436986291a9a1c1c02887de80ff007c01993f51bc634840048cf301ee04c4017803f0eea1dcc3bd86ff0f3a1c4408781110a5e1f7c03f8dc706ce1b4a04ec00919e600cc69091ab2036353491e81b52101026600f8de30002163c6f080e70b2235ec01993f51a42002467980f7026200bc01f819b0fbe1c2438686ff008a3ad40028dd725ce122c27f810e800b10940024045803e378c0198d21001233cc07b81310a4a015c0874005848600140a980168003007c01993f5008a007c6f180331a42002467980f70262015c04e80cf0486000429690d90f3e1bfc088833100fe322c0a9837280ff066c04f807e8003033c04e804500ae02643c4801f1bc600cc690800919e603dc9738de501ba1f7c6fd870d267600ac2cd8de101f232ac00081c70b6503e600f8de3001233cc0198d21117a47548e48dda8003415c8328de70002095400340dd8066066c04f807f1915027e019809f1a41033e04e804500ae007c6f180331a42002467980f7026200bc01f86e30f461b4c99d87071bca1f7c015809fa5c206d40e080e31a9a4ecc6ea409d808a015c0198d21001233cc07b802f1b8e175c00f8de3006634840048cf302620014973852d142e1e7202bc01f1bc600cc690800919e603dc0988057082e104c20d82171bc2375c6f3831b04ea371c091870f0e121d5437f809d1e22120c294836a813b44d488384710b0d0116022896c813300cc6908009206a33ca022c01f00664fd200fc0331a42002467981310a6616340228d7b013a007c0d3809900ae007c29980451af602742c680331a4200246798131063620c462785fb1bc207cc39087270de21de404f914b250a32ac003849523ba0c14260409f8b1a114c748854d097e12342e540998a6601146bd809d0b1a00cc690800919e604c4017803f013232ac067831b1bc2027c37087250349033e00f8533008a35ec04e858d006634840048cf3026200bc01f80cf231d02662998099019f027c0678de0813f007c29980451af602742c680331a4200246798131081610446ed8dd707a2069c0228009106243fc6274099803e14cc0228d7b013a16340198d210012)))) (q (q (q (ReplayFast.packedGroup 6 0x31f2019c11b028e054c0a68155025e04e406f814118ba30f46188253007e03ec01783010822106444b8c6f006631ea0a0c12f029a054c0a3811b0272037c20b813f987e30d462f803f01f600bc129850d25ad04e663b8c810b360bf408d8147029a055461f8c7d186a04fc72a92410ca60504315867303fa04e427e900118e10506640859b0ab904fe6408147187e053461a815518fa166c08d847118e213f40fe81398a1a04ce26884ff210104b606982f88257051c61f411b828e06d461f40cb866a0d244ac40b79fd243ac172862f237101ee0398c3509fa31c48b483eb18ea0f348f140798152489c91881fd003e07e42c6804b01c603c408d8079016e04ac2a9854f00f6032c2f880a9025a4a247c8817b1cfa195c070412d971202a41f2407b80f6390c11892b50246088c52f412b81e202a491883ef1eba033495a91c5163d032e05b8079023602a4918801f009607f4913854f019627dc11d83ab079605ec09940cb8152001c06583ab079605ec1ee81bc819704b436740b780f202a40fc80f12462007c0fe92270cf217bc7ae854f202602a405b89f713c602a42bc89e8816f153c80980b70f922cda05bc585177501e608d80a903f248c400f804b026e489c03c407d87822e3203cc0f101c602a4003807900fa3744676812b1b9a329c62f938f233a0edc4908dcf051e372424a841705aa058c8d08457035609541268dcb1ba6437c6ca407d80f2032c07180f1016e00b40038253216202a400f923102720ec41db8921070a0a3c03e8c87197204ec65e938f1976105c3fa86590cbe17c465f407d82720edc1c8800701e202a403e8deb1c22070c291938f13ee27cc4e989f50c82383c34f8c0880fb0a3c003825301c642c407881fd0b1a12540588cf5027601f46f78417271e37b203ec02d01963b3c0cf8659212201f46f440b184a602c205bc00718ee308c24a80b7027304e400040b784a60edc490828f18d602c60e180b680f3001c07880e301964dd421b8079016206e46438187184502c6003825301e24dd407190b1019602a40fe858d199a3254622802f032604ec000927707620edc9c782811aba125420b8ecf033e19649448d5300fb4ad48178635058901e612990b1015201e4417800107620edc7e4828f258a01f41ad866f0d8e04fc66680b1220504fe85880fb023e02c638391e904ee4e3c93b407d84a642c405480b10dea1be437986f10e6a1d1c76e813f00fa308c61a8c4d02760b4c7fb91e9139a0c2c99189ce80fb02a40c38c8719c64cc403e88f3138a273c105874a827f094c8588ccd192a311469f813b25ca0b4c37084bb061502c60588c95188a34fc16988e68163479409f8187190e4cc4058413f984644bc626413989b602b419941378152007c1b94133877606f2096c57d0631048e8e991e703260002041c281071a02b41fe8f7f039207f491891810106048c3fe802708064de4150412382f21ff40fe41138cfe373a056c12305020e1c1c68113025a0f141a483b9058e184c1608215260648ec23689a91d4a001c09b91f102660dd409c813f171a482c056413f9d0a15f409f8545227e00ac2ae413f96c229a45ad413997124dac1f2413784a60a3c06d813f026e22c458f8b75116a1fd41ef91ac826f04fc1988281070e0ee409b8e85171a23044628b7b08721b7c2908b56826f204436a813716f22c6c7cd8b76826f20543e1833114d222ec5c588b706da177c8fe413393ee27b44f883a513e504b6091828126063a942f4935f1ba5049e20085771745044e7528281260617a41478ea505024c0c09182c11cd206ac0938281260611b4000838d24764c148538113059e01cc03584eb0d262202093d35f000e00046e98c831a16049c06b8193027640b43a7412b8002317c0c98cec824f000419a8d0a824b10144d58b8482470a041a9838682431a4c4b8411d811e3af40444115922e252c514410f962a16045ca40fd9f5211fc4ad8981129e086400f82311b3903e61c393b3071903de94083eb084a167a070c2a119e210fc00740dd8bfe000206cc0cd16263bac04c8414819b0334067c6390d7d03362298099019a078c06780cd03c64b8c06681e31e52026486940cfa1f214c422240cd9b1e033404c80a9012e114c7ae923107e6033a066c45325f6363a036c06f00da03c40779332813f13545254099819a027c04c858d0d860ea4007817b0d6e357a066c09f0132163436183a91e66003c0668b151646160c4f040cf94863ce451d40cd8d860ea404c858d013e1afc0078f331eba47e41f8862b019a2d1c5bd8b8d16ae482c73740cd819a3ce44f685831699033659c858313c9027e7998967013e1b0c08384a30d7e18ac05983a91eba25cc4b5897d12f219043ee924d07720de445940b38642046400340ad8bd23642051c971112a24e204ec5690101026679980af013a02644b3409d815e3d7425186bf0c563ccc04e8fdd052e295c1f98fa8813f1afc315897681333ccc35f862b0132163404ed35523be4e0a04cc6bf0c563ccc2c682971c2202648ed84a48133000c048c1c703f9022e1a98348810b15cc6fe84091c15010e02180411b5502062a48b5080ff07249c8407d848e05ca03dd0730d0901e6054889c80d30c5c55d40518b2e01f2023c14f1a6d00de3058068803342b491b86b8801301dc023859e8007) (ReplayFast.packedGroup 6 0x3bac591403b8076019402780a912dd013e032809920e63da450883a91fa60a2c8498051078e05a40e4800b01660c8418c910d188d00ee2c6803b0132153c007896e807702a44b7854f0592200201ac03502e641cc5258f5d0a9e18c40b9867b0076013c028809716ca017457540979eba154c591403b8076013c0b986310cf641cc7ae854f0aa600d404b8b2316ca027c5754097971200d6062804f02e6038472186310cf63d742a7855315be2c5c04b80c7006e05ec35b83bf188a0acc4d3803481c3031c31940c5818a05cc8398f5d0a9e28fa062c17320e6031452540c78c6219ec0db40c5809e05cc318867b20e616342be800f137d00ee0b99073147618c40b9867b15b6013c7ae854f1676154c589803b0c6201440b990730cf603145a386411681031651d8adb00bb0dfc01d82fd0c7a19da027cf5d02e641cc721817d1272013c05982850a9e1634070404f9eba05cc0be8939018e18c483980510792017405f8ea908c21f9c0378075009e0ca202ec3c912ee195433885e70cee179411582d900ba0dc409480c4818f05cc8398f5d00a2154c0638107017e12a48b481791ea505f64be8f5d0a9e24220bcc42308c1031e32c8321018d05ce7ae854f02a1059e2c1857d1691058e457854482a303040548cca8027004c5bd414f87da260a0a5d231003e17c20a0cfc10a3d04fe07191ab1e4904e60e081af1a2d02060408006826f41cc32541359fc2079c87085a28267183430287d5058d04b60ab8ffe82433f4c0e48a1081e704d437240eb8ad215b454340df8e660d2a046c005011a037c00285c1071a19e489f91710691037e07580df01e644fc1c690d719b103ae1a680df000a022c92e8e25063e03ac0378cdf242e002c321812081e70014046c00b00b71a4c0574005811a48d402d8e73078a14dc14480f302e20014096831101f707143cc400580a20012046c03701f648dc04688b901cf486c1a88145069102360738f51011a0e32096c5a3180103ee0788e5310860d22079c0f301be336204ac557180101865b7826e80b7016c0a8806102a2025407d938d04d61faa07dc0fb246e0e3497c838703a607ec08dd21b006d025606f809481f70f141c4913f00b710ac1a4834d02ae098c02d853a81bf099c68640dd86de0dc400b40ab8ad225b2049c39b000101a60a9806912fa037445981f701be41cc055897912f61a2c04940ab9f4602ac7c6409392f2220c4aa88b307720d944b980fb251a024c4ba40fb910625541dc906d046628744ba40df81ba037c072c39b0235037e4be80dd129a0d94034836f116607dc4b0827112f2220c4aa83b912ea039406f897281cb054c31890e301ca387c19f86c081cb195414e40938c8e41e435183f50ff21f342e382330902024a06fc6470b561aa434686210ba228747a5907904661fe41fa87d10902125c4b440dd80d20ee492e815301ba0394712834101f6489c077913703a202840a9805b01bd03ee06e800681cb01a41dc925d24c2001a06ec97d01ca03744aa40e592fa0ee407d89391ca603c407288a081f70ee417e80fa82370ecc00040e582a6195c06f92271ca6038c73e40dfa7d60a7c754406980d2037c1dc90e51f92054c0e380e481f739fc05040e586e63afc94540df92aa25f403480dd8fe24b24665406980d217f44aa406992fa2584034897701be0372034c96111660ee40a9836501ba03940288f5d06e63afc4bc806912ea097432692ed0127024c4b640e59166041c9478cca81bb0ec406e40dfa5e618ac02886c124060eba06ac2f10baa2552065c255048e36ba053d0f7088900de4f28067006d01ee0a9813680cf01c44f5806713c224e4060854f0199019e03389eb00e327dc2b489e680cf27dc3fe862513d100de4fa869513ce27dc01b856913d500de4f9851b13ee27d42ba89e900ce1ff44f08eef109e201c40285cd0f9a1e4c01b89f1127e27ba033c9f30a3627b430e8f731f0603944f0880522661e4c4f8935d120900de276850107b216ea019c071029a30d401b8c8100ce166c019811b02b6054c0aa80cb00f63194286813309fa029c630407b83120cd403d895881973174286813309fa029c62c407b82a6068201bc033028e054c0a6803680cf00cc0a38153029a019c01bcc25187230ec01b80ca80cf01c40fa814d02aa019c0aa814d02a6046c019807103ea035403d80de81ab056c0c484b501aa318a06fcc5d1862319419a8fda80f703542868c5b20de318a033c067186101c6019811b029a24e491e8c34806f30940c48c3a8067051c61f815518fa00dc640859b18ee046c07d850d0fbe1c343bb8033006e1634640800703ea01c40a6812f082e436c61a84fd00f631c423d812d08d622a461140378066320408d8147029a04e401b8c37185a07f406f815b0a1a04cc27e8c51014f11c481384510aa900de0a38c3f027200dc09f406781aa30ba01bc0671906173401b8153014e08cc0fe8147265e0cb2053c5cd02b600dc0a08c4c806f320403982a50296428c01b8443089a157483980a68297362472a90631f9505060fe814700d649c412d81e0827f035463b40df81aa314a019c15518fa037c64080330b3631da019c15318be04ac0a68153023600cc09f8c3503fa143480e834b015104fe61a83371895037e09c841701be053408d814702a604bc09f413982aa)) (q (ReplayFast.packedGroup 6 0xc408489691246071c2a38cf08063108401884028213336c25440d180a643d42cc859d014a11fc727400fa27e003a052d12b1e3e47c42c6859902d9019e1a0807a804749dc22280e9014a008c2ec8fdd057635ac003914b1abe34240338cbd1b3a034412681091c2e04ac098840708260fac70041319a12385c09e802f229632f485886d31f1e1bc49758ffb041e45a425c412b86620cdc03d8dd0821349dc2ec8d6b000e11147ee82bb01d202946ce824d229632f40688d09005e019c6af802321620a3c89c92811c22380420884f90dea1cb43708109026204ec7f58d311ba20d546d64129915a00da090cd11037e325208fc42f02ae005a007c00f2651045600781148127003c0494095801e025208ec00f12fd046e00781ec822f003c1164111801e1ce2086c00f2785040600793e481ff003c26d40fd801e4aea07ac00f180503b600791c081cb003c96240e1801e248206cc00f1135034e0079356819f003c1d940cd801e267a065c00f132d031e007897a818b003c2ab40c3801e2cd205dc00f16a902e60078b8e8157003c1d840a7801e157204fc245035e06ec69d409d91420f4a04cc00f0ab5025e70780d31975023e01a82f48113003c1cd4081801e2e2a033cd5f037232f2032c00f076d018e0078b6280bb3f5c053405b801e039202cc00f15ba0e745aa4057801e02a41d881dd0001013e52093950ac60c62021c5910c3500b60318a32801f003c0168060807b0c84040403580ae07fa007c00f015d00b600780af195a40340078533012e003c057803d03fa1544349805d1caa00b42508f65023500b60078097007a07f402780af0d26472c02e8665089a154402d86bd006a184408e92df004e03d4080902700ca0eb479b8ec5000e019c01684eb017a22e401b402d81ae12dc016848d080e10b420f84b105d2010c0658eb500b21c0c3bd8cf7021a04440c68d8080cf025c02786bd089a00f408e802700ae40442584065801e02bc027803d03fa113403283af00ce30741e5405d812e013c007803d03fa02bc349844d0aa2016c35e8653099a134c96f8089011e01941d7806705520172047c017017244dc7864089812e013c226803d0d7a047408092df0aa2003c057805b03fa05641a9806706e2019202dc6bd001e07f489f902b01fe1a4c04486531ca9013e0078097007a07f42a8804f015e403489f902b001e1b04349862b1ca9013e047805b001e00f40fe831b001e02bc01e804f1271016e007803d03fa016a043c7f112f9019e6f685911afd00f604e8035012e192c2a8800f015e019c0f18087075a00f42998693277a39540f1800f0a6602bc3328aa5018615640c6902b1a0900f604e806703c6031404e8035012e192c04383ad007a113435e86530c2202ec03381e3001e02bc2998693099a0374806820902de084404f873e810f026404e806703c6025c00780af006a192c2a890730d821814043808f000206443324099812e003c01a864b0aa241cc360862b013202ca04ec03527ee192a04cd28f017e3b146bc406780ce003c0b24067812e003c0578551089a026403380ab218a0a5c98a8ea9000e02749ca40ab801e026404b80af0aa2023c3498d8d277a0b5c624408f801e14ca033c0990ca6113405d862b0c2240340b5808f012e056c136829b0cb2003c05780350c96066c2a8848d0a6602ac0e391530392431482e8067040641348e782cd261e04bc1fa851906960d241b191e1072208cc16d85cd018e0b5c00380cd01ae1d3418686f122a23292066c0071cb2373a063c12f032e04ac38e871b0f9a139c2e48ae307020cbc08f870f0eaa2a9462e8e5918a902ae04c8653089a02ec3158611201a00d432580ab018b4a3c26680bf0792077c1b08129022e4bb2055c00f0a6618ac329808f015e00f41468211013e1cfc06e84cd0d25027e87b902b21de0d8c03981d50806473a04cc035026d025e04b80350132192a04bc00f00e300ec01b4067801e4174826873e80cb00d401b8aab077e2a5201dd30b0ad615c45ab4035806a0cc401d80a912fa00ec19880a9015500d6198803b015200d201dc00f007602ba031c30314cd013e2b5896c807700ec038939d007625f4038803b17da003c0fe8331168e23c4344403b8ae200da01ac00f12e1004e076835124fd003e01d800f002600d40548312806b15f40334013801e00ec01a8012801f163404c804f00c600ac0328121001d01968398f690132018c015804f00a200ec29f8035028248c400f86b702f601943158097086619542f78670812f00d48398f69013201440278063005600ec29f81410d6e05ec032801f24624cca032c037003e48c40f1922900ca17cc76b406597123ef45228b1f05662b92031c51700ca013c7b49073007600d45918b7b168e0f8c03140659ed200ec2ba815d00ca2c5401a83e3169901967b48b150076145c0279073006a2d34031c4ef0d3238d4280815b02c21e547e98a330f02271a027c97d062600ee027803b018101761d783cb00c61954928404f8cba013a004c5a50b3e4d349ec81550011013e027803b1dd601742a7809900ca025c09a854f25c643e479a4097829224e2032c05d006a3bac2a79231013243841f9806512d63f7404b859d01f9025e00f9231006a17cc09284f080cb026406c807902aa4baa02ec54f019d013e2a7897d019a) (ReplayFast.packedGroup 6 0x4e08080c50046004c0fe90f7006e30cc8328d2280470404051401383fa49fc01b4011a11e009c8a9814727960114918801106be0e3c201860d0c1e12ac3004011828e07e40229153028a02cc1af80e9006e01240de400981b60bcc140800902fe004c00883c301b602b401081a9010603848064021806e0b3c17d80aa8013004c140802102fa05640044021815a00441dc802112b225f406d803712d61a744a2857d1d320332010c01300220f0c06d8037015a0084263805100460b3c084805d06f5008e42181a900460e0c041402180220f0c06d8037015a008403c81a9028e020c7c8814b1dae06d469640218026036c01085a48027004c06d81fd002b1a94057401381b62fdc2268545014e02bc00880db006e07f41e1810906b60d44056877f17ee0a3c22991f7006a11c423b849d216214cc311803b002a0214244866500263cb412487e88077004406d81fd006e0e0c32180bf12f9004606d803700760044140838f01b6018c035d121059d018e00880db024e00da008c08700c60b340088281071e036c05690e52462007c03c806b028e1ae401492191c5a100c22680512329021e06d82f280c7021c03180db01fd018e06d82f3015a018c3d780db05020e1c1c880370cae026408e88af0fc64da49b782b719aa201c11987cd0b062dcc3f08b4e8133036c0b3803680c7036c01b857d0132195c06d8281070e00dc05c8063115e1f8c9b782b7218203d408f8df1035e07046c880451a6502e6140817f00c5026606d80370b0a030a043c08701b62d941778036810f2a0405c8b8d015a0a043d783870722047430b86b31706201c3e6893f16ad0046140838707220e3c06d8037015a02640ba80e7010e255408e897d0d52160c083865716a6032c40f881d0022264a043c2cd010e03240bf897d018e0fdc4bc40e781320a041c780db006e22e40fe80e7010e255407c859b11d2041a073c8b9195e06fc8a98d248133036c77640098232026400440db815a4adc0a840ad874e02b405280db275e068491340db874e020c056c0ad074e0a0492f8387224a39cc06d40ad85020e9c1c380ad246e39cc88080db81ce00da055d0d7015502ee05d85690171035e06b80db189100161c18004836334b40e081b0832305040c8417b8a8a05ea0d8d091022104d67698110805b00dc0d881b7078a04d40168006836f0f2401b41b186ea016a085c50b208d01ee32c810a809f1964027406980d201ea02fc05f00f504ae095807a811f023c03d403d8cb200f20d6cf0d00f506a632c92568137196404d414b8cb2052a0d3d33300f50026004807a834b0c4403d4005800a01ea046c08d00f501b6036807a83471964914411d823a01ea0cfc659047506760d6807a801b19640064197a67a01ea0c9d20300f506462de807a831b170403d41898cb20a5a0c3c65906110616758807a83074d3403d41818cb24ad20bfceaf00f505f674e807a82ef05dc03d4179a64201ea0b9c659262900e601c807a82df3d0403d416d8cb2387a0b5d38d00f505a68d3807a82c74b3c03d41618cb247ca0aed1f500f505668e1807a82af428c03d41498cb240e20a0c6590be104e6317807a826f18a403d41358cb20c82092c6590be5047e32c85e88233133c03d41158cee01ea088c67900f5043e20b841b1c2504364aa8a81120e09a207fca81006e160c53840f9a592058a077c05102210356028810c8157066c231407b96a22e242b48b8900f6160c5a8407b92ee09a401b40218042045203bc74104b20d2a034c311260500d623a803480bf0a1c9f5805f1cfe006c3368ea88087010c33240578b223862024c1bb03863252018d2d30b320554024806900ee015c00f804b0062161c0594057a5a601a403b81f701ba015a03bc58d01fe48c2034c04900d2020c14080ef01f1012603492d30b1a05540248ebf074e02cc13493ae8093012403492d30b3216740aa867900ee0dcc7d1807b022e487203dc1251c3501de1b7825d00d201ec0558281003e0f1475181c701a9012603492d30b3a01dc13591430092047c099831d10c102862c1810e80d301a405083c500b5028686b8e5280d3028496985990b1a4ebc6f7826900d10286969859d014245c433c40a1a5a605542c680a104d24872050d2d30b3a04c40039231016604643f380a08263055429c412b81e203bc07185bc824f04e422f41178b1a09a207fc269016702cc4b640bf8ae225c2059c961016625541de897d018e15a4665897112d6431c40886d51ec21ff44b340b392fa02cc2ba896e816725f4059856912e102ce06380b312ee0b4432b844d12d6016c8248f8712ce25cc5b99342816725f416891f5017e160c49c4081822e02bc0fb8081213a21c41c79209016603fc2678cf0822f020484e858d1321020684e806107fd01f653e8117024e00dc040861702562e3403e813107220e9c5538697177904c632c8b8d010200047bf83a3154e3eac1a9834716ee07c45b982150fb104ae0408ae7121a2d0a08bca7d0152049c99a8ae7022e2e349788080824f19640f7411b84821752084c98524fd03fe2e083251395019603280ff0001023e32a862f062a480c047823c81a3046c0558000814b0af492e40538b1e09da018c03101c603a40788e3f03ee16648f885470542469452a8fa9024d00c602990f50b32167405280d1278e))) (q (q (ReplayFast.packedGroup 6 0xbf48da800500c100660058001019e02bc0078c8f25c600541c880bb0f06201c3e0861701520cc419f82af000e0aa431e85330d2612240218665096636346ba866104a6106c34f836b16a61d4c2b489351c1900562a18014801f00640ad8105001600040678391015202bc00793c126aa03bc7c680bb0f06202438f8195023e2dcc02b4019815e003c9e09355014e11dc3ab400b803e002c05480010032033c00e81c9019e431452b8021029a399c025801a804302bc06790c514ae0084011d2e901f9008600d9375212e014a00fc00b0152000400c80cf003a07248628a5701e24eec826834b055e08a409c85ef02de06b42a58910803b00748628a57003e03c49dd904d00ee0d2c1148168803f064c010801b1cce4e9400f401b8272006a010d2e90096007e0a68076803b04e48628a571256051c733804b0037063471b81a68033002c1e28081038e427405480a5218a006400d810d065a046a00dc05f122100660058001078a02040e28a570152029484e8029080600641b1820d047e036419693bb0306065c488401981ba04ac488400b80160f1400bd09d002b14cc04a400b8002033c05480af00160d1400793c126aa03bc04a80a701aa111c0b1801504fe0a940b5825f20960f5a00ac13902ae0b12005c533000202bc3499355019e02a400a834b044e400c349800b26a90056054837106de002e0bb80a68003002c08b8001002e00540574017802e045c054800b0692295c00e8019034a39ca00cc0a900160d2408b8371069a098c52b804b003a005c034805a802f000408b80a900160d341a4826306e2005c057805b0452005452b801d209a012c0b080f10245005618d8692800302a4005834d069200c400a801700b60c6c000864304520ac40a48ccf031e474a00ac0a900160d24018834d04c600042fd8643011a0c6c04488cb045205e2005c1170016005400bc5371d4e48d40b8809b007a15d40cf400b801602a404680158002034c057856900b1002e00a86091ce6002c09c8092801700543048e7314ae0534862801701c6399c6bc93bb0032399c52b90c5009602a4000809326f63cfc092800b039203ea00ac14d2776006487b80148033053452b90c50096399c023805b23e214da00ac19b01520d1c00a801b1cce295c862804b002e000400c802d03923cfc0c0800a803300643cc8fb500b5006e110820d005a0d8a00ac0a9068e295c862801701c6399c0258015044a01b200ac0a9002a0f1408a85f900b500560c28798802704440038d2d0bd61434079400f8d26003c9c14005800a029a008cf070221001600284b3002900160fe800503920402002c01103fa295c82280af0336111c259909d00b618ec0809153012200147cb8485209a044c2c7828f096637b469780971a0a32ec6fe9103092a104438680b12076001c1588d9a800b46947b8800512462c9a008c1fd088e4174013802504bd002e76b818b23cd00260b28003199500160858d2b0a1a382a001c011001600840118033006e000c8f88013235601448a9802b0072022a001c01b0042002c0098003003e48c48d591f1005e03c44958e53000600dc015800501a20f2c1a4808f019d0016004800500c900be00592310262167a015d29b195e06fc69240218036002c00180210ffa034493d80370026007c918807b00b6004c00583fd07d649e4092802b16e620da010c7fd0036002c0019153002601ec01083c30069008600481a3006e052c0d8400b8036000c009802113fe002c86b8f308043008401780368043008401981d8807303b41c18193079500be010921a8057028458a4021803601ac00140138056006c0098021005e00d60d48007006e0f2c004819f0b061522017c0130056006c01081a9000e008c8a991f10d021ff401b844d003e48c401780510b3a47e407b92eb042600240bd402f832206c2015c657003600dc0098023089a00ac037807300ea132c9b99195052a3d94474800b244e01fc0d8402b9c5a006c009802300a223a43c880bd00560f0c93d8402805700dc028802b22a6394c00f8363028206640d8402b8056452409340138232008c019802f001604ac0fc80230066004c03280230066004c08c802f001647c40a9803522a6067409b83490706037a01ac0d1019e0d22017c023006600e408c802f216e05542d24033822e05c4059402f82ba008c86b8f51023200e40ce8137188605e41728599006e42e409340238006006e08b92c90165004e09c819c802300d406840038046000c01b801b036a06e40088c8c8007008c832801b01c607e401992bf008a48c401b81b5002600ec001909f005e01443628d29029d00ee01b892d02ce057c5b2402fa13e2f92001c003006d006e0119231003e006c0a3804b244e24ac02290f70026163401b8c95216235646668007007631140e18495005e35441a8835b1a8e34fc0d5813b05a6180c1be80b5234234f46a986f3082e01546ae859924ed006e01b81210046004c024859900a2006c00f906501c64afc9d880b703f204bc6ae80071a2231146a38d59199a143401f90cf04a60132024c0370252000e001892d252e027200dc01b01ca034200dc023006e06cc9d88363257e0d241a58077041a3f2417680cf0092040c154801b05410126806813e8077356409a8006806b00240324023806e49fc01b835f013d) (ReplayFast.packedGroup 3 0x17ac28680eb151d003e0058005001a295c82280af218a00040548331068a019c0a693bb0406399c025811323ce038c00384670bea17ac65c8e130286043c86a90f2800b000406780af000a003c07e835705760afc00881eb03d20d4c1ac80a9001e000407e836f06e2033c15f82bb00160a3c19881df227605b45b98407023e367c4898dae802302a41b7800b02da047c5b98d90800b00041c880af001602ec3c188070f82185c00780cf051e02a41988c8f25c6005400c834b06e2001415b800701ae004434980430cca12cc6c68cd71aca04f41ab8d69008208e4102863f1daa1982008c12d277e0042002c63d0266)) (q (ReplayFast.packedGroup 2 0xe9c862909d02e6001c0278e7f122100160028001019e02a400786d101520004002800f0046033c005800d1f46295c82280af218a001c008833f002624ac0c4818720c601f403b8b73110a072433e401381520cc40cd811325120714009401186964224826835906a60d5c09980f101c634b47d985d5095a) (ReplayFast.packedGroup 0 0x4800100e2000c0608001822e00141e28017001600141e280a90002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25898 : (runProg 6 (evenMask 217) (s25898,get4 s25898 0) p25898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h78 h91 h96 h106 h111 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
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
  have good : Claims4 f s25898 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z809 u96 96),(R Z5001 u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1813 u107 107),(R (R Z5851 u124 124) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u53 Z2735 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),Z4374,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1971,(R (R (R Z6880 u46 46) u64 64) u128 128),Z1971,Z1971⟩,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4587 u106 106) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1185,(R Z5555 u107 107),Z1185,Z1185⟩,⟨(R Z2157 u46 46),(R (R Z7162 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3415⟩,⟨⟨Z653,(R Z4843 u78 78),Z653,Z653⟩,⟨Z1472,(R (R (R Z5645 u32 32) u96 96) u115 115),Z1472,Z1472⟩,⟨(R u47 Z2419 47),(R (R Z7467 u64 64) u128 128),(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4016 u78 78) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,(R Z5046 u127 127),Z895,Z895⟩,⟨(R u68 Z1853 68),(R (R Z6685 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2760 53)⟩,⟨⟨Z264,(R (R Z4437 u32 32) u96 96),Z264,Z264⟩,⟨Z1101,(R (R (R Z5343 u32 32) u96 96) u107 107),Z1101,Z1101⟩,⟨Z2013,(R (R Z6970 u64 64) u128 128),Z2013,Z2013⟩,(R (R Z3073 u59 59) u64 64)⟩,⟨⟨Z515,(R Z4646 u127 127),Z515,Z515⟩,⟨(R Z1230 u96 96),(R (R (R Z5595 u32 32) u96 96) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2250,(R (R Z7256 u64 64) u128 128),Z2250,Z2250⟩,Z3469⟩,⟨⟨Z708,(R (R Z4882 u78 78) u127 127),Z708,Z708⟩,⟨Z1518,(R Z5678 u107 107),Z1518,Z1518⟩,⟨(R Z2502 u111 111),(R (R Z7577 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4092,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z966 u115 115),(R (R Z5120 u32 32) u96 96),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u53 Z1891 53),Z6774,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2808 53)⟩,⟨⟨Z328,(R (R (R Z4465 u32 32) u96 96) u127 127),Z328,Z328⟩,⟨Z1123,(R (R Z5387 u107 107) u124 124),Z1123,Z1123⟩,⟨Z2055,Z7038,Z2055,Z2055⟩,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u4 Z564 4),(R (R Z4742 u78 78) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1326,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1326,Z1326⟩,⟨(R Z2320 u46 46),(R Z7339 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3545⟩,⟨⟨(R u47 Z724 47),Z4917,(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1573,(R Z5729 u124 124),Z1573,Z1573⟩,⟨(R (R Z2611 u113 113) u122 122),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4186 u127 127),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R (R Z5191 u124 124) u127 127),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1949 u46 46),Z6840,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2880 u64 64)⟩,⟨⟨(R u68 Z361 68),Z4526,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1161,(R (R Z5514 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2077,(R Z7103 u46 46),Z2077,Z2077⟩,Z3353⟩,⟨⟨Z609,(R (R (R Z4813 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u123 (R u91 Z1387 91) 123),(R u123 (R u91 Z1387 91) 123)⟩,⟨(R u47 Z2403 47),(R (R Z7397 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3596⟩,⟨⟨(R Z757 u111 111),(R (R Z4979 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1726,(R Z5789 u107 107),Z1726,Z1726⟩,⟨Z2680,(R (R Z7758 u64 64) u128 128),Z2680,Z2680⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z823 1),(R Z5017 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1822 4),(R Z5860 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),(R (R Z7822 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4388 u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),Z5262,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1975,Z6902,Z1975,Z1975⟩,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z452,(R Z4594 u107 107),Z452,Z452⟩,⟨(R Z1203 u32 32),(R Z5571 u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2191,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2191,Z2191⟩,Z3424⟩,⟨⟨Z658,(R Z4852 u78 78),Z658,Z658⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R (R Z5649 u32 32) u96 96) u127 127),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u47 Z2425 47),(R (R Z7478 u64 64) u128 128),(R u47 Z2425 47),(R u47 Z2425 47)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4056,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,(R Z5056 u127 127),Z908,Z908⟩,⟨(R u68 Z1860 68),Z6733,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2780 117)⟩,⟨⟨(R Z279 u78 78),(R (R Z4442 u32 32) u96 96),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1107,(R (R Z5350 u32 32) u96 96),Z1107,Z1107⟩,⟨(R Z2025 u111 111),(R Z6997 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u91 Z525 91),(R Z4690 u127 127),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1234 u96 96),(R (R Z5600 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2256,(R (R Z7271 u64 64) u128 128),Z2256,Z2256⟩,Z3488⟩,⟨⟨(R u47 Z712 47),(R (R Z4889 u78 78) u115 115),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1533,(R (R Z5706 u124 124) u127 127),Z1533,Z1533⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7604 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4106,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z5125 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),(R (R Z6792 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2818 53)⟩,⟨⟨Z333,Z4470,Z333,Z333⟩,⟨Z1127,Z5404,Z1127,Z1127⟩,⟨Z2059,Z7058,Z2059,Z2059⟩,(R u47 Z3231 47)⟩,⟨⟨(R u68 Z580 68),(R Z4749 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1337 u89 89) u122 122),(R (R (R Z5617 u32 32) u96 96) u107 107),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R (R Z2345 u111 111) u125 125),Z7357,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,Z3563⟩,⟨⟨Z734,(R Z4927 u106 106),Z734,Z734⟩,⟨(R u91 Z1596 91),(R Z5749 u127 127),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2637 u59 59),(R (R Z7704 u64 64) u128 128),(R Z2637 u59 59),(R Z2637 u59 59)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4220 u107 107),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1015 68),(R Z5225 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1954,(R (R Z6847 u64 64) u128 128),Z1954,Z1954⟩,Z2895⟩,⟨⟨(R u68 Z371 68),(R Z4542 u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1167,(R (R Z5519 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2081,(R (R Z7117 u64 64) u128 128),Z2081,Z2081⟩,Z3373⟩,⟨⟨Z637,(R (R (R Z4827 u32 32) u78 78) u96 96),Z637,Z637⟩,⟨(R (R Z1415 u27 27) u32 32),(R (R (R Z5633 u32 32) u96 96) u115 115),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u47 Z2407 47),(R (R Z7422 u64 64) u128 128),(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3633⟩,⟨⟨Z771,(R (R Z4983 u32 32) u96 96),Z771,Z771⟩,⟨Z1738,(R Z5794 u107 107),Z1738,Z1738⟩,⟨(R (R Z2713 u115 115) u124 124),(R (R Z7775 u64 64) u128 128),(R (R Z2713 u115 115) u124 124),(R (R Z2713 u115 115) u124 124)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z5022 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1831 4),(R (R (R Z5867 u115 115) u124 124) u127 127),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4426 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1082,(R Z5291 u127 127),Z1082,Z1082⟩,⟨Z1984,Z6923,Z1984,Z1984⟩,(R u57 Z2950 57)⟩,⟨⟨Z464,(R (R Z4610 u107 107) u124 124),Z464,Z464⟩,⟨Z1209,(R (R Z5587 u32 32) u96 96),Z1209,Z1209⟩,⟨(R u47 Z2200 47),(R (R Z7187 u64 64) u128 128),(R u47 Z2200 47),(R u47 Z2200 47)⟩,Z3430⟩,⟨⟨Z666,(R (R Z4869 u78 78) u107 107),Z666,Z666⟩,⟨Z1500,(R Z5653 u106 106),Z1500,Z1500⟩,⟨(R u47 Z2461 47),(R (R Z7488 u64 64) u128 128),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3708⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4070 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z916,(R Z5087 u127 127),Z916,Z916⟩,⟨Z1871,Z6743,Z1871,Z1871⟩,(R u117 Z2784 117)⟩,⟨⟨Z302,(R (R Z4453 u32 32) u96 96),Z302,Z302⟩,⟨Z1114,(R Z5364 u107 107),Z1114,Z1114⟩,⟨(R Z2029 u111 111),(R (R Z7015 u64 64) u128 128),(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z548 4),(R Z4718 u127 127),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1288,(R (R Z5604 u32 32) u96 96),Z1288,Z1288⟩,⟨Z2267,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2267,Z2267⟩,Z3498⟩,⟨⟨Z716,(R (R Z4894 u78 78) u115 115),Z716,Z716⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5717 u107 107),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2576,(R (R Z7642 u64 64) u128 128),Z2576,Z2576⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4116,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R Z5147 u127 127),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1914 117),Z6821,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2822 53)⟩,⟨⟨(R u4 Z340 4),(R Z4510 u127 127),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1134,(R Z5414 u127 127),Z1134,Z1134⟩,⟨Z2065,Z7071,Z2065,Z2065⟩,Z3321⟩,⟨⟨(R u68 Z587 68),(R Z4761 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1373 91),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2382,(R (R Z7369 u64 64) u128 128),Z2382,Z2382⟩,Z3583⟩,⟨⟨Z742,(R Z4936 u127 127),Z742,Z742⟩,⟨(R u65 Z1689 65),(R (R (R Z5760 u106 106) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2668,Z2668⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4266,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1961,(R (R Z6862 u64 64) u128 128),Z1961,Z1961⟩,(R Z2906 u128 128)⟩,⟨⟨(R u68 Z378 68),(R Z4551 u127 127),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1176,(R Z5533 u107 107),Z1176,Z1176⟩,⟨(R u57 Z2091 57),(R Z7133 u46 46),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3382⟩,⟨⟨Z641,(R (R (R Z4831 u32 32) u78 78) u96 96),Z641,Z641⟩,⟨(R u91 Z1423 91),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2411 47),Z7439,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3641⟩,⟨⟨(R Z781 u32 32),(R (R Z4987 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R Z1763 u106 106),(R (R Z5813 u107 107) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2717 u115 115) u124 124),(R (R Z7796 u64 64) u128 128),(R (R Z2717 u115 115) u124 124),(R (R Z2717 u115 115) u124 124)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z5034,Z882,Z882⟩,⟨(R u4 Z1837 4),(R (R Z6489 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2756 53),(R (R Z7848 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z249,(R (R (R Z4433 u32 32) u96 96) u107 107),Z249,Z249⟩,⟨Z1093,Z5333,Z1093,Z1093⟩,⟨(R u47 Z1995 47),Z6941,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2954 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4622,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1218,(R (R Z5591 u32 32) u96 96),Z1218,Z1218⟩,⟨Z2243,(R (R Z7226 u64 64) u128 128),Z2243,Z2243⟩,Z3446⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4875 u78 78) u107 107) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1508,(R (R Z5669 u106 106) u124 124),Z1508,Z1508⟩,⟨Z2493,(R (R Z7530 u64 64) u128 128),Z2493,Z2493⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4080,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z941 u27 27),(R (R Z5116 u32 32) u96 96),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u53 Z1883 53),Z6753,(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 Z2788 117)⟩,⟨⟨Z315,(R (R (R Z4458 u32 32) u96 96) u124 124),Z315,Z315⟩,⟨Z1118,(R Z5376 u106 106),Z1118,Z1118⟩,⟨Z2038,(R (R Z7026 u64 64) u128 128),Z2038,Z2038⟩,(R Z3183 u46 46)⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1305,(R (R (R (R Z5608 u32 32) u96 96) u106 106) u107 107),Z1305,Z1305⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R Z7303 u46 46),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,Z3527⟩,⟨⟨(R u47 Z720 47),(R (R Z4900 u78 78) u127 127),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1553,(R (R Z5722 u107 107) u124 124),Z1553,Z1553⟩,⟨Z2602,(R (R Z7666 u64 64) u128 128),Z2602,Z2602⟩,Z3757⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4140 u32 32) u96 96),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z999 68),Z5168,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1940,Z6831,Z1940,Z1940⟩,Z2859⟩,⟨⟨(R u4 Z347 4),(R Z4518 u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1146,(R (R Z5510 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2070,Z7085,Z2070,Z2070⟩,Z3337⟩,⟨⟨Z595,(R (R (R Z4786 u32 32) u78 78) u96 96),Z595,Z595⟩,⟨(R u123 (R u91 Z1377 91) 123),(R (R Z5625 u32 32) u96 96),(R u123 (R u91 Z1377 91) 123),(R u123 (R u91 Z1377 91) 123)⟩,⟨(R Z2398 u78 78),(R (R Z7387 u64 64) u128 128),(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3591⟩,⟨⟨(R Z753 u111 111),Z4950,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1712,(R (R (R Z5782 u106 106) u115 115) u127 127),Z1712,Z1712⟩,⟨Z2674,(R Z7750 u46 46),Z2674,Z2674⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4286,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1041 53),(R (R (R Z5242 u32 32) u96 96) u115 115),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1966,(R Z6874 u46 46),Z1966,Z1966⟩,(R Z2910 u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4566 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1180,(R Z5539 u124 124),Z1180,Z1180⟩,⟨(R u57 Z2102 57),Z7152,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3388⟩,⟨⟨(R Z647 u78 78),(R (R (R (R Z4835 u32 32) u78 78) u96 96) u124 124),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1459,(R (R Z5641 u32 32) u96 96),Z1459,Z1459⟩,⟨(R u47 Z2415 47),(R Z7449 u46 46),(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3647⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4992 u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,Z5824,Z1782,Z1782⟩,⟨(R u53 Z2726 53),Z7806,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z5004,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1815 u107 107) u115 115),(R Z5855 u115 115),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u53 Z2736 53),(R (R Z7817 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4380,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),Z5247,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1972,(R (R Z6883 u64 64) u128 128),Z1972,Z1972⟩,(R u57 Z2926 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4588 u106 106) u127 127),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1186,(R (R Z5556 u107 107) u124 124),Z1186,Z1186⟩,⟨(R Z2159 u46 46),(R Z7163 u46 46),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3417⟩,⟨⟨Z654,(R (R Z4848 u78 78) u127 127),Z654,Z654⟩,⟨Z1476,(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),Z1476,Z1476⟩,⟨(R u47 Z2420 47),(R Z7470 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4023 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z897,(R (R Z5050 u115 115) u127 127),Z897,Z897⟩,⟨(R u68 Z1854 68),(R (R Z6730 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2761 53)⟩,⟨⟨(R Z275 u78 78),(R (R Z4438 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1103,(R (R Z5344 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2016,(R (R Z6981 u64 64) u128 128),Z2016,Z2016⟩,(R (R Z3074 u59 59) u64 64)⟩,⟨⟨(R Z517 u27 27),Z4650,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1231,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1231,Z1231⟩,⟨Z2252,(R Z7261 u46 46),Z2252,Z2252⟩,Z3470⟩,⟨⟨(R u47 Z709 47),(R (R Z4884 u78 78) u115 115),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1519,(R Z5686 u127 127),Z1519,Z1519⟩,⟨(R (R Z2503 u111 111) u128 128),(R (R Z7587 u64 64) u128 128),(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4094,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z970,(R (R Z5121 u32 32) u96 96),Z970,Z970⟩,⟨(R u117 Z1900 117),(R Z6775 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2809 53)⟩,⟨⟨Z329,(R (R (R Z4466 u32 32) u96 96) u127 127),Z329,Z329⟩,⟨Z1124,(R (R Z5389 u107 107) u127 127),Z1124,Z1124⟩,⟨Z2056,Z7048,Z2056,Z2056⟩,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u4 Z566 4),(R Z4744 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1328,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1328,Z1328⟩,⟨Z2330,(R (R Z7342 u64 64) u128 128),Z2330,Z2330⟩,Z3547⟩,⟨⟨(R u47 Z725 47),(R Z4920 u127 127),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u91 Z1590 91),(R Z5731 u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2623,(R (R Z7687 u64 64) u128 128),Z2623,Z2623⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4202 u32 32) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R Z5195 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1950 u46 46),Z6842,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u68 Z365 68),Z4530,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1162,(R (R (R Z5516 u32 32) u96 96) u115 115),Z1162,Z1162⟩,⟨Z2078,(R (R Z7106 u64 64) u128 128),Z2078,Z2078⟩,Z3355⟩,⟨⟨Z615,(R Z4819 u78 78),Z615,Z615⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5630 u32 32) u96 96),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u47 Z2404 47),(R Z7407 u46 46),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3613⟩,⟨⟨Z758,(R (R Z4980 u32 32) u96 96),Z758,Z758⟩,⟨Z1729,(R (R Z5791 u107 107) u115 115),Z1729,Z1729⟩,⟨Z2684,(R (R Z7762 u64 64) u128 128),Z2684,Z2684⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z825 1),(R Z5019 u106 106),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u4 Z1825 4),(R (R Z5861 u124 124) u127 127),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2744 117),(R (R Z7826 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4408,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),(R Z5267 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1976,Z6907,Z1976,Z1976⟩,(R u57 Z2947 57)⟩,⟨⟨Z459,(R Z4598 u107 107),Z459,Z459⟩,⟨Z1205,(R Z5576 u127 127),Z1205,Z1205⟩,⟨(R u47 Z2194 47),(R (R Z7172 u64 64) u128 128),(R u47 Z2194 47),(R u47 Z2194 47)⟩,Z3425⟩,⟨⟨Z660,(R (R Z4858 u78 78) u127 127),Z660,Z660⟩,⟨(R Z1497 u125 125),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u47 Z2426 47),(R Z7479 u46 46),(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4058,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z911,(R (R Z5060 u32 32) u96 96),Z911,Z911⟩,⟨(R u68 Z1862 68),Z6734,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2781 117)⟩,⟨⟨(R Z280 u78 78),(R (R Z4443 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1108,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1108,Z1108⟩,⟨Z2026,(R (R Z7000 u64 64) u128 128),Z2026,Z2026⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u91 Z531 91),(R Z4692 u127 127),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u57 Z1242 57),(R (R Z5601 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2258,(R (R Z7277 u64 64) u128 128),Z2258,Z2258⟩,Z3489⟩,⟨⟨Z713,(R Z4890 u78 78),Z713,Z713⟩,⟨Z1535,(R (R Z5708 u106 106) u107 107),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7617 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4108,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z5126 u32 32) u96 96) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),(R (R Z6805 u64 64) u128 128),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2819 53)⟩,⟨⟨Z334,(R Z4478 u107 107),Z334,Z334⟩,⟨Z1128,(R Z5405 u124 124),Z1128,Z1128⟩,⟨Z2061,(R Z7064 u46 46),Z2061,Z2061⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R Z4750 u78 78) u127 127),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R (R Z5618 u32 32) u96 96) u107 107),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R Z7358 u46 46),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩,Z3570⟩,⟨⟨Z736,(R Z4928 u107 107),Z736,Z736⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5751 u124 124) u127 127),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2639 u59 59),(R (R Z7711 u64 64) u128 128),(R Z2639 u59 59),(R Z2639 u59 59)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4240,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1016 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1955,(R (R Z6855 u64 64) u128 128),Z1955,Z1955⟩,Z2897⟩,⟨⟨(R u68 Z372 68),Z4546,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1169,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1169,Z1169⟩,⟨Z2082,Z7123,Z2082,Z2082⟩,Z3375⟩,⟨⟨Z638,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z638,Z638⟩,⟨(R Z1418 u27 27),(R (R Z5634 u32 32) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u47 Z2408 47),Z7424,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3635⟩,⟨⟨Z773,(R (R Z4984 u32 32) u96 96),Z773,Z773⟩,⟨(R Z1760 u106 106),(R (R Z5795 u107 107) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2714 u115 115) u124 124),(R (R Z7786 u64 64) u128 128),(R (R Z2714 u115 115) u124 124),(R (R Z2714 u115 115) u124 124)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z5027 u107 107),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u4 Z1833 4),Z5981,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2753,(R (R Z7842 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨Z228,(R (R Z4428 u32 32) u96 96),Z228,Z228⟩,⟨Z1087,(R Z5309 u127 127),Z1087,Z1087⟩,⟨(R u47 Z1985 47),Z6927,(R u47 Z1985 47),(R u47 Z1985 47)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z487 u78 78),(R Z4614 u107 107),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1211,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1211,Z1211⟩,⟨(R u47 Z2207 47),Z7197,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3441⟩,⟨⟨Z669,(R (R (R Z4871 u78 78) u107 107) u115 115),Z669,Z669⟩,⟨Z1505,Z5655,Z1505,Z1505⟩,⟨(R u47 Z2463 47),(R (R Z7511 u64 64) u128 128),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4072 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R (R Z5102 u32 32) u96 96),Z917,Z917⟩,⟨(R u53 Z1874 53),(R Z6744 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2785 117)⟩,⟨⟨Z303,(R (R Z4454 u32 32) u96 96),Z303,Z303⟩,⟨Z1115,Z5366,Z1115,Z1115⟩,⟨Z2030,(R Z7018 u46 46),Z2030,Z2030⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z551 4),(R Z4720 u127 127),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1291,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1291,Z1291⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R Z7292 u64 64) u128 128),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,Z3500⟩,⟨⟨Z717,(R (R (R Z4895 u78 78) u115 115) u124 124),Z717,Z717⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5718 u107 107),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2581,(R Z7648 u46 46),Z2581,Z2581⟩,Z3750⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4118 u127 127),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R Z5148 u106 106) u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1924,Z6823,Z1924,Z1924⟩,(R u117 Z2835 117)⟩,⟨⟨(R u4 Z341 4),(R Z4514 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1135,(R (R Z5416 u124 124) u127 127),Z1135,Z1135⟩,⟨Z2066,Z7077,Z2066,Z2066⟩,Z3325⟩,⟨⟨(R u68 Z589 68),(R (R Z4767 u78 78) u127 127),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u123 (R u91 Z1374 91) 123),(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),(R u123 (R u91 Z1374 91) 123),(R u123 (R u91 Z1374 91) 123)⟩,⟨Z2388,(R (R Z7376 u64 64) u128 128),Z2388,Z2388⟩,Z3585⟩,⟨⟨Z743,(R (R Z4939 u32 32) u96 96),Z743,Z743⟩,⟨(R u65 Z1692 65),(R Z5764 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R (R Z7732 u64 64) u128 128),Z2671,Z2671⟩,Z3808⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4274 u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u53 Z1036 53),(R (R Z5239 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1963,Z6864,Z1963,Z1963⟩,(R Z2907 u128 128)⟩,⟨⟨(R u68 Z379 68),(R (R Z4554 u106 106) u107 107),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1177,Z5534,Z1177,Z1177⟩,⟨(R u57 Z2093 57),(R (R Z7136 u64 64) u128 128),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3384⟩,⟨⟨Z644,(R (R (R Z4832 u32 32) u78 78) u96 96),Z644,Z644⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R (R Z5638 u32 32) u96 96) u115 115),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u47 Z2412 47),(R Z7440 u46 46),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3642⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4988 u32 32) u96 96) u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1764 u106 106),(R (R (R Z5815 u107 107) u124 124) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2718 u124 124),Z7797,(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z885,(R Z5035 u127 127),Z885,Z885⟩,⟨(R u4 Z1838 4),(R (R Z6491 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2757 53),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z250,(R (R (R Z4434 u32 32) u96 96) u107 107),Z250,Z250⟩,⟨Z1098,(R Z5339 u127 127),Z1098,Z1098⟩,⟨Z2007,(R Z6942 u46 46),Z2007,Z2007⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4626,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1221,(R (R Z5592 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2245,(R (R Z7237 u64 64) u128 128),Z2245,Z2245⟩,Z3451⟩,⟨⟨Z705,(R Z4876 u78 78),Z705,Z705⟩,⟨Z1509,(R (R Z5671 u106 106) u127 127),Z1509,Z1509⟩,⟨Z2495,(R (R Z7560 u64 64) u128 128),Z2495,Z2495⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4082 u106 106),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z942 u27 27),(R (R (R Z5117 u32 32) u96 96) u106 106),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u53 Z1885 53),Z6754,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2789 117)⟩,⟨⟨Z316,(R (R (R Z4459 u32 32) u96 96) u124 124),Z316,Z316⟩,⟨Z1119,(R (R Z5379 u106 106) u124 124),Z1119,Z1119⟩,⟨Z2042,(R (R Z7030 u64 64) u128 128),Z2042,Z2042⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u4 Z560 4),(R Z4739 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1310,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1310,Z1310⟩,⟨(R (R Z2293 u107 107) u124 124),(R (R Z7306 u64 64) u128 128),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3530⟩,⟨⟨(R u47 Z721 47),(R (R (R Z4902 u78 78) u124 124) u127 127),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1567,(R (R Z5724 u107 107) u127 127),Z1567,Z1567⟩,⟨(R (R Z2607 u113 113) u122 122),(R (R Z7672 u64 64) u128 128),(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4142,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u68 Z1002 68),(R Z5177 u127 127),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1945 u46 46),Z6833,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2865⟩,⟨⟨(R u4 Z351 4),(R Z4519 u107 107),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1156,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1156,Z1156⟩,⟨Z2072,Z7087,Z2072,Z2072⟩,Z3341⟩,⟨⟨Z599,(R Z4787 u78 78),Z599,Z599⟩,⟨(R u91 Z1384 91),(R (R Z5626 u32 32) u96 96),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z7388 u46 46),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3593⟩,⟨⟨(R Z754 u111 111),(R Z4951 u127 127),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1718,(R (R Z5783 u106 106) u124 124),Z1718,Z1718⟩,⟨Z2675,(R (R Z7753 u64 64) u128 128),Z2675,Z2675⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4309 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1043 53),(R (R Z5243 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1967,Z6876,Z1967,Z1967⟩,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4576 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1181,(R Z5541 u127 127),Z1181,Z1181⟩,⟨Z2140,(R Z7154 u46 46),Z2140,Z2140⟩,Z3390⟩,⟨⟨(R Z648 u78 78),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1469,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1469,Z1469⟩,⟨(R u47 Z2416 47),(R (R Z7452 u64 64) u128 128),(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3651⟩,⟨⟨(R Z806 u78 78),(R Z4993 u107 107),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1787,(R (R Z5831 u115 115) u127 127),Z1787,Z1787⟩,⟨(R u53 Z2729 53),Z7810,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),Z5005,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z5856 u115 115) u127 127),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u117 Z2737 117),Z7818,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4382 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),(R Z5258 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1973,Z6892,Z1973,Z1973⟩,(R u57 Z2927 57)⟩,⟨⟨Z440,(R Z4590 u107 107),Z440,Z440⟩,⟨Z1189,(R (R Z5558 u107 107) u127 127),Z1189,Z1189⟩,⟨Z2160,(R (R Z7166 u64 64) u128 128),Z2160,Z2160⟩,Z3420⟩,⟨⟨Z655,(R (R Z4850 u78 78) u107 107),Z655,Z655⟩,⟨Z1481,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1481,Z1481⟩,⟨(R u47 Z2421 47),(R (R Z7473 u64 64) u128 128),(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4046 u78 78) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z899,(R Z5053 u127 127),Z899,Z899⟩,⟨(R u68 Z1857 68),Z6731,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2762 53)⟩,⟨⟨(R Z276 u78 78),(R (R Z4439 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1104,(R (R Z5345 u32 32) u96 96),Z1104,Z1104⟩,⟨Z2022,Z6987,Z2022,Z2022⟩,(R (R Z3075 u59 59) u64 64)⟩,⟨⟨(R Z518 u27 27),Z4652,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R Z1232 u96 96),(R (R (R Z5598 u32 32) u96 96) u106 106),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2253,(R (R Z7264 u64 64) u128 128),Z2253,Z2253⟩,Z3471⟩,⟨⟨Z710,(R Z4885 u78 78),Z710,Z710⟩,⟨Z1520,(R (R Z5701 u115 115) u127 127),Z1520,Z1520⟩,⟨(R (R Z2504 u111 111) u128 128),(R Z7593 u46 46),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4098,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z973 4),(R (R Z5123 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),(R (R Z6778 u64 64) u128 128),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2810 53)⟩,⟨⟨Z330,(R (R (R Z4467 u32 32) u96 96) u127 127),Z330,Z330⟩,⟨Z1125,Z5393,Z1125,Z1125⟩,⟨Z2057,(R Z7049 u46 46),Z2057,Z2057⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u68 Z574 68),(R (R Z4746 u78 78) u115 115),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1331,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1331,Z1331⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),(R Z7349 u46 46),(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩,Z3548⟩,⟨⟨Z732,Z4921,Z732,Z732⟩,⟨(R u91 Z1591 91),(R Z5737 u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2634 u59 59),(R Z7693 u46 46),(R Z2634 u59 59),(R Z2634 u59 59)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4204 u32 32) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1012 68),Z5201,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1951,Z6843,Z1951,Z1951⟩,(R Z2883 u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4534 u115 115),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1163,(R (R Z5517 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2079,Z7108,Z2079,Z2079⟩,Z3357⟩,⟨⟨Z620,(R (R Z4825 u78 78) u127 127),Z620,Z620⟩,⟨Z1394,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1394,Z1394⟩,⟨(R u47 Z2405 47),(R (R Z7410 u64 64) u128 128),(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3620⟩,⟨⟨Z760,(R (R (R Z4981 u32 32) u96 96) u106 106),Z760,Z760⟩,⟨Z1734,(R Z5792 u107 107),Z1734,Z1734⟩,⟨Z2704,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2704,Z2704⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R (R Z5020 u106 106) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1827 4),(R (R Z5865 u115 115) u127 127),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2745 117),(R Z7828 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4420 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1070,(R Z5279 u107 107),Z1070,Z1070⟩,⟨Z1977,(R (R Z6916 u64 64) u128 128),Z1977,Z1977⟩,(R u57 Z2948 57)⟩,⟨⟨Z461,(R (R Z4602 u107 107) u115 115),Z461,Z461⟩,⟨(R Z1207 u32 32),(R Z5583 u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u47 Z2196 47),Z7173,(R u47 Z2196 47),(R u47 Z2196 47)⟩,Z3427⟩,⟨⟨Z663,(R (R (R Z4867 u78 78) u106 106) u127 127),Z663,Z663⟩,⟨(R (R Z1498 u89 89) u125 125),(R (R (R (R Z5651 u32 32) u96 96) u124 124) u127 127),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2454,(R (R Z7482 u64 64) u128 128),Z2454,Z2454⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4068,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,(R (R Z5075 u32 32) u96 96),Z913,Z913⟩,⟨(R u68 Z1863 68),Z6736,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2782 117)⟩,⟨⟨Z281,(R (R Z4446 u32 32) u96 96),Z281,Z281⟩,⟨Z1110,Z5359,Z1110,Z1110⟩,⟨(R Z2027 u111 111),Z7004,(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R Z541 u107 107),(R (R Z4706 u115 115) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u57 Z1253 57),(R (R Z5602 u32 32) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2264,(R (R Z7282 u64 64) u128 128),Z2264,Z2264⟩,Z3491⟩,⟨⟨(R u47 Z714 47),(R (R Z4891 u78 78) u124 124),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1544,(R Z5713 u106 106),Z1544,Z1544⟩,⟨Z2560,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4110 u124 124),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z982 4),(R Z5135 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),(R (R Z6817 u64 64) u128 128),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u4 Z335 4),Z4482,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1129,(R Z5407 u127 127),Z1129,Z1129⟩,⟨Z2062,(R (R Z7067 u64 64) u128 128),Z2062,Z2062⟩,Z3317⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1339 u89 89) u122 122),(R (R (R Z5619 u32 32) u96 96) u107 107),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2376,(R (R Z7361 u64 64) u128 128),Z2376,Z2376⟩,Z3581⟩,⟨⟨Z737,(R Z4934 u124 124),Z737,Z737⟩,⟨Z1659,(R (R Z5757 u106 106) u107 107),Z1659,Z1659⟩,⟨Z2666,(R (R Z7722 u64 64) u128 128),Z2666,Z2666⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4252 u127 127),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1023,(R (R Z5236 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1957,Z6856,Z1957,Z1957⟩,Z2901⟩,⟨⟨(R u68 Z373 68),(R Z4549 u127 127),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1174,Z5521,Z1174,Z1174⟩,⟨(R u57 Z2086 57),(R (R Z7127 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3376⟩,⟨⟨Z639,(R (R (R (R Z4829 u32 32) u78 78) u96 96) u107 107),Z639,Z639⟩,⟨(R Z1420 u32 32),(R (R (R Z5635 u32 32) u96 96) u124 124),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2409 47),(R Z7430 u46 46),(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3637⟩,⟨⟨(R Z779 u32 32),(R (R Z4985 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1761,(R (R Z5801 u107 107) u127 127),Z1761,Z1761⟩,⟨(R Z2715 u115 115),(R (R Z7790 u64 64) u128 128),(R Z2715 u115 115),(R Z2715 u115 115)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R (R Z5028 u107 107) u127 127),Z864,Z864⟩,⟨(R u4 Z1834 4),Z6149,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2754 53),(R Z7844 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z243,(R (R (R Z4430 u32 32) u96 96) u106 106),Z243,Z243⟩,⟨Z1088,(R (R Z5327 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u47 Z1986 47),(R (R Z6931 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u57 Z2952 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4616 u107 107),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1212,(R (R (R Z5589 u32 32) u96 96) u107 107),Z1212,Z1212⟩,⟨(R Z2213 u59 59),(R Z7198 u46 46),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3443⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4873 u78 78) u107 107) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1506,(R Z5662 u127 127),Z1506,Z1506⟩,⟨Z2472,(R (R Z7521 u64 64) u128 128),Z2472,Z2472⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4074,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z938 u27 27),(R Z5114 u127 127),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u53 Z1879 53),(R (R Z6747 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2786 117)⟩,⟨⟨Z304,(R (R Z4455 u32 32) u96 96),Z304,Z304⟩,⟨Z1116,Z5369,Z1116,Z1116⟩,⟨Z2032,(R (R Z7021 u64 64) u128 128),Z2032,Z2032⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z4727 u124 124) u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1300,(R (R Z5606 u32 32) u96 96),Z1300,Z1300⟩,⟨(R (R Z2290 u106 106) u107 107),Z7298,(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,Z3501⟩,⟨⟨(R u47 Z718 47),(R (R (R Z4897 u78 78) u115 115) u127 127),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨(R Z1551 u78 78),(R (R Z5720 u107 107) u115 115),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2582,(R (R Z7651 u64 64) u128 128),Z2582,Z2582⟩,Z3754⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4120 u127 127),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R (R Z5154 u106 106) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1928,Z6824,Z1928,Z1928⟩,(R u117 Z2836 117)⟩,⟨⟨(R u4 Z345 4),(R Z4516 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1137,(R Z5417 u127 127),Z1137,Z1137⟩,⟨Z2067,(R Z7078 u46 46),Z2067,Z2067⟩,Z3331⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1375 91),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z7379 u46 46),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,Z3586⟩,⟨⟨Z745,Z4945,Z745,Z745⟩,⟨(R u65 Z1698 65),(R (R Z5767 u106 106) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R (R Z7740 u64 64) u128 128),Z2672,Z2672⟩,Z3809⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4278 u107 107),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1038 53),(R (R Z5240 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1964,(R (R Z6868 u64 64) u128 128),Z1964,Z1964⟩,Z2908⟩,⟨⟨Z387,(R (R Z4556 u106 106) u107 107),Z387,Z387⟩,⟨Z1178,Z5536,Z1178,Z1178⟩,⟨(R u57 Z2095 57),(R (R Z7144 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3385⟩,⟨⟨Z645,(R (R (R (R Z4833 u32 32) u78 78) u96 96) u115 115),Z645,Z645⟩,⟨Z1447,(R (R Z5639 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u47 Z2413 47),(R (R Z7443 u64 64) u128 128),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3644⟩,⟨⟨Z791,(R (R Z4989 u32 32) u96 96),Z791,Z791⟩,⟨Z1765,(R (R Z5816 u107 107) u127 127),Z1765,Z1765⟩,⟨(R u53 Z2724 53),Z7801,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4013 u78 78) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z887,(R Z5041 u127 127),Z887,Z887⟩,⟨(R u68 Z1848 68),(R (R Z6669 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2758 53)⟩,⟨⟨Z251,(R (R (R Z4435 u32 32) u96 96) u107 107),Z251,Z251⟩,⟨Z1099,(R (R Z5340 u32 32) u96 96),Z1099,Z1099⟩,⟨Z2009,(R (R Z6945 u64 64) u128 128),Z2009,Z2009⟩,(R u57 Z2956 57)⟩,⟨⟨Z493,(R Z4630 u115 115),Z493,Z493⟩,⟨Z1224,(R (R (R Z5593 u32 32) u96 96) u115 115),Z1224,Z1224⟩,⟨Z2247,(R (R Z7247 u64 64) u128 128),Z2247,Z2247⟩,Z3455⟩,⟨⟨Z706,(R (R Z4878 u78 78) u115 115),Z706,Z706⟩,⟨Z1510,(R Z5676 u107 107),Z1510,Z1510⟩,⟨Z2498,(R (R (R Z7563 u46 46) u64 64) u128 128),Z2498,Z2498⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4086 u107 107),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u91 Z948 91),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u53 Z1887 53),Z6759,(R u53 Z1887 53),(R u53 Z1887 53)⟩,Z2806⟩,⟨⟨Z317,(R (R Z4462 u32 32) u96 96),Z317,Z317⟩,⟨Z1120,(R (R Z5381 u106 106) u127 127),Z1120,Z1120⟩,⟨Z2044,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2044,Z2044⟩,Z3204⟩,⟨⟨(R u4 Z561 4),(R Z4740 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1313,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1313,Z1313⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7319 u64 64) u128 128),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3531⟩,⟨⟨Z722,(R (R Z4903 u78 78) u127 127),Z722,Z722⟩,⟨Z1568,Z5725,Z1568,Z1568⟩,⟨(R (R Z2608 u113 113) u122 122),(R (R Z7677 u64 64) u128 128),(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4146,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z1004 68),(R (R Z5186 u115 115) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1946 u46 46),Z6834,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2869⟩,⟨⟨(R u4 Z352 4),(R Z4520 u107 107),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1158,(R (R (R Z5512 u32 32) u96 96) u107 107),Z1158,Z1158⟩,⟨Z2073,(R Z7091 u46 46),Z2073,Z2073⟩,Z3351⟩,⟨⟨Z602,(R Z4792 u78 78),Z602,Z602⟩,⟨(R u123 (R u91 Z1385 91) 123),(R (R (R Z5627 u32 32) u96 96) u115 115),(R u123 (R u91 Z1385 91) 123),(R u123 (R u91 Z1385 91) 123)⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R Z7391 u64 64) u128 128),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,Z3594⟩,⟨⟨(R Z755 u111 111),(R (R Z4966 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1723,(R (R Z5785 u106 106) u127 127),Z1723,Z1723⟩,⟨Z2677,Z7754,Z2677,Z2677⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4311 u127 127),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u117 Z1053 117),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1968,(R (R Z6877 u64 64) u128 128),Z1968,Z1968⟩,(R u57 Z2916 57)⟩,⟨⟨(R u65 Z415 65),(R (R Z4578 u106 106) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R (R Z5548 u106 106) u124 124),Z1182,Z1182⟩,⟨Z2151,(R (R Z7157 u64 64) u128 128),Z2151,Z2151⟩,Z3412⟩,⟨⟨(R Z649 u78 78),(R (R (R (R Z4837 u32 32) u78 78) u96 96) u127 127),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1470,(R (R (R Z5643 u32 32) u96 96) u115 115),Z1470,Z1470⟩,⟨(R u47 Z2417 47),Z7456,(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3671⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z4998,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1788,(R (R Z5836 u124 124) u127 127),Z1788,Z1788⟩,⟨(R u53 Z2731 53),(R (R Z7811 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5011 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1818,(R Z5859 u127 127),Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z7819 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4386 u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R Z5259 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1974,(R (R Z6900 u64 64) u128 128),Z1974,Z1974⟩,(R u57 Z2928 57)⟩,⟨⟨Z446,(R Z4592 u107 107),Z446,Z446⟩,⟨Z1192,(R Z5565 u127 127),Z1192,Z1192⟩,⟨(R Z2161 u46 46),(R Z7168 u46 46),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3422⟩,⟨⟨Z657,(R Z4851 u78 78),Z657,Z657⟩,⟨(R (R Z1495 u89 89) u125 125),(R (R Z5648 u32 32) u96 96),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u47 Z2423 47),(R Z7475 u46 46),(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4047 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z901,(R (R Z5055 u124 124) u127 127),Z901,Z901⟩,⟨(R u68 Z1859 68),Z6732,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2763 53)⟩,⟨⟨Z277,(R (R Z4440 u32 32) u96 96),Z277,Z277⟩,⟨Z1105,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1105,Z1105⟩,⟨(R Z2024 u111 111),(R (R Z6991 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z519 u27 27),(R Z4670 u127 127),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1233 u96 96),(R (R (R Z5599 u32 32) u96 96) u107 107),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2254,Z7270,Z2254,Z2254⟩,Z3472⟩,⟨⟨Z711,(R (R Z4888 u78 78) u127 127),Z711,Z711⟩,⟨Z1531,(R Z5704 u127 127),Z1531,Z1531⟩,⟨(R (R Z2505 u111 111) u128 128),(R (R Z7596 u64 64) u128 128),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4102 u115 115),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z976 4),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1905 117),Z6781,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2817 53)⟩,⟨⟨Z332,(R (R (R Z4468 u32 32) u96 96) u127 127),Z332,Z332⟩,⟨Z1126,(R Z5402 u127 127),Z1126,Z1126⟩,⟨Z2058,(R (R Z7052 u64 64) u128 128),Z2058,Z2058⟩,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u68 Z577 68),(R (R Z4748 u78 78) u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R (R (R Z5616 u32 32) u96 96) u106 106) u127 127),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R Z7352 u64 64) u128 128),(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩,Z3550⟩,⟨⟨Z733,(R (R Z4924 u32 32) u96 96),Z733,Z733⟩,⟨Z1593,(R (R Z5746 u115 115) u127 127),Z1593,Z1593⟩,⟨(R Z2635 u59 59),(R (R Z7696 u64 64) u128 128),(R Z2635 u59 59),(R Z2635 u59 59)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4214 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1013 68),(R (R Z5222 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1952,(R Z6844 u46 46),Z1952,Z1952⟩,Z2892⟩,⟨⟨(R u68 Z367 68),Z4538,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1165,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1165,Z1165⟩,⟨Z2080,(R Z7114 u46 46),Z2080,Z2080⟩,Z3359⟩,⟨⟨Z621,(R (R (R Z4826 u32 32) u78 78) u96 96),Z621,Z621⟩,⟨Z1409,(R (R Z5632 u32 32) u96 96),Z1409,Z1409⟩,⟨(R u47 Z2406 47),(R Z7419 u46 46),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3632⟩,⟨⟨Z762,(R (R (R Z4982 u32 32) u96 96) u107 107),Z762,Z762⟩,⟨Z1735,(R (R Z5793 u107 107) u124 124),Z1735,Z1735⟩,⟨Z2705,(R (R Z7768 u64 64) u128 128),Z2705,Z2705⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z5021 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1828 4),(R (R Z5866 u115 115) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2751 117),(R (R Z7836 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4422 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1076,(R (R Z5284 u107 107) u127 127),Z1076,Z1076⟩,⟨(R u47 Z1982 47),Z6917,(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u57 Z2949 57)⟩,⟨⟨Z462,(R Z4606 u107 107),Z462,Z462⟩,⟨(R Z1208 u32 32),(R Z5586 u127 127),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2198,(R Z7184 u46 46),Z2198,Z2198⟩,Z3428⟩,⟨⟨Z664,(R (R Z4868 u78 78) u107 107),Z664,Z664⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z5652 u32 32) u96 96) u127 127),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u47 Z2459 47),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4069 u32 32) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,Z5084,Z914,Z914⟩,⟨(R u68 Z1864 68),Z6742,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2783 117)⟩,⟨⟨Z301,(R (R (R Z4450 u32 32) u96 96) u115 115),Z301,Z301⟩,⟨Z1113,(R Z5362 u127 127),Z1113,Z1113⟩,⟨(R Z2028 u111 111),(R (R Z7008 u64 64) u128 128),(R Z2028 u111 111),(R Z2028 u111 111)⟩,Z3158⟩,⟨⟨Z546,Z4716,Z546,Z546⟩,⟨(R u57 Z1254 57),(R (R (R Z5603 u32 32) u96 96) u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2266,(R (R Z7286 u64 64) u128 128),Z2266,Z2266⟩,Z3495⟩,⟨⟨(R u47 Z715 47),(R (R Z4893 u78 78) u127 127),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5716 u106 106) u127 127),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2573,(R (R Z7632 u64 64) u128 128),Z2573,Z2573⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4114,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z984 4),Z5140,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z6819,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2821 53)⟩,⟨⟨(R u4 Z339 4),Z4486,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1130,(R (R Z5411 u115 115) u127 127),Z1130,Z1130⟩,⟨Z2064,Z7070,Z2064,Z2064⟩,Z3319⟩,⟨⟨(R u68 Z586 68),(R Z4756 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1372 91),(R (R (R (R Z5620 u32 32) u96 96) u107 107) u115 115),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2377,Z7365,Z2377,Z2377⟩,Z3582⟩,⟨⟨Z739,Z4935,Z739,Z739⟩,⟨(R u1 Z1663 1),(R (R (R Z5758 u106 106) u107 107) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R (R Z7726 u64 64) u128 128),Z2667,Z2667⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4262 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1959,Z6858,Z1959,Z1959⟩,Z2904⟩,⟨⟨(R u68 Z377 68),(R Z4550 u127 127),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1175,(R Z5532 u106 106),Z1175,Z1175⟩,⟨(R u57 Z2089 57),Z7132,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380⟩,⟨⟨Z640,(R (R (R Z4830 u32 32) u78 78) u96 96),Z640,Z640⟩,⟨(R u91 Z1422 91),(R (R Z5636 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2410 47),(R (R Z7433 u64 64) u128 128),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3639⟩,⟨⟨Z780,(R (R (R Z4986 u32 32) u96 96) u115 115),Z780,Z780⟩,⟨(R Z1762 u106 106),(R Z5812 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2716 u115 115) u124 124),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z879,Z5029,Z879,Z879⟩,⟨(R u4 Z1836 4),(R Z6153 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2755 53),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z248,(R (R (R Z4432 u32 32) u96 96) u106 106),Z248,Z248⟩,⟨Z1090,Z5329,Z1090,Z1090⟩,⟨(R u47 Z1988 47),Z6937,(R u47 Z1988 47),(R u47 Z1988 47)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z490 u106 106),(R (R Z4618 u107 107) u127 127),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1215,(R (R Z5590 u32 32) u96 96),Z1215,Z1215⟩,⟨Z2242,(R (R Z7201 u64 64) u128 128),Z2242,Z2242⟩,Z3445⟩,⟨⟨(R Z676 u46 46),(R (R Z4874 u78 78) u107 107),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1507,(R (R Z5663 u106 106) u107 107),Z1507,Z1507⟩,⟨Z2491,(R Z7527 u46 46),Z2491,Z2491⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4078,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z940,(R (R Z5115 u32 32) u96 96),Z940,Z940⟩,⟨(R u53 Z1881 53),Z6752,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2787 117)⟩,⟨⟨Z306,(R (R (R Z4457 u32 32) u96 96) u124 124),Z306,Z306⟩,⟨Z1117,(R Z5372 u127 127),Z1117,Z1117⟩,⟨Z2033,(R Z7023 u46 46),Z2033,Z2033⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z555 4),(R Z4732 u127 127),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1302,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1302,Z1302⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),Z7302,(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,Z3505⟩,⟨⟨Z719,(R (R Z4898 u78 78) u124 124),Z719,Z719⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5721 u107 107),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2585,(R (R Z7659 u64 64) u128 128),Z2585,Z2585⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4138 u32 32) u96 96),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R (R Z5162 u107 107) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1937,(R (R Z6828 u64 64) u128 128),Z1937,Z1937⟩,(R u117 Z2848 117)⟩,⟨⟨(R u4 Z346 4),(R Z4517 u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1140,(R (R Z5509 u32 32) u96 96),Z1140,Z1140⟩,⟨Z2068,(R (R Z7081 u64 64) u128 128),Z2068,Z2068⟩,Z3333⟩,⟨⟨(R u68 Z592 68),(R Z4777 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u123 (R u91 Z1376 91) 123),(R (R (R (R Z5624 u32 32) u96 96) u107 107) u127 127),(R u123 (R u91 Z1376 91) 123),(R u123 (R u91 Z1376 91) 123)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z7384 u46 46),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,Z3589⟩,⟨⟨Z748,Z4948,Z748,Z748⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5776 u106 106) u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2673,(R (R Z7747 u64 64) u128 128),Z2673,Z2673⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4282,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1039 53),(R (R Z5241 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1965,(R (R Z6873 u64 64) u128 128),Z1965,Z1965⟩,(R Z2909 u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4558 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1179,Z5538,Z1179,Z1179⟩,⟨(R u57 Z2100 57),(R (R Z7151 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3386⟩,⟨⟨(R Z646 u78 78),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1458,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1458,Z1458⟩,⟨(R u47 Z2414 47),Z7448,(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3645⟩,⟨⟨Z793,(R (R (R Z4990 u32 32) u96 96) u127 127),Z793,Z793⟩,⟨Z1773,(R Z5822 u127 127),Z1773,Z1773⟩,⟨(R u53 Z2725 53),(R (R Z7802 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4015 u78 78) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z888,Z5043,Z888,Z888⟩,⟨(R u68 Z1851 68),(R Z6673 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2759 53)⟩,⟨⟨Z254,(R (R (R Z4436 u32 32) u96 96) u107 107),Z254,Z254⟩,⟨Z1100,(R (R Z5341 u32 32) u96 96),Z1100,Z1100⟩,⟨Z2010,(R (R Z6958 u64 64) u128 128),Z2010,Z2010⟩,Z3072⟩,⟨⟨(R Z514 u27 27),Z4634,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1229 u96 96),(R (R Z5594 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2248,(R Z7253 u46 46),Z2248,Z2248⟩,Z3456⟩,⟨⟨Z707,(R Z4881 u78 78),Z707,Z707⟩,⟨Z1517,(R (R Z5677 u107 107) u124 124),Z1517,Z1517⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z7566 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4088 u107 107),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u91 Z954 91),(R (R Z5119 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u53 Z1888 53),(R (R Z6763 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2807 53)⟩,⟨⟨Z327,(R (R Z4464 u32 32) u96 96),Z327,Z327⟩,⟨Z1122,(R Z5386 u107 107),Z1122,Z1122⟩,⟨Z2052,(R (R Z7036 u64 64) u128 128),Z2052,Z2052⟩,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z4741 u78 78) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1325,(R (R (R (R Z5612 u32 32) u96 96) u106 106) u115 115),Z1325,Z1325⟩,⟨Z2295,(R (R Z7331 u64 64) u128 128),Z2295,Z2295⟩,Z3534⟩,⟨⟨(R u47 Z723 47),(R (R Z4908 u32 32) u96 96),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1569,Z5726,Z1569,Z1569⟩,⟨(R Z2609 u113 113),(R (R Z7681 u64 64) u128 128),(R Z2609 u113 113),(R Z2609 u113 113)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4154 u107 107),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1006 68),(R Z5189 u127 127),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1948 u46 46),(R (R Z6838 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2878⟩,⟨⟨(R u4 Z353 4),Z4522,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1160,(R (R Z5513 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2076,(R (R Z7094 u64 64) u128 128),Z2076,Z2076⟩,Z3352⟩,⟨⟨Z603,(R (R Z4798 u78 78) u127 127),Z603,Z603⟩,⟨(R u123 (R u91 Z1386 91) 123),(R (R Z5628 u32 32) u96 96),(R u123 (R u91 Z1386 91) 123),(R u123 (R u91 Z1386 91) 123)⟩,⟨(R u47 Z2402 47),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3595⟩,⟨⟨(R Z756 u111 111),(R Z4978 u127 127),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1724,(R (R (R Z5787 u106 106) u124 124) u127 127),Z1724,Z1724⟩,⟨Z2678,(R Z7755 u46 46),Z2678,Z2678⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4370 u32 32) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R (R Z5245 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1970,(R Z6879 u46 46),Z1970,Z1970⟩,(R u57 Z2918 57)⟩,⟨⟨(R u65 Z418 65),(R (R Z4586 u106 106) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1183,(R Z5551 u107 107),Z1183,Z1183⟩,⟨Z2152,(R Z7159 u46 46),Z2152,Z2152⟩,Z3413⟩,⟨⟨(R Z650 u78 78),(R Z4842 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1471,(R (R (R (R Z5644 u32 32) u96 96) u115 115) u124 124),Z1471,Z1471⟩,⟨(R u47 Z2418 47),(R (R Z7460 u64 64) u128 128),(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3674⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z4999 u124 124),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1790,(R Z5837 u127 127),Z1790,Z1790⟩,⟨(R u53 Z2732 53),(R Z7813 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25898 ok25898)
