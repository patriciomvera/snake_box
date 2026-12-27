import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38795 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162383) (lf 140753059315816) (lf 90117)) (node (lf 158336117121048) (lf 16644104312) (lf 158336117121048) (lf 158336117121048)) (node (lf 34638576148527) (lf 9150539935839179931724) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070879) (lf 6936696429023057936404) (lf 14967070879) (lf 14967070879))) (node (node (lf 1646725) (lf 3244349) (lf 1646725) (lf 1646725)) (node (lf 15637749925) (lf 1135026963469008986) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 140749837197368) (lf 15638143177) (lf 15638143177)) (node (lf 811083) (lf 1153009475603660822) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 105015105872015) (lf 9150566940944269787182) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107586627) (lf 8560009903114404757516) (lf 6107586627) (lf 6107586627)) (node (lf 2056371) (lf 7969786161343779700768) (lf 2056371) (lf 2056371))) (node (node (lf 7969822190145161576596) (lf 11677319175) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 31339772796967) (lf 112162668904506) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 6493974567954688507918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007707) (lf 936849889374437424) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1138823) (lf 3293463) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 1117009263874179079) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 9150566962934502342742) (lf 13624713411) (lf 13624713411)) (node (lf 15906709669) (lf 8560036929110215540756) (lf 15906709669) (lf 15906709669))) (node (node (lf 10403045515) (lf 3342663) (lf 10403045515) (lf 10403045515)) (node (lf 11745452171) (lf 98967589650476) (lf 11745452171) (lf 11745452171)) (node (lf 1495254455082893380) (lf 17181925584) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7584194637) (lf 8560136009401529499670) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318524526761) (lf 12080382004) (lf 97318524526761) (lf 97318524526761)) (node (lf 12544308436063486623812) (lf 7231952416195958210572) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007253) (lf 8560172043696106668064) (lf 2007253) (lf 2007253))) (node (node (lf 8043618172539877081226) (lf 1116991671687872519) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11511025036863824265240) (lf 1144016568389992506) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103972048137830297584074776) (lf 6789194530728616263694) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9445872513900345131196) (lf 140751448440880) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1155205) (lf 3162407) (lf 1155205) (lf 1155205)) (node (lf 56628003282983) (lf 139647037456496) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295834821) (lf 846753702403866636) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777063) (lf 7969822183543728963604) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11611021453) (lf 3227993) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 136350985551916) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758931085) (lf 5903624713299868942348) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 1153011674895384602) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256777027746147745798) (lf 3441023) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12550824099) (lf 12482723894) (lf 12550824099) (lf 12550824099)) (node (lf 14295802005) (lf 1044949472155336716) (lf 14295802005) (lf 14295802005)) (node (lf 16712130775) (lf 1153018272636338212) (lf 16712130775) (lf 16712130775))) (node (node (lf 1548437) (lf 1035930177802911802) (lf 1548437) (lf 1548437)) (node (lf 94905178115550791936065562) (lf 136353669906516) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905947) (lf 936856484162600974) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445881521099733975230) (lf 1044949475108126776) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 204805) (lf 3424565) (lf 204805) (lf 204805)) (node (lf 2751782949) (lf 14631026778) (lf 2751782949) (lf 2751782949)) (node (lf 1646665) (lf 846764697520144416) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 1044949472692207636) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11745353871) (lf 3514795) (lf 11745353871) (lf 11745353871)) (node (lf 34637904994343) (lf 1116988373153005614) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071978771065159878) (lf 1153003977374351372) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958515) (lf 1153049058291286042) (lf 958515) (lf 958515))) (node (node (lf 2214797333) (lf 136350046150776) (lf 2214797333) (lf 2214797333)) (node (lf 103916265447603) (lf 981902372551442486) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 1153002877996924942) (lf 119311441748119) (lf 119311441748119)) (node (lf 141303956283609) (lf 8191147093527231856678) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 105014032031887) (lf 14630821978) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 15435874400) (lf 68723570810925) (lf 68723570810925)) (node (lf 2072795) (lf 6936651393026784149524) (lf 2072795) (lf 2072795)) (node (lf 3416479) (lf 8191327250706466537534) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286727) (lf 3293455) (lf 286727) (lf 286727)) (node (lf 10805829785) (lf 16912539772) (lf 10805829785) (lf 10805829785)) (node (lf 105015911243935) (lf 981896876469731404) (lf 105015911243935) (lf 105015911243935)) (node (lf 140202699579551) (lf 936836693355659284) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1384601) (lf 3547567) (lf 1384601) (lf 1384601)) (node (lf 8560118009301034123428) (lf 139648580960352) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521035) (lf 891816086956720188) (lf 6107521035) (lf 6107521035)) (node (lf 1958125) (lf 6789194535126662774806) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 3457393) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 1144009971320225838) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14295916739) (lf 8560027917512914272268) (lf 14295916739) (lf 14295916739)) (node (lf 8389599349) (lf 936849888300695584) (lf 8389599349) (lf 8389599349))) (node (node (lf 1270046982567772170) (lf 95666437881902) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 31339772698647) (lf 12483035194) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882133) (lf 936836692953006094) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056411) (lf 7305757426680649449520) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1204363) (lf 3244315) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 117656670568534) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 945866985711370435) (lf 1135024762163953750) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 15906414757) (lf 7010555462912068419604) (lf 15906414757) (lf 15906414757))) (node (node (lf 13624369291) (lf 3457357) (lf 13624369291) (lf 13624369291)) (node (lf 1417261) (lf 963864884029079596) (lf 1417261) (lf 1417261)) (node (lf 1495254455082844172) (lf 5460875833932270125068) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7315497005) (lf 936856484699471894) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182836929063844724740) (lf 3187075) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 97318457409680) (lf 138550545711156) (lf 97318457409680) (lf 97318457409680)) (node (lf 12544308436063486509076) (lf 936852085981806604) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8523817079) (lf 1153030366995988512) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094669) (lf 116557158711350) (lf 10403094669) (lf 10403094669)) (node (lf 136901614280857) (lf 119860458373196) (lf 136901614280857) (lf 136901614280857)) (node (lf 119311441764505) (lf 936845489046159374) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093884496544902398014) (lf 1153049059767681072) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 122887) (lf 3309863) (lf 122887) (lf 122887)) (node (lf 88858040197222780681601030) (lf 954857689606422572) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027664485213765386246) (lf 140754333843470) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 135805189808295) (lf 936852086518677524) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915728511117) (lf 918828889500385324) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989003) (lf 6789068428839538032652) (lf 14966989003) (lf 14966989003)) (node (lf 16040911023) (lf 936849887898042394) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171548823) (lf 8925921287) (lf 118208171548823) (lf 118208171548823)) (node (lf 33538930286643) (lf 14227767350) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 5534689832924518449166) (lf 48934106587207) (lf 48934106587207)) (node (lf 2039929) (lf 1153024869706203172) (lf 2039929) (lf 2039929))) (node (node (lf 88521357615247) (lf 13691297868) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399648923) (lf 14362083414) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696389844703002650) (lf 1153030365788028942) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304291885304) (lf 1153049060304551992) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 598033) (lf 3473719) (lf 598033) (lf 598033)) (node (lf 3288670245) (lf 16644292728) (lf 3288670245) (lf 3288670245)) (node (lf 5973286981) (lf 140754334023716) (lf 5973286981) (lf 5973286981)) (node (lf 136904835915977) (lf 8560289130689348747284) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731791) (lf 3457383) (lf 2214731791) (lf 2214731791)) (node (lf 91277957943850287122169894) (lf 116559910174766) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978771065127054) (lf 8559982881516640485388) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 811091) (lf 8560027928508030550048) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 11543830572) (lf 5972959257) (lf 5972959257)) (node (lf 99517816152213) (lf 1117010363385823286) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 6789077437138304417806) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956185305) (lf 1153022670817132582) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 122606218043535) (lf 1089632) (lf 122606218043535) (lf 122606218043535)) (node (lf 103916399665325) (lf 17046683744) (lf 103916399665325) (lf 103916399665325)) (node (lf 2072781) (lf 7969669061156398088212) (lf 2072781) (lf 2072781)) (node (lf 3178761) (lf 1153049060707205182) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 17046757502) (lf 2617548835) (lf 2617548835)) (node (lf 105015844126878) (lf 1144026463994773580) (lf 105015844126878) (lf 105015844126878)) (node (lf 193520556818520) (lf 6493992585651732906004) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1138699) (lf 3260741) (lf 1138699) (lf 1138699)) (node (lf 3959808043) (lf 139648580960368) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 1044938474623098940) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 7969786155846221561878) (lf 2056431) (lf 2056431))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1035926877187260468) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8560036924712169029644) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 7969840204539308245024) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550660251) (lf 12080021511) (lf 12550660251) (lf 12550660251)) (node (lf 93696104703966975552176150) (lf 138550948364346) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 53332287332425) (lf 6493992582353198022670) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675347516) (lf 1153025970023153712) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1597587) (lf 3244321) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 8926396512) (lf 11611185315) (lf 11611185315)) (node (lf 11953832472922519257092) (lf 1144034160576168026) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 129757942939812) (lf 7969786154746709934100) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 42334217707533) (lf 3424597) (lf 42334217707533) (lf 42334217707533)) (node (lf 33538393350157) (lf 9371783753541599313964) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980293) (lf 6789041407241773760524) (lf 13758980293) (lf 13758980293)) (node (lf 16980484301) (lf 140751448227862) (lf 16980484301) (lf 16980484301))) (node (node (lf 10182981059645284720644) (lf 3416479) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 3691421747) (lf 918833287546896436) (lf 3691421747) (lf 3691421747)) (node (lf 14295916741) (lf 1153025967607234572) (lf 14295916741) (lf 14295916741)) (node (lf 8523800679) (lf 140751448309792) (lf 8523800679) (lf 8523800679))) (node (node (lf 1548443) (lf 8926396470) (lf 1548443) (lf 1548443)) (node (lf 1116994424494424216) (lf 136353133035596) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762026649) (lf 7231952417295469838350) (lf 136903762026649) (lf 136903762026649)) (node (lf 141304358953151) (lf 1153024871048380472) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1171591) (lf 3408175) (lf 1171591) (lf 1171591)) (node (lf 127005338443943) (lf 117658348077110) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 140754333892628) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1108016365720617126) (lf 936853186030321684) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1215997189164187654) (lf 3539291) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 130304812884133) (lf 1144008871808729132) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027382927) (lf 8559955859918876213260) (lf 14027382927) (lf 14027382927)) (node (lf 1657386792662171752) (lf 8560145018799807512602) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 963853893275631750) (lf 1294341) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33538930286613) (lf 15435874358) (lf 33538930286613) (lf 33538930286613)) (node (lf 65426915254343) (lf 6789068429939049660430) (lf 65426915254343) (lf 65426915254343)) (node (lf 13872496543863466033208) (lf 1044949473765949476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 105014166282391) (lf 14228168788) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029082) (lf 138552827412566) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967070875) (lf 1153040261392826382) (lf 14967070875) (lf 14967070875)) (node (lf 17249059064) (lf 1153030368875036732) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 79791760605869320014184452) (lf 3227961) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 1135023664934125652) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 846773493613166640) (lf 14027399367) (lf 14027399367)) (node (lf 909421) (lf 1153006177068728342) (lf 909421) (lf 909421))) (node (node (lf 3288604689) (lf 3228009) (lf 3288604689) (lf 3288604689)) (node (lf 105015240155303) (lf 126455514972206) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912656949392) (lf 6493974566855176880140) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023669) (lf 936839992695898144) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 94566926254124) (lf 12416393367) (lf 12416393367)) (node (lf 134702591025317) (lf 1135026961187029046) (lf 134702591025317) (lf 134702591025317)) (node (lf 118211661586583) (lf 936831195394785294) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360920) (lf 1153025969352065062) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8191075032088930599054) (lf 15436128358) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139100906021037) (lf 139653412798566) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701915) (lf 6493947549655459119124) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293449) (lf 1153043563551637572) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3162391) (lf 1138821) (lf 1138821)) (node (lf 11476983971) (lf 1135019265209892940) (lf 11476983971) (lf 11476983971)) (node (lf 139650795946142) (lf 9298194957620464107604) (lf 139650795946142) (lf 139650795946142)) (node (lf 843875) (lf 1153011674492731412) (lf 843875) (lf 843875))) (node (node (lf 9597722763) (lf 3211591) (lf 9597722763) (lf 9597722763)) (node (lf 12550774955) (lf 6862972516317008347180) (lf 12550774955) (lf 12550774955)) (node (lf 14698504387) (lf 140754334236734) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 936849887629606934) (lf 1663147) (lf 1663147))) (node (node (lf 12013723795) (lf 3539315) (lf 12013723795) (lf 12013723795)) (node (lf 62125695672361) (lf 112162266251316) (lf 62125695672361) (lf 62125695672361)) (node (lf 1744981) (lf 936845488911941644) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 8560145022098342395936) (lf 16712114389) (lf 16712114389))) (node (node (lf 14698373275) (lf 954862085975212084) (lf 14698373275) (lf 14698373275)) (node (lf 66524279136309) (lf 9150566947541339553850) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 6494001589552452780046) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249050869) (lf 1153030368069730352) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 106501) (lf 3195173) (lf 106501) (lf 106501)) (node (lf 12148088997) (lf 138547525812320) (lf 12148088997) (lf 12148088997)) (node (lf 117111478853827) (lf 139646433362016) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 6936804515414115024916) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270329483268) (lf 3424599) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513101) (lf 8559928838321111941132) (lf 15906513101) (lf 15906513101)) (node (lf 7584211047) (lf 6493974574551758274586) (lf 7584211047) (lf 7584211047))) (node (node (lf 14295670933) (lf 3539325) (lf 14295670933) (lf 14295670933)) (node (lf 3959840787) (lf 981883681256456244) (lf 3959840787) (lf 3959840787)) (node (lf 14564368533) (lf 8560181039900245147660) (lf 14564368533) (lf 14564368533)) (node (lf 7986798647) (lf 1153043561135718432) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894349) (lf 12483338298) (lf 12684894349) (lf 12684894349)) (node (lf 34638710399003) (lf 119860995244116) (lf 34638710399003) (lf 34638710399003)) (node (lf 9150562459341049888920) (lf 8560136005003482988558) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204310257855) (lf 936857586492817464) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 139271) (lf 3244337) (lf 139271) (lf 139271)) (node (lf 1035920284480454790) (lf 102265185501242) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503777987) (lf 846761398985261082) (lf 15503777987) (lf 15503777987)) (node (lf 62129454243881) (lf 1153029266679037972) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11745239183) (lf 3408225) (lf 11745239183) (lf 11745239183)) (node (lf 8707709976289488486540) (lf 11677384750) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966939847) (lf 6789077436038792790028) (lf 14966939847) (lf 14966939847)) (node (lf 1657386792527921200) (lf 972891879056801818) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1677910037) (lf 117658348462166) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025198314593337380) (lf 17046683702) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038939215151126) (lf 936830095883141134) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303956299961) (lf 6789194543922755797030) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 122608365609119) (lf 14362386518) (lf 122608365609119) (lf 122608365609119)) (node (lf 1548349) (lf 14630649946) (lf 1548349) (lf 1548349)) (node (lf 16980336853) (lf 5903633724897170210836) (lf 16980336853) (lf 16980336853)) (node (lf 3227907) (lf 1153040264479834172) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1646727) (lf 3391803) (lf 1646727) (lf 1646727)) (node (lf 12416524455) (lf 117658348290134) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 846777891659677752) (lf 14564270277) (lf 14564270277)) (node (lf 909411) (lf 7231844335302459260950) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3359083) (lf 14026940559) (lf 14026940559)) (node (lf 131403519221903) (lf 139649654702126) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 7305631306099873546252) (lf 5704933395) (lf 5704933395)) (node (lf 2056439) (lf 6789194540624220913696) (lf 2056439) (lf 2056439))) (node (node (lf 14563877013) (lf 1144008872278605868) (lf 14563877013) (lf 14563877013)) (node (lf 9002857885867424759956) (lf 1117019159478976566) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 936833394418073614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302006923448) (lf 1153040263003439142) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140077751713934) (lf 1106032) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 138555109113976) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 6051252713483388846100) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 1153040265150922822) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 1153043564893814872) (lf 548869)) (node (lf 158336117121040) (lf 16912449541) (lf 158336117121040) (lf 158336117121040)) (node (lf 69823216705591) (lf 8486466156383682871372) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699612319) (lf 7010483405318030360596) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1253521) (lf 3277117) (lf 1253521) (lf 1253521)) (node (lf 12416589993) (lf 1144034162723766362) (lf 12416589993) (lf 12416589993)) (node (lf 1663051) (lf 140754334187576) (lf 1663051) (lf 1663051)) (node (lf 811051) (lf 936838892513165334) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3375473) (lf 14027071633) (lf 14027071633)) (node (lf 131403384938639) (lf 9298140893534214635566) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586579) (lf 1153009474932572172) (lf 6107586579) (lf 6107586579)) (node (lf 1728691) (lf 8560081971703559094304) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 11678048302) (lf 1269787) (lf 1269787)) (node (lf 31339772796951) (lf 116560715481146) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 6789122473134578204686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 8560118009296671146032) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1204359) (lf 3326231) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 1135023663390621780) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 9298140915524447191126) (lf 14161584323) (lf 14161584323)) (node (lf 16443580613) (lf 1153012774004375572) (lf 16443580613) (lf 16443580613))) (node (node (lf 11476787339) (lf 3375437) (lf 11476787339) (lf 11476787339)) (node (lf 12550758563) (lf 837764092583657516) (lf 12550758563) (lf 12550758563)) (node (lf 1495237412451287052) (lf 999917871176597592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584194605) (lf 1153024868766679062) (lf 7584194605) (lf 7584194605))) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 97318524526737) (lf 126455917625396) (lf 97318524526737) (lf 97318524526737)) (node (lf 12544182333624451366932) (lf 936849886958518284) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007221) (lf 1153029267484344352) (lf 2007221) (lf 2007221))) (node (node (lf 10805797013) (lf 1089590) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289750265880) (lf 1144016568390123578) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297449857048) (lf 6936768483318561112078) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2089087) (lf 8191327243009885143088) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1220741) (lf 3211559) (lf 1220741) (lf 1220741)) (node (lf 30239724199971) (lf 1135043454599921784) (lf 30239724199971) (lf 30239724199971)) (node (lf 14295867589) (lf 972854491970469900) (lf 14295867589) (lf 14295867589)) (node (lf 135805324288199) (lf 8560117993903508357140) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13758734477) (lf 3277145) (lf 13758734477) (lf 13758734477)) (node (lf 103915728511141) (lf 138550008840236) (lf 103915728511141) (lf 103915728511141)) (node (lf 15906480269) (lf 6051198665889813790732) (lf 15906480269) (lf 15906480269)) (node (lf 8523735087) (lf 8560036932408750424090) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 3473791) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 102261024309302) (lf 12550824083) (lf 12550824083)) (node (lf 16443416725) (lf 140751448145932) (lf 16443416725) (lf 16443416725)) (node (lf 17114783975) (lf 936849888569131044) (lf 17114783975) (lf 17114783975))) (node (node (lf 1548429) (lf 102263507779642) (lf 1548429) (lf 1548429)) (node (lf 94905178124557991190806554) (lf 138552693194836) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 52232909840411) (lf 1153029266276384782) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445881521099197104318) (lf 140751448506424) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 335877) (lf 3359031) (lf 335877) (lf 335877)) (node (lf 3288670247) (lf 1294432) (lf 3288670247) (lf 3288670247)) (node (lf 4899528773) (lf 972865487086747680) (lf 4899528773) (lf 4899528773)) (node (lf 16712016103) (lf 140751448211476) (lf 16712016103) (lf 16712016103))) (node (node (lf 6420178585566483398790) (lf 3359079) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189316623) (lf 102266258800686) (lf 26941189316623) (lf 26941189316623)) (node (lf 999913480043151502) (lf 5903651734897633214476) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 974947) (lf 6125057710773940551712) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 138549069406332) (lf 3825410069) (lf 3825410069)) (node (lf 101716973740197) (lf 117654187327542) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610110881991) (lf 5682272792713718054926) (lf 122610110881991) (lf 122610110881991)) (node (lf 141303956283577) (lf 8560081975002093977638) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 122606218076303) (lf 14630469639) (lf 122606218076303) (lf 122606218076303)) (node (lf 1423171021246464044) (lf 917600) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16980287693) (lf 7231799298206673846292) (lf 16980287693) (lf 16980287693)) (node (lf 3514795) (lf 1153040264614051902) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 548871) (lf 548871)) (node (lf 10805829777) (lf 17046683653) (lf 10805829777) (lf 10805829777)) (node (lf 140200551866543) (lf 9150566957436944203852) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114587295) (lf 7969714097152671875092) (lf 17114587295) (lf 17114587295))) (node (node (lf 1646745) (lf 3178821) (lf 1646745) (lf 1646745)) (node (lf 1400875) (lf 1135033560538775654) (lf 1400875) (lf 1400875)) (node (lf 1679563) (lf 114361826566204) (lf 1679563) (lf 1679563)) (node (lf 2056429) (lf 6936768487716607623190) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 3482023) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 1035923579323858990) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14295916691) (lf 1153011673955860492) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 8560118000500578123808) (lf 8121131093) (lf 8121131093))) (node (node (lf 1270064574753816586) (lf 1035923580867362862) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 7969714093854136991758) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 936852088397725744) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335435) (lf 3277083) (lf 1335435) (lf 1335435)) (node (lf 10773132750418941878276) (lf 117656804786262) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1613893) (lf 1144031961552912470) (lf 1613893) (lf 1613893)) (node (lf 16443285669) (lf 7231916391796985692180) (lf 16443285669) (lf 16443285669))) (node (node (lf 7453250302387237781643) (lf 3490125) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 981879282806997036) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 5534662810227242549260) (lf 114912724082885) (lf 114912724082885)) (node (lf 2072813) (lf 8560172038198548529174) (lf 2072813) (lf 2072813))) (node (node (lf 10182981044251920580612) (lf 3219847) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 97318457376912) (lf 139650057355316) (lf 97318457376912) (lf 97318457376912)) (node (lf 14564368595) (lf 8560136003903971360780) (lf 14564368595) (lf 14564368595)) (node (lf 8121147495) (lf 972891879459455008) (lf 8121147495) (lf 8121147495))) (node (node (lf 12684845205) (lf 117653515976709) (lf 12684845205) (lf 12684845205)) (node (lf 101716906541208) (lf 13690994764) (lf 101716906541208) (lf 101716906541208)) (node (lf 136903762043081) (lf 7969786151448175050766) (lf 136903762043081) (lf 136903762043081)) (node (lf 14093884496544365527102) (lf 936852088934596664) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 188423) (lf 3326247) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 11678236718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736542807803314182) (lf 1130491477332590612) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1108016365787996358) (lf 7969840197942238478356) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1215980696489771014) (lf 3440987) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 130304812916909) (lf 9298077842039919706156) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027415695) (lf 7231790286609372577804) (lf 14027415695) (lf 14027415695)) (node (lf 2089199) (lf 8560117997202043240474) (lf 2089199) (lf 2089199))) (node (node (lf 118208171532435) (lf 116557158711303) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339638579221) (lf 14362001462) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 5903624714399380570126) (lf 48934106587159) (lf 48934106587159)) (node (lf 66527500640313) (lf 1153025969217847332) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 105014166282395) (lf 13690830855) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911276699) (lf 126458199326806) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696389844702937114) (lf 972891878251495438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304291885304) (lf 1153025970828460092) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 335897) (lf 3522871) (lf 335897) (lf 335897)) (node (lf 3825541157) (lf 16912728188) (lf 3825541157) (lf 3825541157)) (node (lf 7047028805) (lf 828753597545512998) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 1153043560330412052) (lf 16712016073) (lf 16712016073))) (node (node (lf 3288473615) (lf 3539303) (lf 3288473615) (lf 3288473615)) (node (lf 91277957943849737030778894) (lf 117659421818926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071978770662473870) (lf 1153006176397639692) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 811059) (lf 1153011675298037792) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 918828890909671468) (lf 5973155865) (lf 5973155865)) (node (lf 103916265447589) (lf 1135024762163740726) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 6936651389728249266190) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956185273) (lf 1153024869840420902) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 122608365592727) (lf 786439) (lf 122608365592727) (lf 122608365592727)) (node (lf 12685107381) (lf 15435956326) (lf 12685107381) (lf 12685107381)) (node (lf 138553096569036) (lf 8559964871516177481748) (lf 138553096569036) (lf 138553096569036)) (node (lf 3211529) (lf 1153030369411907652) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286739) (lf 3277077) (lf 286739) (lf 286739)) (node (lf 11208532131) (lf 963882479369502796) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044462) (lf 9298276018015710412876) (lf 139650796044462) (lf 139650796044462)) (node (lf 1585320401457315872) (lf 6789140490831622602772) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1006739467) (lf 3293509) (lf 1006739467) (lf 1006739467)) (node (lf 3959775243) (lf 1135043456143425656) (lf 3959775243) (lf 3959775243)) (node (lf 1663171) (lf 140750105632828) (lf 1663171) (lf 1663171)) (node (lf 1958091) (lf 8560081966206000955414) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3424627) (lf 12013707411) (lf 12013707411)) (node (lf 62125695688749) (lf 98963563135028) (lf 62125695688749) (lf 62125695688749)) (node (lf 14698569923) (lf 6789194529629104635916) (lf 14698569923) (lf 14698569923)) (node (lf 7852433461) (lf 8560136014899087638560) (lf 7852433461) (lf 7852433461))) (node (node (lf 14698143899) (lf 12080701492) (lf 14698143899) (lf 14698143899)) (node (lf 93696104730988573316399126) (lf 139650460008506) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769429) (lf 936838891976294414) (lf 66526963769429) (lf 66526963769429)) (node (lf 1711436586065756220) (lf 936856486444302384) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1597603) (lf 3277089) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 9060614240) (lf 12148056227) (lf 12148056227)) (node (lf 11953868501719538221060) (lf 9298276025712291807322) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 134155989450916) (lf 8191147083631627206676) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 9887652990688889487364) (lf 3473749) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538124849165) (lf 112161729380396) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980237) (lf 6936615359831718608908) (lf 13758980237) (lf 13758980237)) (node (lf 16980484269) (lf 8560262110191096102934) (lf 16980484269) (lf 16980484269))) (node (node (lf 12147925139) (lf 3441021) (lf 12147925139) (lf 12147925139)) (node (lf 3959857203) (lf 954862084565925940) (lf 3959857203) (lf 3959857203)) (node (lf 14295916693) (lf 936856484028383244) (lf 14295916693) (lf 14295916693)) (node (lf 8523800663) (lf 8560262115688654241824) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805747853) (lf 136347495350279) (lf 10805747853) (lf 10805747853)) (node (lf 136351858360472) (lf 138552156323916) (lf 136351858360472) (lf 136351858360472)) (node (lf 1117012018962530504) (lf 8560117990604973473806) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 141304358887647) (lf 8560145035292481929272) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1237127) (lf 3457327) (lf 1237127) (lf 1237127)) (node (lf 127005338427555) (lf 136350046027830) (lf 127005338427555) (lf 127005338427555)) (node (lf 15503794375) (lf 792716004433461270) (lf 15503794375) (lf 15503794375)) (node (lf 1908841) (lf 8560145015501272629268) (lf 1908841) (lf 1908841))) (node (node (lf 96216999387275) (lf 3162463) (lf 96216999387275) (lf 96216999387275)) (node (lf 6936768500368374268044) (lf 9298276000423524368428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040845521) (lf 1153002877862707212) (lf 16040845521) (lf 16040845521)) (node (lf 13577312605488510992432) (lf 1153025968546758682) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963857191877664902) (lf 1294469) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 31339638464533) (lf 917558) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 7010429358823966933006) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543862660726840) (lf 140751448342564) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 122606352326807) (lf 14227767303) (lf 122606352326807) (lf 122606352326807)) (node (lf 9224227824150619963546) (lf 139652339056726) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14698569883) (lf 1153043559927758862) (lf 14698569883) (lf 14698569883)) (node (lf 17249042680) (lf 972891881338503228) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1187975) (lf 3277113) (lf 1187975) (lf 1187975)) (node (lf 7046897705) (lf 1144030864188883028) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 140749300326448) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 6125039690877872898070) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3260777) (lf 9731956877) (lf 9731956877)) (node (lf 97318524477583) (lf 11677859886) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 6789122472035066576908) (lf 1728595) (lf 1728595)) (node (lf 2056437) (lf 8191102054232423186464) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 94566926385196) (lf 14563877015) (lf 14563877015)) (node (lf 134702591025301) (lf 7516979254) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 8559964868217642598414) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445854497302812360888) (lf 1153030367398641702) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8191210140627843104918) (lf 15436144742) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16980091067) (lf 16643981424) (lf 16980091067) (lf 16980091067)) (node (lf 69825498701911) (lf 936833394820726804) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326217) (lf 1153049061109858372) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3211543) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 963886877416013908) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 9372081013107238862932) (lf 1597507) (lf 1597507)) (node (lf 811075) (lf 6494001592850987663380) (lf 811075) (lf 811075))) (node (node (lf 10403029131) (lf 3227975) (lf 10403029131) (lf 10403029131)) (node (lf 11611234443) (lf 95669054717996) (lf 11611234443) (lf 11611234443)) (node (lf 14698504331) (lf 140754334285892) (lf 14698504331) (lf 14698504331)) (node (lf 1126030764565676202) (lf 8560117995003019984918) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 62125695672337) (lf 116560312827956) (lf 62125695672337) (lf 62125695672337)) (node (lf 48933972369429) (lf 7969786150348663422988) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712114357) (lf 1153025968949411872) (lf 16712114357) (lf 16712114357))) (node (node (lf 102815008776339) (lf 954862082686615559) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136297) (lf 9298140900131284402234) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769369) (lf 6936723447322287325198) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050861) (lf 972891880533196848) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 172037) (lf 3227941) (lf 172037) (lf 172037)) (node (lf 12148121765) (lf 1117019159478976519) (lf 12148121765) (lf 12148121765)) (node (lf 13758931139) (lf 1144052852273938544) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798918) (lf 7010591491709087449108) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731940491) (lf 3490135) (lf 9731940491) (lf 9731940491)) (node (lf 103915728511147) (lf 11543511084) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027432077) (lf 1152999579327774732) (lf 14027432077) (lf 14027432077)) (node (lf 8523751535) (lf 936836693758312474) (lf 8523751535) (lf 8523751535))) (node (node (lf 7822230218758660702340) (lf 3359103) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550840499) (lf 98963563479092) (lf 12550840499) (lf 12550840499)) (node (lf 134704738771141) (lf 1153030365653811212) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 1153049058693939232) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319053) (lf 12482723847) (lf 1319053) (lf 1319053)) (node (lf 33539064422427) (lf 14227865684) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117012018962432152) (lf 1153024868229808142) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 140203773386943) (lf 1153030368606601272) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 204807) (lf 3260721) (lf 204807) (lf 204807)) (node (lf 1035923583082487942) (lf 13691502668) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044291) (lf 140754333941786) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500754985) (lf 7969885233938512265236) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 96217938911371) (lf 3440993) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709974640019669132) (lf 981880382318624814) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966939791) (lf 7231799293808627335180) (lf 14966939791) (lf 14966939791)) (node (lf 974965) (lf 1044949473094860826) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 10604290144) (lf 2214797335) (lf 2214797335)) (node (lf 93091568025198314593337364) (lf 963882476215304246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511405016791359471638) (lf 7969660050658608447502) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 136905775456473) (lf 6936768496512700645414) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87421577519247) (lf 14362001415) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 136354072559706) (lf 33539064504365) (lf 33539064504365)) (node (lf 1794261) (lf 6124994653782087483412) (lf 1794261) (lf 1794261)) (node (lf 3260675) (lf 1153043563014766652) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1187973) (lf 3440955) (lf 1187973) (lf 1187973)) (node (lf 15637749927) (lf 1144031963700510806) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 882806688678707256) (lf 15638012101) (lf 15638012101)) (node (lf 1007727) (lf 936836693489877014) (lf 1007727) (lf 1007727))) (node (node (lf 10805715085) (lf 3391851) (lf 10805715085) (lf 10805715085)) (node (lf 105015105904807) (lf 963865985285799982) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107619411) (lf 936836692818788364) (lf 6107619411) (lf 6107619411)) (node (lf 2023635) (lf 7231916398394055458848) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 95666571755566) (lf 12416458905) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 139646433361974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 1153006176531857422) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854496202495295672) (lf 1153043561538371622) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (node (lf 16980091053) (lf 139654620758136) (lf 16980091053) (lf 16980091053)) (node (lf 140202699612375) (lf 6125039689778361270292) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260685) (lf 1153049061244076102) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 1153049062452035672) (lf 90119)) (node (lf 1297089471455625232) (lf 16912523388) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 9150548943038434689100) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587351) (lf 7231844334202947633172) (lf 17114587351) (lf 17114587351))) (node (node (lf 1384593) (lf 3309885) (lf 1384593) (lf 1384593)) (node (lf 15637815465) (lf 10604118112) (lf 15637815465) (lf 15637815465)) (node (lf 6107537483) (lf 855787289937690684) (lf 6107537483) (lf 6107537483)) (node (lf 614443) (lf 1153011674626949142) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 3408241) (lf 14027202705) (lf 14027202705)) (node (lf 7010555477762724118670) (lf 95665028595758) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14430150867) (lf 7231862344203410636812) (lf 14430150867) (lf 14430150867)) (node (lf 1126035163149123762) (lf 1153018272367902752) (lf 1126035163149123762) (lf 1126035163149123762))) (node (node (lf 50031738707987) (lf 918829990421299246) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638441930791) (lf 117660227125306) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 7231844330904412749838) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 1153022671488221232) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1335431) (lf 3162395) (lf 1335431) (lf 1335431)) (node (lf 10773096719422698307588) (lf 981902375437156438) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14161600707) (lf 117655261151318) (lf 14161600707) (lf 14161600707)) (node (lf 16443580581) (lf 6789194534027151147028) (lf 16443580581) (lf 16443580581))) (node (node (lf 13624270987) (lf 3391821) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 11543167020) (lf 12550758539) (lf 12550758539)) (node (lf 1495254455082893324) (lf 140751984681048) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8389501005) (lf 1153025968278323222) (lf 8389501005) (lf 8389501005))) (node (node (lf 46732801122323) (lf 3473785) (lf 46732801122323) (lf 46732801122323)) (node (lf 797232803100295312) (lf 12080513076) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486623764) (lf 8560117989505461846028) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16443416757) (lf 936857584882204704) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684894363) (lf 1105974) (lf 12684894363) (lf 12684894363)) (node (lf 11511308765289616048152) (lf 116561923440716) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441764553) (lf 7231916388498450808846) (lf 119311441764553) (lf 119311441764553)) (node (lf 14093884496544902529118) (lf 1153040263674527792) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1351813) (lf 3227943) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 1144050653250650119) (lf 56628540137507) (lf 56628540137507)) (node (lf 7822338331541218279556) (lf 140754333827084) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805324288167) (lf 1153022669609173012) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 139649520484396) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 6124985642184786214924) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 936845489851465754) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044238889312262) (lf 3506559) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 837768498751226002) (lf 1135009369000722486) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 9002984002601856041108) (lf 1153043559793541132) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783959) (lf 8560118002699601379364) (lf 17114783959) (lf 17114783959))) (node (node (lf 846764701211852940) (lf 1116994970222804999) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559987) (lf 139652204838996) (lf 105016045559987) (lf 105016045559987)) (node (lf 50033349713947) (lf 936857583674245134) (lf 50033349713947) (lf 50033349713947)) (node (lf 9408965512754617893054) (lf 1153040264211398712) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 204817) (lf 3408183) (lf 204817) (lf 204817)) (node (lf 3825541159) (lf 15436333158) (lf 3825541159) (lf 3825541159)) (node (lf 5973286983) (lf 140754333990944) (lf 5973286983) (lf 5973286983)) (node (lf 15638257865) (lf 8560262109091584475156) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (node (lf 34637904994319) (lf 837765194645454894) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074081079438) (lf 6493947545257412608012) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 974931) (lf 7231862355198526914592) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 11543814188) (lf 5972893717) (lf 5972893717)) (node (lf 101716973740181) (lf 1035945568885194806) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653084887) (lf 5903633721598635327502) (lf 135804653084887) (lf 135804653084887)) (node (lf 136905641238745) (lf 1153018272770555942) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 122608365592731) (lf 14630838362) (lf 122608365592731) (lf 122608365592731)) (node (lf 1423205656064114740) (lf 16643981408) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1745101) (lf 7305586274501646270484) (lf 1745101) (lf 1745101)) (node (lf 3547567) (lf 8560289153779092930622) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 155659) (lf 155659)) (node (lf 88521290481808) (lf 17046741118) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866527) (lf 1135019264605683788) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915530088606) (lf 8560009907512451268628) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 1646761) (lf 3195205) (lf 1646761) (lf 1646761)) (node (lf 3154485291) (lf 1144040759793533030) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 972880880249536572) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 7231916392896497319958) (lf 1941707) (lf 1941707))) (node (node (lf 1812111379) (lf 3506545) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 9150620984139798331438) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 6494001588452941152268) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 1153022670414479392) (lf 8121131061) (lf 8121131061))) (node (node (lf 10671579283) (lf 12080021509) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407855654) (lf 12483166266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 8560009904213916385294) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 7969840213335401267248) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3178785) (lf 1597579) (lf 1597579)) (node (lf 99517145063587) (lf 1117010363385823239) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734412161093) (lf 119854284406874) (lf 46734412161093) (lf 46734412161093)) (node (lf 134156258181316) (lf 7305703368091958116372) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 1155085) (lf 3375445) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 1144008871808253996) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027432139) (lf 5903597691702104670220) (lf 14027432139) (lf 14027432139)) (node (lf 1941709) (lf 972891878788366358) (lf 1941709) (lf 1941709))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318323159184) (lf 7896125296833490157620) (lf 97318323159184) (lf 97318323159184)) (node (lf 119311307530437) (lf 1153024868095590412) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121147479) (lf 999913477223727136) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269909) (lf 117656670355510) (lf 1269909) (lf 1269909)) (node (lf 136351858458792) (lf 126457528238156) (lf 136351858458792) (lf 136351858458792)) (node (lf 136903762043033) (lf 8560081961807954444302) (lf 136903762043033) (lf 136903762043033)) (node (lf 115457101795695841518534718) (lf 7969840217733447778360) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 319495) (lf 3457325) (lf 319495) (lf 319495)) (node (lf 88859811120682653817520134) (lf 12080889908) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 846758100450377748) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365787996326) (lf 8560136008302017871892) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9961448974183116652550) (lf 3473755) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130304007577741) (lf 954857686519414828) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988999) (lf 936830095748923404) (lf 14966988999) (lf 14966988999)) (node (lf 17114718383) (lf 1153022670011826202) (lf 17114718383) (lf 17114718383))) (node (node (lf 711652314142883974) (lf 136348368306183) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33538661834773) (lf 14630469686) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232775721031) (lf 6124985643284297842702) (lf 52232775721031) (lf 52232775721031)) (node (lf 13872496543863466164312) (lf 936856485638996004) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 122606352326811) (lf 13691314252) (lf 122606352326811) (lf 122606352326811)) (node (lf 105015911211163) (lf 14362214486) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388194831515674) (lf 1044949472289554446) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304291885304) (lf 936856487249608764) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 598041) (lf 3178809) (lf 598041) (lf 598041)) (node (lf 7046766629) (lf 17046945918) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 846767996055027750) (lf 7047159881) (lf 7047159881)) (node (lf 16712016041) (lf 1153049057888632852) (lf 16712016041) (lf 16712016041))) (node (node (lf 2214731789) (lf 3178857) (lf 2214731789) (lf 2214731789)) (node (lf 105015240155307) (lf 119858445107246) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 6051252709085342334988) (lf 14027432137) (lf 14027432137)) (node (lf 679987) (lf 7231871362397781671968) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 963864887183458348) (lf 10268893333) (lf 10268893333)) (node (lf 103916265447573) (lf 119854284357686) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 7231799294908138962958) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956054201) (lf 8191210143922015158310) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 122608365592719) (lf 1106016) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021045) (lf 136354877866086) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826911) (lf 1153003977911222292) (lf 1826911) (lf 1826911)) (node (lf 3227913) (lf 972891881875374148) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548899) (lf 3293461) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 112159112429644) (lf 11476967587) (lf 11476967587)) (node (lf 139650796044446) (lf 9298122900026426048596) (lf 139650796044446) (lf 139650796044446)) (node (lf 193520556818464) (lf 936838892378947604) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1812045835) (lf 3342661) (lf 1812045835) (lf 1812045835)) (node (lf 11745468587) (lf 1144052854421438588) (lf 11745468587) (lf 11745468587)) (node (lf 1794251) (lf 140754334220348) (lf 1794251) (lf 1794251)) (node (lf 1958059) (lf 1153018271696814102) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3473779) (lf 14161191059) (lf 14161191059)) (node (lf 62125695688745) (lf 102266661453876) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 7231916387398939181068) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 1153024869437767712) (lf 16980582645) (lf 16980582645))) (node (node (lf 12550627475) (lf 918833288956182580) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 963872582355566650) (lf 1515577) (lf 1515577)) (node (lf 53332287332377) (lf 8560027918612425900046) (lf 53332287332377) (lf 53332287332377)) (node (lf 1711436586065690684) (lf 1153029268558086192) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 7158066364012550996100) (lf 3293473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413531813) (lf 136347495694343) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953868503918561476612) (lf 9372081016405773746266) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 134156257886372) (lf 8560081965106489327636) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 9887797105876965343236) (lf 3490133) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 90673421238059478307651620) (lf 116559775957036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432133) (lf 7231763265011608305676) (lf 14027432133) (lf 14027432133)) (node (lf 15906480301) (lf 1153040261929697302) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959873587) (lf 8043744285419708792884) (lf 3959873587) (lf 3959873587)) (node (lf 14564368581) (lf 1153029266142167052) (lf 14564368581) (lf 14564368581)) (node (lf 8523800631) (lf 1153040262600785952) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894357) (lf 138547525812278) (lf 12684894357) (lf 12684894357)) (node (lf 1116994424494424216) (lf 139651667968076) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 977398781112287384) (lf 1153022669206519822) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304358887615) (lf 1153025970560024632) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1368199) (lf 3522863) (lf 1368199) (lf 1368199)) (node (lf 783718705347707014) (lf 12483543098) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127008023060679) (lf 846759199962005526) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642343) (lf 1153025968144105492) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 96217938927759) (lf 3318163) (lf 96217938927759) (lf 96217938927759)) (node (lf 8707709976289488486564) (lf 98967723868206) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966988943) (lf 5903633720499123699724) (lf 14966988943) (lf 14966988943)) (node (lf 1657386792662171696) (lf 936857584479551514) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 963857191810515078) (lf 1294343) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 33538661720085) (lf 16643981366) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232641372183) (lf 7231790287708884205582) (lf 52232641372183) (lf 52232641372183)) (node (lf 141303956300009) (lf 1153040262869221412) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 105014166282383) (lf 14228185172) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224218816401005428890) (lf 14630518874) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 1153049057485979662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162371) (lf 1044949475376562236) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1253511) (lf 3309881) (lf 1253511) (lf 1253511)) (node (lf 11342766245) (lf 981902377114878038) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 140749300523056) (lf 15638012103) (lf 15638012103)) (node (lf 893003) (lf 6493974572352735019030) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3309929) (lf 10805715087) (lf 10805715087)) (node (lf 105015240155279) (lf 136351119769646) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 6936696424625011425292) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8560036935707285307424) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 1116987274514333740) (lf 10805780629) (lf 10805780629)) (node (lf 6936804533563976614036) (lf 138546787385398) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 1153003977508569102) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445854497302812229816) (lf 1044949473900167206) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8191210140627843104910) (lf 917509) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12685058221) (lf 16912449648) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451415) (lf 8559982885914686996500) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178765) (lf 1044949476047650886) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1335429) (lf 3227927) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1035944471454072916) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 8486484176279750525014) (lf 4765294659) (lf 4765294659)) (node (lf 811043) (lf 6936723450620822208532) (lf 811043) (lf 811043))) (node (node (lf 11476770955) (lf 3260743) (lf 11476770955) (lf 11476770955)) (node (lf 11745452195) (lf 9297942734051098345516) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 140754334302278) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1153022669743390742) (lf 1941613) (lf 1941613))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 117659824472116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 8560081960708442816524) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072821) (lf 7305793446681575456800) (lf 2072821) (lf 2072821))) (node (node (lf 102815008776331) (lf 98964972896308) (lf 102815008776331) (lf 102815008776331)) (node (lf 66524279136281) (lf 102262098362426) (lf 66524279136281) (lf 66524279136281)) (node (lf 103971162662587912732344344) (lf 8560036925811680657422) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249050813) (lf 999913478297468976) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 303109) (lf 3260709) (lf 303109) (lf 303109)) (node (lf 6641602578041397330052) (lf 138547391594608) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14295802051) (lf 9372081032898448162936) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798886) (lf 7231952420594004721684) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11610988683) (lf 3178841) (lf 11610988683) (lf 11610988683)) (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 5534689831825006821388) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584210991) (lf 8560009910810986151962) (lf 7584210991) (lf 7584210991))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 1144013269855240244) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 972891878117277708) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114800375) (lf 6789194542823244169252) (lf 17114800375) (lf 17114800375))) (node (node (lf 1548449) (lf 12483354682) (lf 1548449) (lf 1548449)) (node (lf 94905178124558541550665770) (lf 126458065109076) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018828214424) (lf 936853185627668494) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 9445881521099734106334) (lf 972891881070067768) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 335879) (lf 3309873) (lf 335879) (lf 335879)) (node (lf 1035923583015338118) (lf 14228373588) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503909063) (lf 792721501991600160) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642313) (lf 1153030366190682132) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10671480971) (lf 3473761) (lf 10671480971) (lf 10671480971)) (node (lf 8707709976289488437388) (lf 95663954509870) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966907023) (lf 936831195260567564) (lf 14966907023) (lf 14966907023)) (node (lf 958563) (lf 140751448260634) (lf 958563) (lf 958563))) (node (node (lf 3825410071) (lf 126454441484390) (lf 3825410071) (lf 3825410071)) (node (lf 93091568007182266614972436) (lf 112156629106742) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 122610110882003) (lf 8191020979543525720078) (lf 122610110882003) (lf 122610110882003)) (node (lf 136905775456441) (lf 936845490656772134) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 105014032031895) (lf 14362402902) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570860085) (lf 138553095848026) (lf 68723570860085) (lf 68723570860085)) (node (lf 16980336845) (lf 6493929535256949604372) (lf 16980336845) (lf 16980336845)) (node (lf 3293443) (lf 1153049060572987452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253509) (lf 3473723) (lf 1253509) (lf 1253509)) (node (lf 11879653541) (lf 119857371414618) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 972878681226281016) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 7969714098252183502870) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3441003) (lf 11879456909) (lf 11879456909)) (node (lf 96218744414351) (lf 9298122879135705120814) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839151171) (lf 7969714092754625363980) (lf 5839151171) (lf 5839151171)) (node (lf 2023603) (lf 7305703374689027883040) (lf 2023603) (lf 2023603))) (node (node (lf 14563942553) (lf 11677319173) (lf 14563942553) (lf 14563942553)) (node (lf 9002857884217955877012) (lf 1144050653250650166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 6051252710184853962766) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1153049059096592422) (lf 1024123) (lf 1024123))) (node (node (lf 158331889188880) (lf 16644087928) (lf 158331889188880) (lf 158331889188880)) (node (lf 1135011022429913260) (lf 139654889193596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 122610245099679) (lf 6493974571253223391252) (lf 122610245099679) (lf 122610245099679)) (node (lf 3293453) (lf 140751985573976) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (node (lf 1297089471455625232) (lf 16912449543) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216672815) (lf 9298122895628379537484) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967038111) (lf 7305631310497920057364) (lf 14967038111) (lf 14967038111))) (node (node (lf 1646737) (lf 3350935) (lf 1646737) (lf 1646737)) (node (lf 15637881001) (lf 138549069316192) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 882808887701962812) (lf 6107521091) (lf 6107521091)) (node (lf 109412288176133264657432618) (lf 8560036930209727168534) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7674638256168252850316) (lf 3441009) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8781505959783715651750) (lf 1135002771931267118) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 936838891842076684) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 7231952427191074488352) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707979) (lf 963865986829303854) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638441930775) (lf 119859250413626) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348821) (lf 7305631307199385174030) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 7231970450385677025328) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1597575) (lf 3195163) (lf 1597575) (lf 1597575)) (node (lf 10773132748219717271556) (lf 117656670437462) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14161633475) (lf 1135024762163822678) (lf 14161633475) (lf 14161633475)) (node (lf 15637979301) (lf 6936768486617095995412) (lf 15637979301) (lf 15637979301))) (node (node (lf 11476885643) (lf 3440973) (lf 11476885643) (lf 11476885643)) (node (lf 6862972516324592599178) (lf 918828887084285996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124496039062568972) (lf 140754334498910) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389500973) (lf 7305793441184017317910) (lf 8389500973) (lf 8389500973))) (node (node (lf 46732801155093) (lf 3506553) (lf 46732801155093) (lf 46732801155093)) (node (lf 97318457409704) (lf 136351522422836) (lf 97318457409704) (lf 97318457409704)) (node (lf 12544308434414017740820) (lf 1153022669072302092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023543) (lf 8560181050895361425440) (lf 2023543) (lf 2023543))) (node (node (lf 1319067) (lf 112159112134710) (lf 1319067) (lf 1319067)) (node (lf 136901614280873) (lf 117661435084876) (lf 136901614280873) (lf 136901614280873)) (node (lf 136903762043093) (lf 7305703364793423233038) (lf 136903762043093) (lf 136903762043093)) (node (lf 14093884496544902529086) (lf 1153043562209460272) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1613957) (lf 3260711) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 11544018988) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 846754801915494414) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7010609506107596963860) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 130304007577765) (lf 918828888426643500) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415751) (lf 6493920523659648335884) (lf 14027415751) (lf 14027415751)) (node (lf 1958119) (lf 1153018271965249562) (lf 1958119) (lf 1958119))) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482805) (lf 13690830902) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1153049057351761932) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 936852087592419364) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521357615255) (lf 13690830853) (lf 88521357615255) (lf 88521357615255)) (node (lf 105016045559979) (lf 119861129461846) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696389844703002698) (lf 8560181040999756775438) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 141304359002361) (lf 1153043562746331192) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 335889) (lf 3424567) (lf 335889) (lf 335889)) (node (lf 7046766631) (lf 1294448) (lf 7046766631) (lf 7046766631)) (node (lf 7047028807) (lf 846766896543399972) (lf 7047028807) (lf 7047028807)) (node (lf 15638257833) (lf 1153040261795479572) (lf 15638257833) (lf 15638257833))) (node (node (lf 1140973581) (lf 3424615) (lf 1140973581) (lf 1140973581)) (node (lf 34637770711055) (lf 112161863598126) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071978771065159822) (lf 936833394283855884) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 974899) (lf 936838893184253984) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 11543085063) (lf 3825475609) (lf 3825475609)) (node (lf 103915996995749) (lf 117655261069366) (lf 103915996995749) (lf 103915996995749)) (node (lf 122610110881943) (lf 6493929531958414721038) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641107641) (lf 8560118003799113007142) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 105014031999119) (lf 786437) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656064114732) (lf 16912449632) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2072789) (lf 936831195797438484) (lf 2072789) (lf 2072789)) (node (lf 3383707) (lf 1153043563148984382) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 3195157) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 17046683655) (lf 1335331) (lf 1335331)) (node (lf 140200551768223) (lf 9371981929517390020684) (lf 140200551768223) (lf 140200551768223)) (node (lf 53332690018337) (lf 1153009475469443092) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7379454317793767374980) (lf 3227973) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 138549069316208) (lf 3959791659) (lf 3959791659)) (node (lf 14698520779) (lf 999902478013808700) (lf 14698520779) (lf 14698520779)) (node (lf 1941675) (lf 936845489583030294) (lf 1941675) (lf 1941675))) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 12080037940) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134467) (lf 7231871351402665394188) (lf 14430134467) (lf 14430134467)) (node (lf 8389566549) (lf 936852087323983904) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671579275) (lf 12080685108) (lf 10671579275) (lf 10671579275)) (node (lf 93696104730989123407855638) (lf 136351925076026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287348761) (lf 1153009475066789902) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756268) (lf 1153024870511509552) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1335443) (lf 3211553) (lf 1335443) (lf 1335443)) (node (lf 99517413499043) (lf 119855693693018) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 1135026961187078234) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 134156258181284) (lf 936845489448812564) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 42332338626571) (lf 3391829) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941055082509) (lf 102266124582956) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 6493893502061884063756) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941677) (lf 1044949472826425366) (lf 1941677) (lf 1941677))) (node (node (lf 10182981059645083369476) (lf 3391869) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1466419) (lf 918833286473154612) (lf 1466419) (lf 1466419)) (node (lf 119311307530389) (lf 936853185493450764) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121147447) (lf 1044949473497514016) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269901) (lf 8926265398) (lf 1269901) (lf 1269901)) (node (lf 136351858458776) (lf 13691125836) (lf 136351858458776) (lf 136351858458776)) (node (lf 136903762026697) (lf 1153018271159943182) (lf 136903762026697) (lf 136903762026697)) (node (lf 141304358953183) (lf 8560136028093227171896) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 581639) (lf 3359023) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 1294390) (lf 127004935774371) (lf 127004935774371)) (node (lf 12027736550504451858438) (lf 1130531059751780372) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1108013067185733798) (lf 1153024868632461332) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1215997189231337478) (lf 3490139) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 103915460010125) (lf 9298113870836938735660) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730823) (lf 7969660049559096819724) (lf 16040730823) (lf 16040730823)) (node (lf 1958063) (lf 1153024869035114522) (lf 1958063) (lf 1958063))) (node (node (lf 7895918115861830975622) (lf 94568603549701) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 33538930286629) (lf 786486) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775720983) (lf 6493920524759159963662) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164280) (lf 1153030367264423972) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88521357582479) (lf 14227767301) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 136353804124246) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070931) (lf 140751448162318) (lf 14967070931) (lf 14967070931)) (node (lf 17249059068) (lf 1153029269363392572) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 598057) (lf 3211577) (lf 598057) (lf 598057)) (node (lf 3825606697) (lf 116558836662356) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 140754334040102) (lf 13490512069) (lf 13490512069)) (node (lf 1117020816129196200) (lf 936833394954944534) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 3288473613) (lf 3211625) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510351) (lf 11677728814) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 6125039685380314759180) (lf 14027432081) (lf 14027432081)) (node (lf 111830139851395718072385586) (lf 7305658338692754096160) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 981879285692973100) (lf 10805780631) (lf 10805780631)) (node (lf 101716973625493) (lf 1117012562409111606) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631447) (lf 7305586271203111387150) (lf 122609976631447) (lf 122609976631447)) (node (lf 136904835801273) (lf 8560145025396877279270) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7010483411371519295630) (lf 15435874309) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107373) (lf 138553901154406) (lf 12685107373) (lf 12685107373)) (node (lf 53332690034775) (lf 5903651739295679725588) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260681) (lf 140751448604740) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326229) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 1117004866700378188) (lf 12013838499) (lf 12013838499)) (node (lf 1144019321196232862) (lf 1135023662652194900) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193520556769312) (lf 8560027921910960783380) (lf 193520556769312) (lf 193520556769312))) (node (node (lf 1812062219) (lf 3162439) (lf 1812062219) (lf 1812062219)) (node (lf 11611234467) (lf 783720896786710572) (lf 11611234467) (lf 11611234467)) (node (lf 1663115) (lf 140750239850558) (lf 1663115) (lf 1663115)) (node (lf 2056395) (lf 7231952421693516349462) (lf 2056395) (lf 2056395))) (node (node (lf 10403111059) (lf 3506547) (lf 10403111059) (lf 10403111059)) (node (lf 62125695688721) (lf 837768494254080052) (lf 62125695688721) (lf 62125695688721)) (node (lf 8043744303020015894674) (lf 7305703363693911605260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040053) (lf 936853186835628064) (lf 2040053) (lf 2040053))) (node (node (lf 12550627467) (lf 918833289090400308) (lf 12550627467) (lf 12550627467)) (node (lf 31339772813353) (lf 9298122885732774887482) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 1153011674090078222) (lf 66526426865737) (lf 66526426865737)) (node (lf 14020088513050675347516) (lf 936857585955946544) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 11611218085) (lf 138547391594592) (lf 11611218085) (lf 11611218085)) (node (lf 11953868503918762827780) (lf 138546787516512) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1892455) (lf 1153018271562596372) (lf 1892455) (lf 1892455))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 117659287601196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724033677) (lf 936826797213990924) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 1153049058022850582) (lf 1957999) (lf 1957999))) (node (node (lf 12147957909) (lf 3506557) (lf 12147957909) (lf 12147957909)) (node (lf 3691405347) (lf 963869283820683316) (lf 3691405347) (lf 3691405347)) (node (lf 16443449557) (lf 936857583540027404) (lf 16443449557) (lf 16443449557)) (node (lf 7986798679) (lf 8560289137286418513952) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319061) (lf 12482723845) (lf 1319061) (lf 1319061)) (node (lf 1531963) (lf 117661971955796) (lf 1531963) (lf 1531963)) (node (lf 1117012018962530456) (lf 936852086116024334) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 141304358756543) (lf 936856486981173304) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1630343) (lf 3211569) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 963872585442574394) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036163) (lf 140754333909014) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243913) (lf 936856484565254164) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10671497359) (lf 3375457) (lf 10671497359) (lf 10671497359)) (node (lf 8707655931444491223180) (lf 810743597954924590) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040730767) (lf 6493929530858903093260) (lf 16040730767) (lf 16040730767)) (node (lf 1657386792662138928) (lf 1153030366593335322) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1253401) (lf 1294471) (lf 1253401) (lf 1253401)) (node (lf 93089501971846011145191444) (lf 16912449590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 7305577264003856629774) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956299993) (lf 1153049058962374692) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 122606352326799) (lf 14362001413) (lf 122606352326799) (lf 122606352326799)) (node (lf 9224227823600260169882) (lf 126458467762266) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698586317) (lf 5682272796012252938260) (lf 14698586317) (lf 14698586317)) (node (lf 3195139) (lf 140751448539196) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384583) (lf 3359035) (lf 1384583) (lf 1384583)) (node (lf 11879653543) (lf 117658348159062) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 140754334122032) (lf 14027399365) (lf 14027399365)) (node (lf 892971) (lf 6789122477532624715798) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3342697) (lf 11879456911) (lf 11879456911)) (node (lf 131404458762415) (lf 138550143057966) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 7231844329804901122060) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 1153012774809681952) (lf 2007219) (lf 2007219))) (node (node (lf 12416393365) (lf 1135001673023848492) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759972) (lf 139646433230902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 5903651735997144842254) (lf 135804116066455) (lf 135804116066455)) (node (lf 9187586568371679461560) (lf 140751448358950) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140627843072142) (lf 1089648) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905971885) (lf 17046683760) (lf 139100905971885) (lf 139100905971885)) (node (lf 1576329145255452758) (lf 1153006176934510612) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3195149) (lf 140751448621126) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597573) (lf 3277079) (lf 1597573) (lf 1597573)) (node (lf 801734203301724323) (lf 116557158940756) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 13356277955) (lf 981902374027870294) (lf 13356277955) (lf 13356277955)) (node (lf 15906709701) (lf 936839991890591764) (lf 15906709701) (lf 15906709701))) (node (node (lf 13624254603) (lf 3293511) (lf 13624254603) (lf 13624254603)) (node (lf 12550791339) (lf 9371729710346070769708) (lf 12550791339) (lf 12550791339)) (node (lf 42336231399437) (lf 17181573219) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389533805) (lf 936852086652895254) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 11216124826914660876304) (lf 119858847760436) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 64327403610133) (lf 1153018271025725452) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980549813) (lf 936856485370560544) (lf 16980549813) (lf 16980549813))) (node (node (lf 120409073901723) (lf 1116991672560844852) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 1135009369001033786) (lf 66524279119913) (lf 66524279119913)) (node (lf 103972048106303450790821912) (lf 1153012773601722382) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980484285) (lf 1044949474571255856) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 565253) (lf 3309861) (lf 565253) (lf 565253)) (node (lf 1368103) (lf 139646903238768) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 138001326563388) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563297027211302) (lf 936849887495389204) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13758472331) (lf 3211609) (lf 13758472331) (lf 13758472331)) (node (lf 103915460059301) (lf 11543642156) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906480325) (lf 5682263784414951669772) (lf 15906480325) (lf 15906480325)) (node (lf 8523735143) (lf 1153009475872096282) (lf 8523735143) (lf 8523735143))) (node (node (lf 10256632912558071889926) (lf 3408255) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148170899) (lf 9372080995515052818484) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 999913475881549836) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130791) (lf 8560081973902582349860) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220749) (lf 102263507648570) (lf 1220749) (lf 1220749)) (node (lf 94905178124558541550600218) (lf 14227996756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 8560145012202737745934) (lf 1794139) (lf 1794139)) (node (lf 9445881521099734106302) (lf 999913478834339896) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598023) (lf 3391797) (lf 598023) (lf 598023)) (node (lf 1384489) (lf 14362591318) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 828750299010629664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642281) (lf 972891878654148628) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11745222795) (lf 3490145) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 95665028251694) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 8559964867118130970636) (lf 16040845455) (lf 16040845455)) (node (lf 958547) (lf 1153043560733065242) (lf 958547) (lf 958547))) (node (node (lf 5972893719) (lf 10604306544) (lf 5972893719) (lf 5972893719)) (node (lf 93091568025196665124454420) (lf 1135019264605519926) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748167) (lf 8559955861018387841038) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775325369) (lf 7969786164642314584102) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 122606218076311) (lf 14630469637) (lf 122606218076311) (lf 122606218076311)) (node (lf 68723570860077) (lf 139652607492186) (lf 68723570860077) (lf 68723570860077)) (node (lf 1794253) (lf 6789077440436839301140) (lf 1794253) (lf 1794253)) (node (lf 3326211) (lf 140751448555582) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1384581) (lf 3522875) (lf 1384581) (lf 1384581)) (node (lf 12416524453) (lf 119857371545690) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 1130531062167699512) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 8560009908611962896406) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3457387) (lf 14026940557) (lf 14026940557)) (node (lf 105015105904783) (lf 981880383795314734) (lf 105015105904783) (lf 105015105904783)) (node (lf 5839151123) (lf 8191075021639542636556) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 936845490254118944) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 11678031918) (lf 14564139161) (lf 14564139161)) (node (lf 9002857885867424645268) (lf 1144052852273938486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 6125039686479826386958) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 7231952435987167510576) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 16643981319) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1564735) (lf 954875277631717452) (lf 1564735) (lf 1564735)) (node (lf 17114587355) (lf 6789122476433113088020) (lf 17114587355) (lf 17114587355)) (node (lf 3326221) (lf 140752388227166) (lf 3326221) (lf 3326221)))))))
set_option maxRecDepth 524288 in
private def p38795 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24a440080caa2b31e1c3c582f5082d1fb648d87ed00e1449603891250445455e049804901964556400892922a720b408a515182e2023a89cc205227216828a7c8bd103324a440c491192622444377514da29a2abc1ee8aa0a29b0f7c1f08b148fdf1fbc038513783fe44dc40e514b917e203e495880ea29301c40599147a2661faa8a2c831040d217642e88d51011450e08581409f5b05cc0a647f79f5a1fda8a0c94110cf248c43349139246244c377485f9262217a460c91b118144fe416913d9252200289dc1ff2273230489bc91b106144be8978b90a26b23a443e513392561fda898c17d0202023a897c40316ad44b6081808ea25705fc3b951298fee24ac40d5127915a1492892c8390fd5448e43c88648fdf1fbc0958901102544862d1837f80e20dfc46140c9809200e404980e70192089c402883b923620ea88fc0f9011d44760bf808e877f0a3c1ef83bea237403438786750f1d44660c8901787de405a88bc34306821232863c7870d9a431a88ac7870e861b143df51138f06100c46f5035a06a231a888c101041943ae87587be9173248c45c510f820a023a847c88910fd23a648588e89277161c80147a78f06100c84746e7927621dc3bf87a70dce0ef2886c8d90c25442e81d892ca21313ec2f785c6a20f04142789105811a0cb2881c93111b1440639886bf0f4943fe14183b4a1fb11ec04750fb831220b4412c929104943e641990f786fe01c287ac83110e3246c43850f38d3e1b5243ac8d510e943c627d8558a1df1e2c20587c2a1db1aec3f350eb8dfa0f3a874c6bb0f4923fe47f8686a1cf1d143de50bf8f161c0c1a08343217e17523f0c7e1125d42a63c084850d4a42a2872c78b053e102c36687c50dfa0f5a85bc0e109cd1f9e3c088c90fce42da871c78b053e102c36683cf0dfa1f1286fc6b521bd438614c83ef21bf030c16c47e7918e1e943f386db125a1e3a86ec93d118d42de3c085cb0b9219f485b47ab8efe1eaa46fc7350f5123263be893b127e1f9c3f0892d119243723f1c7e311bd41e60389079074943762e585c90cea1b7c3c750db822e055286cc6bb0e6a1e92864c3ef064d16de35390c90f4916ce2d9808b0b6d435e284850b00690ca63c5840d0f890c9e1948085064d421e3c5819f216916063c5840d210d15ee2c086fb0af54356361877f0e6a101c3d350d3892e124c01a50d18efe1e3c42a90cf8efe1cc435f87a68c7f186431f50cd8d8e11743a38650a197122c85650c990aa1e52863c40b0f7d431613d82750c5d23e63f388f90d0d23ee34382e911f624c442848cf8fc6233a861c9311191430624d90bf893200d2246c491091a00d285ec7a5206740cc46450bb8e0a02a4213811f006942e61f886b305a942de37287a4a16b14342fe85d49153242c45450b38da642c64978931120942be8058902909f1a8c84a86d3109e24f448150ad8d6a41a2855c4850efe42a649f87e1119224ec3f3892d0f1e1b7c2e350a38d1a428c31784530de2192a853c6bb214b1dfc3d350a38d1a122c249862f0c621c8422250a18d5a1a6a84fc71d0d5618ba84ec21b04b9426e070829f08120c2a84cc6af20d12156841893a8fcb1f9442a48e79246239a84bc29105d14256146831305d10ebe1d78686a12703f4195509181860b6a847c33507794236148833507851e963bf87a4a117231c49e88a2a11305fc1da508783220f5a842c8c7210724f449648539216214a840c2550d92096283fc111027541f602a82550d92414283dc3a300e241e6439837f92021fba1bac3750dee0dfa83bc05504ee0bc412a5075901e3eb6495882e822b03b40fe4113822a044c382406380ce018c04a80b29c970cec1e7434d8dfa1c0c2bc434986920d2c1a68fac8693392c1a48e40a0e715742b28704a0df41bc7954ef9a0e63be41398f02a0e709bc1388f0aa0e33cac2368f2ea0df1194792506d808605dc047506b8c8e11d482d4f21a0d63cba78ecf1d1e4e118c7904f1d88ce11ac78e506b88d63c7a834c78b05321a6a833c17f09024182832c6c709161a6a771cee31dea09847744ee384ce09b4771506384c609c477a505b80aa416a830c05504f2023a82fc4110d9a105282ec26f0741123e14a86b5091e1a6a82dc2590066117a82cc05708ea023a82bc7870e861c1282ac3b3011619ba41cc92b1071413602a904ca0a309d4828505382f60832828c05504260962827cf2f0ed63cc2826c259003a023a825c011000a000403884490fd2225e49488968f2f1f9c4968796a0930a6416d81af07a9411e3c286ab0e3a1e82822c47f011d410e8218797125a1f9c43b890f077a1a0c37750438ce619dc37783bd2083244c491887aa07f020c2da503d8d9e13aa81dc93d10ed40e63bf83350e6a0f0c80f87a6a06f409c3085035927a235a819c7e1127d402680485d4a063115c01a502f86760df2816c5870c2140ae40e891b1009404e3c49012a05311e43b85027a016235a812c7890a1a17e424a85d4a047110c31a50218e221a9c1f08790a03f24fc43cc93110f1407619983bca03711ec33750198efe231c46487e70fc224b449f878f0ce21e9280bc29907a540561cc8750a027125428685d4a0231a1c49f83af926223ea1d6c3af01120eb2807c7090d4a1e42806c78109ee171a805c93d1275402628985150069401e04180890659) (ReplayFast.packedGroup 6 0x1e42909c6c90c95484610b823c916b22d449b520f842618ba906d1a7126d482e29084a1241322a445952078d8a1d0c23984810c95034e15080d30615481613d8254a40714747355201a186171a8ffc7710e360eaa8fec70f237147ee217888700e147e6471891ca05319ac814443f8d5a10fc31651f7922224fa8fac29f061d47ce46788fca3871aac8e151f18142038a8f7c111029947b63f0891ea3d7045c8f4c1710299479e14c83d4a3cb0a1c337510d8b0e472c88651e39162232a8f0c3eb07a9477e38485932396247c3a851dd85060eaa8edc30b061a0a7412c51d984ce1fb28ebc29f079d110e3568442a327464c82151d584760dda8e9c93f23a3430c82151cfa10a1e428e6c6a70f21472e86187e1126147263eb8802a38f20643ef51c58e4218b28e1c71d0c59470636691bf8e7a1ef28dec485121146ee36690e6a3731a943c751b78d5a1c84221c4430c5946d638491b38d4a46948d8d0850f1d46be35887a0a35b1b2c87351ab8b1a400a8d4c5930c21469e3f18610a34b13ec8d1c4850b8d467e38a8772a32714848b2c8951195458e08b814ca2871c2c2c9874ca23715ec2bc8511029944262c6874ca1d70a441e150ab850a19ba851c73d212b1b2c3de44e38d26138a848c41f08bd423646785c6a1071f543ef50498b121d32821c485201940e601c9162a03b1e2c82450098efa410a49ec051233d16de3be85b692631df488d484f8626213a495c789201124a63c390ea92471b1c85149218d3e42aa48dc4032071246630c9192922f1e2c8b249158f064072487c04b2285242e3bf9082877f1e0c1df49098f024422480c6bd212923ce35a909091e3100484648df8efe237a094c03b025118ee30c863a845300f41144225807a0892113c03d044d088e01e8222886b00fc21a4431807e10c2217c03f085d10ce01f8432816f00e405b40b3807202ca05ac039016902e601c80b88287012c0a14141809605020a2c04b028904fe025813e825b00ec09640cd80920332065c0490195034602480d0819f0124067424b809a092a126c04d049909260268248826300ec0984437807e10da115c03d045504be01d812e825700ec095444b809e112a226c04f08991126027844888a3013c228444f809e113a3d4c77f0f5118f630c863c914b24c445248af926222ba3f8c93d0fe1238e49e88e290c724f443147db92021f6a448c9011121211e4808846907b240441e47fb92021fea470c90111e5216e480885a900f2404403489d920222723ecc91b0fb1226e48d88f0911f246c44748459236211240ec91b1039204648d88109113246c44d486b911221aa45dc8e1117522d647088b49157238445548ff921623fa47bc90b121122c6491892090c3248c4304895924622c2443c887112923d644388f6918b221c46248a1910e228246ac8d511e9221646a888490932354424483f91aa20fa3ebc92b0fad2236495888c904f24ac41347d592521f52469c92911a5210649488408ddf246437748fd922e1bba3f9c9150ddd1fc648786ee8d0f23f434340718fe601c23f5c7f100e11fa63f580708fbf1fa403840178fbe005a3edc7db002d1f763ee80168fb31f6400b47d78fae005a1dec78307790f0e3c183c287831e0c1e0478f8efa1e3a3cac77d0f29403e3be900e8f5b1dfc3d645cb8f02172a2e3c7810b8d17263c085c88b9b1e042e64fad80a63eb2870c6b521c1405e3c59016a2331e2c88c50ef8d9a43ba873c78721cd427602a909ca0fb09d483e508180aa420283fc04320fd42e614c90b8a1371b3c84d50db80a6436a85ac7892169392e3c58e4aa0d709ec835425580aa095212bc05504ad096602a825884bb015412e445f80ae117a3e0c7870f811efe3c387be8f871e1c3e147bd8f0e1ef23e2c7870f89096e02a825a87af1e2c1eb45d58f1217520a7c053029d0546029815082ab014c0aa415380a6054a071c05101c5031602080c48277010c09d414d80a6053211ec045047911160238444879f1e2c1e743d18f160f421e9c78b07a50f563c583d4a0431df481047a18f0a1e828c7c77d231d30d63be8c349a170ac41568d0a8fab1f5400b51a181e23c228cfc0e301464676052869aa3372fd457b83131585466622f84250e09465e15282a30e0a465628785110069464e35f863ca323014402a8308a31f1e043c18b9aa31b1c5c317877304fe46128c5ca870be22a0261ac7810efe30d28c4c0570af540a638b90290c591dee3a087190b4e1dd23bcc7790de21dea8c3c49701ba02aa8c2c7710ee605fc1d551838e3214c438251818916139a8bfc5ad0af545ae38c85af0ee121fe14784030f4e21fc444916a8f2f1df43cb51038c321b0439c917e925f440c497517f848e18f2373c77d0dcd45f60b1907a8f231df43c8517b85320b5a8bcc73d218d2136485884ca2ef3d2472783531f6145d61f5902f8086011438d902e8f271df43c9501d852240728b9c2bb0d35420e27d85f50b911b9e3c890830dcd21de2fa87a48f2f1e5c43b51718abe1c128b7c3450e0945b63c1829108020ef28b5c947219d45a6021804506760fac1be516790a621f2820d0410ddd451e8a38070a2cb0bbc17a83d6a2c701c48a380b8a2c3010c02385450b0a1842463c8c7127a457e46b8610a2bb169c2bc515b98ee31a41578c448b6f17c42db48018092)) (q (ReplayFast.packedGroup 6 0x23fc3f952f1a5e242929eed227088a107c2bc53db86621fc29ecc42b09414f5e46789370f294f5635d86a10da14f4e14783bca7a3194c8db522d8e064e7c91683d4a79f1bf41bb53cd84761abc16a53cb82fa4f26081820ca78f402c85253c58d7617c449087a4a7870cfc0998378a7831c441ee8790a77f42bc3d252778d5e49da94ac78b25294ef685786d0a7771c3c3c753b9a206091c9dbc8eb10d60e4a9dac4f101f213aa9d9c11902364bd63b2875b0e09051e0178029028e4bd29d8c2e704914ebe1a98222a75b05c43b3875f275705449d4c11b02321c129b9c48b0d9e4dca9d3c4491017228440553a5805e073c92653a3821604b29d0c6890d261312259c4c309661a6a9cfc34105460f529cec12927370e849ccc87510294e5e357862ea72b05c413c83b0909718e4125844f1142212a9c9c819027d4e4607680390096042c3f7538f82f603d487e538d88fe13c29c5d13b0b394e261b7813aa69712049a553878e4618d2274c8a11045138e27184e8a6b71b143e24837a6b620da9c2c8870ffd4e0e3379381811216ea8ffc47f08fa023404591ff07654dfe08284f0a6fb020c2dd537b897613c2966c08925994de609f801304914dde9b8812aa3031b2c8c053758d9a103c3e153738d6a4a7a9b8c887102d4dbe0be85baa6db06dc71b53178d3e4c5a9b5c4670fd94da6046832aa6cf1a3434c82d4897b12bc25e869aa3df05b48f7536584d600f4025815d21ed4d8e2dd85b50e321cfc382452d8a5a14ec382536182b2042c095935fa6ae032a9aec8e90fe54d6e420824aa61b03cc9865359812203329abc81110094d5608e8704a6a7042c095533d82164cf29a8c27504a91ff6036806900de088c41f88150ffa4d3e094800d01654d0e0368069001e004c9a1534d8ad605429a5c76f0cdd4d262a385b4a68f1dbc1d853458ff202ca9a1c0b3259e04aa9a0c10d02554cfe25a8444a67b243c99dc81b2673203c0955337801a02d299ac841106d4cce41f8814a6630e24108824ca65f198c848532181264c82996d13310050b06357869b058218ba995c12925be0502994c33f00694c9e04980cca64b01a403782b106394c86065932110054c8e087818b028220744145321a26602d298fc0950166062c41287f4a63b1b8c375931ba14a407e80f83bca633125430085d4a063465497a8579029640c298bd0b30f1d4b7686992dca62b0764989c10120a54c460ad92f9021e201440e8140a1fb011c87e530fa29a2ca456183db17214c3604c80c4a617104c0708414a46b17d491a53098a2e1c12983c72521ae1512982c671214941068208914a60717bc7d153018fe2247297fc33520114bf6087813ea5f703ac0748efea5f3025c06552f782ee0df28acc0f705ea456449e52f5a32a15f2979c083076542462379090a5e322c44a052ef8422088a976c7ab204f409c30a52418f160a7c920523b87aa48ec1e852e985324ba496252eb85320f4a974c6f707a94b9e42a8794a5cb13d429252e382de054a970c12925bf203c40d52dd8d8e1a6a96dc5e117b14b661989274a5af0a7c72552d584da43da969c40b053e431c37e83d6a39b1c3c8e652d181664b3e3fd8812a59b020c19552cb890a129a964d0f725914976205925ca593230c2cf52c7a32e0f3a962c6b307e21e82961c6a50f294b0608b814ea57f1b9433e85c6a5230a7c94891d6a57b0a641f783cea577251449b87ab0f5219c436d878ea57310443df52b78d661e8295ac7250e094ace39a8b52a5631b1c3a3845d0c954abe1ee8914a55b1b0c3d552ab8e1e1e4a954c71f0f414a9e2f38bbea54b1cac48952a3852a0b62950c29506154a7e14a869a95931a94564529d89ee172294dc6cd08161f1294cc23b06f9392e1f58e4aa52f06b40d38e02a4e70fac93952958676465c725525982724962949c6df23714a460d883d6a51f0f24382485990b221c41d251d58e464752946c78f10aa1ea2945d19707a94a2624592298d8e48a2943c7230c59486638b9218a50b1a042e3528387ae06c41e752818d4e1e3a93fc73f0ca12cce388870f16652c2e3618b0aa4fb08ec1ba45598b12156293dc6a5239d49e619d83d4a4ef08ec3174ac98d4e2b2293ac6190e72244a939c33b07a149c646487a8a4df1c9409c8544a4db194c32644bf897e1a6a87cd0f903f949ae3f68804a4d3023404485bca4cf091c7b851df8e5e477a932c7092371498e34c82d8a4c305cc0a9525f84f2096a92ec6cd053e24a285dc7b50f6242ec834525b810e083292cc72506f1495e0bd83b2a4ab1f8c4935253810613c2928c33b06f1479e1f791e6a49f0b4434d524d82de0532925c80f0fd1492611d92478d5e18d2922c0830b79490e38791b9210a410a920c6cf0d3548fe14c83cea47b0cec382523b853e106291cc8951162244c292834b0ea148de46789450f5148d63948709203148ce49f87e10f1d48c614c8e4aa45f0a8c916c2a521ad487627b921ca4331cfc90c522b81f213c2914c45d09c1110e3318442a44f108c22252258e861b143de5019a032171c33a867d0f1e21543d252238e26244a90ec70f239640642e3893f2439488646c88d70fc2402c3c786710f49487e80585c7243b19f43d2521b8ee2192c2c284470aad4866331920ea42f233c2e4520f8c96193c34486c9218a483c12a521590aa) (q (ReplayFast.packedGroup 6 0xfc23490f6a8d311dc25a85410889519e04b80cca8cb154c988c0e92621518e0288073061e0caaa30ca6d14aa100c527545f971251762018b4ea8b70d440b18128a8b30564a2bc10b027d51561c283a0a8a711f49bf545188fa16f2111c0130445513e1aa92eea89b03cc04c80e2a897011402082daa89343dc3a5944790e60e92a22c0ed28870254059544182f214e42de52f7875a4bdc1d9512584224492440c811110150fea1f87e8a69f1fb43f487f9101e4d3aa1fc80f026150f6074943b8fda2014065543781ee50ae17a832aa853207c0a053ad810a020c1da5395811602341da537b82be153c0a0914f0b394d3607390f6a4ef03b404a80b323771fdc0ff5141a72620b289cc15b0281416e06b84e6948b1edc3e845c98bde13ec2e44a3ba26602ca51ac47701fe12dc278499b81fe4dea3bcc2870755192635d87292149188e391927680bb012c02e8d7486ff0dfc2ce405f8d121a3c185405d9892013c0268dc91b3e1de432386490c4601743b887730ad64eb202ecc49009a367c0278dc90ef2192431193a900ba26846e8405d933601346cf93951b6a31240278dc90ef2192431193a90c8e375431b805f00ba1d2c33088e1118650dca15815093ff086c1a249c5a84e26ce357862c8ef301346cf804f1b9231243bc8259005e086c311943320b60542311c7210c4526860b9934c8ef301346cf90511b2e013c6e4808d01121de46e8856b08be00c40a84779809a367c13c8db504f63754044899b0c4614642c2874b0ef226841a9834f1ac236ec08881b52852363a4cdc623009a367c0278dc9027a31243928a35133615cc2b594331ba20cbc10d833b13fe096412e827b04f246ec6ea8db50e9626cc4e28a4514761cd420183932282433a4ffc04f1b9211744cdc04d1b3e013c6e489ff133605c40b9905b1b6a3744323874b1ba9266e4cd86230e4a01346cf804f1b92312489c49ff946a27faa15c6230a32016c02f816f02e6363c6e8942b0b4528d64cd86230e4a0d1c28c804d1b3e013c6e4800700b631243a48a351ac204b440b88c5286e41ac89c817102e61de2a1bc6230a32013c6e4805b00be151c2b5859f1ba128d6088816d02a21c94a1983650ef5266e4cd804f1b9211cc237808b0c461c942a28a218a0a142c0a8499b8272188a4a6c1730ad6252e23985b88c4725340278dc9144215ac6e8943d1ac2252c6e187170e46188ca1d8dd4929750f46b09437009e3724510856b1ba215cc6e98547129a01346cf851d129650fc4cd8a3500a6183c6c78dcf02de040c047906104ea36d41a98d96a87f14746e985470016001c02d805f068e1c7c0968813102e2244462842f0b3a12743078d8f0bd6069c809543d929a1c8c83f5437809e37242388dce946b002c02d805f0b3a10cc516c89111852886a1b8dd1009e37240268d9f20d63754a1e815102e236d43bc874b144228b42c38a34a87b25340888d610e2e1c8ca1dc94d009a367c9ca8db50e9628844d0851d06a6370c3158d96a86f013c6e4894d02e611cc38b85b8929b01346cf804f1b9231244a681730ad611cc89cc15100624ea4324845e929b01346cf894d04f209ec3bc8db5286e37424a6cc49009e37240268d9f2272363c0b7894d1b6a50ec0a8802f2752192412c543b809a367c0b7804f1b923124a19821b04b250b41d9494da272363c4a681031b9d50e624a84e6929b44e46c7816f129950dea1b8dd4929b01346cf804f1b9231244a68259005e086ca198150929b37440268d9f009e37240298c490c8e1924a168dd527521d2c0a8894d08aa023aa19c5710aee1c1289ccdd1009a367c0278dc9189250cc2b885770e0a086c89c825904f609e46ea87711b6a50de3a589fea273013c6e48c490aee15c438285471ba250ac0268d9f000e016402d8647285a375489c874b1b6a4e541a383651ac250d6102882f101e04a289cc05900b6017c89c54339ba201346cf804f1b9250cc31b86470c9250b46ea8c49285601346cf805900b6017c02e94351b6a1d2c102883111361982a1ac171272a054419f811b0e0950ce0268d9f009e3724848905120d618ca82dc08b0112416aa18c27904b150be088816d02a150b632386490ee150ae0278dc90c1e373c2668dd2a853013c6e4805900b6017c0a885470ae615ac0fe8dd31ba220c430788c10b3941fe0b6907ea84f084c11e4f5b85ce3d6aa12c277050a193aa11c34105460f3aa10c651240a192aa0fc635050218b2a0ec6ad087618d2a0dc6b505b5506607e81050989505e3ac87630e095056029805103f1504e0cf849b281d504615283d4a81f067c15283d689371c0c24d42a58d320a8c152892aa81b1cd485252c58e2a4b12a05c747256b141495a5409923a1d4293dc73309f640628d2d27b2349501e90a87a4a80b1b2c3058328a8071e3c8f6874ca8030cc439d87f0a7ff117495893f70b0619447d6827b005e09529fec5fb0f894f8e9f186d0a7f705c40a953f991c624b285fc93511ee1b4224dc5d5093642fa9fbc45d0e8e15e243bc73310ed4fd63f69144a7e71abc16c53f18ca61b42901cff12406400a9f7d00b22014ca614b829b26514fb684789472149408e3909022a7d7067c98c485781de0c74059913310ad4fa6852867f07794f9e43088b112260d6c28d8750a7cb1d3c9f1c8b1120d4f863a3864aa7bf) (ReplayFast.packedGroup 6 0x566e0b8814eab33194c369559781ae138aa08c19f28215656088814eab2719fc85250c18e060cfc86085d4ab2300cc212957aab1f08bc10f558d8322562e19d91e6a7cb4f943695215a42a4292ac4d3c122164aba9e9c33307b64f4aac3c3990e5e1d3aa55c161295540c63039030a5171e2c94552c78f164b1a808c77f202102a634b80a8aaf31a7cabc55778d3e55daa75c08d29d54c1e0b09306a9f30594a7c54b788c652da1b9c17706e5518e03b94628007013c001546d82c251b2ac2c4710b694e760b1939c9097119c42551978f16465a8ccc05723314fb639a93eca5530fd49544a2d88ca28b2aa6c46d2a99538608794e0828f01f40a3539182b64e429a5c28726954e0e2409382a7731ce49dc531d8cf24c72886c5ef2219464e27b9192909f1af4427557d866a55f2abdc6c52af5503635d940caacb057cab2554782c6551a896c053225952060b19480889711ac225548382be520aa27c261289d560e0b0812aa643039c990538f850e4e3a9d7c26b275d55c63a19570aadf03f4ab7556b82e655aa09ac17d2981006e09a801aa68f0a1c9a354f784f653daa46c74529194bbe13092eea71305dc9c452e987e24ba2ac0c0e7264d2b2634f8ac888871c5c22149198e622462487c159121d23c63c188f080bb012402e535b8e864d6a924c723249141f6109907caaff1b3c070830ea7db100c9f687a6aafb0a3c20183bcaaf71d0ca1050118c32404486740a9823e02a40d05579a4665032a9cc33f2a71445e2469117032a0f52abbd2152819452e0b2914aaaeb423c49c8792aae7082c104808ea5531c8c11d88f3283a0a6c14b8035067e04cc1be43f787ee4aa2819c5cb20661eb298dc6710cee4c6aab8c60926b54476141911caadf09f4162832caadb09f411e4a2d82be10742a98433145a167aab5c56d02a155a69cf83d5053e0952432c91110ca0e32a8ed51d0889559e3908632aacb154c0878142aac7023404582552ac300bc0a8555f8096057c3f6555da50e08f2aadc08d010e0cb2aacc26704220892aabc7170c5d555604680870d9e0caaaa9c6070af553ae045847129d6192a9c2c06f00ce02e49c2843086070a84181919caaa31b3c272554f85064b341d9554d84e605ac3f6554b81ee47c2aa4c6950d3213aa9a1c7f702291ff69a187fcaa8f0d4c0984801905a0034400554585c6519aaa1c2ff0d3520d641f8834aa83216c419553f843a0a9aa91c0ff2a4541161429044aa7b02a4053869aaa6f12d4a9b553b820613c2a9cc33d006954de29a94e8a6a3084c9a85469883e51a2a9ac6a5090a1282896c16f2259448e19a839322460ef291ec78b247954ce366840f0f7d54c619e833f21a542c685886d4aa5f1bd437d8774a28b03a48a254fba5f2043ca7d537da27a2064065800d027d0c36043937c860b0c3434a8304a81f186435c88f88b9f1c0c2e7940eaa5b1a7c9e0552b8522246a99dc10b26754d4e0ac9352aa53230c2d05527888a53a421084e0aa4b44cca725523896e0312a90c0e305be212a9aad4b308bd047e08f9354aa3f024ca8f50238d5a408aa8fc0e701695476356862eaa3711ac87b551984220922a8bc473011d54560ad94baaa271d7c3b38112a37746ec05a5511914201c2935c04924d64be2a87c1170389543623590f8aa171d843ab93a8aa1314649a45507893a1112a82c3530749540e0499360aa0321d41d254ff82fa16f216ec74907590b4e169868f05b953f624085bca60f024c0349133101e02d4216812a803700a4011801b005e4c1aa7dd02b027d53e62cf9339117d4d1e0bf9346a9271134a498432a9ef191c12c54f582fe0ecaa79c47508bd53c624085baa9df26cc11e45b982fe1dbc24085b8a28345040fe54eda98e04a2a75c73f076553a620f846f0889539e23c85b4a9cb025405a54e38e8a1814a4854e182b644dc0a054df850e023aa6ec17d0419536e0ae8273027e53661d1945790ea208299dc1592676515aa6bc2790755535634684eaa583071c96054d3839a0832a68c09301ce032aa67c10b299153360b98150a99707f487a83a2a99304aca63c80f298b20bc0fe54c3850241623e1c6cb0f85530623e85baa6d7013c9b554bf8036008c04754bd842e0d1200cc0190042023a1b8c37106c61c12a4ec1df29394e669cc8130a977012c87c54b98e821cfc22f54b7809e10748fd437382760d941b98704a96b4244a59c6c70c9952c60b09340a95f027404f869aa93b159ca4e54ad88fa05cc2b385b4a95700ec103882f1062203c3f68007025552a617380cca84f09d4a1354a7906207f2a52c085011a031401684448fdf00ec3f7444b883a18e422554a383c247c2a50c2cb064d527e25c9496a93b05cc960549b8a0a160aa4cc4cb09ae1a6aa4bc47d09e15256231841d089210bca49c88d1131524636587c4a91f103c12a548d8c0a4a6a8d6c6052359522e2f594898362411aa43c2ef05f21a6aa42c1df2581520e2a98140895f03fc257809f018952060868353025151561329454a8ff1fac43a83a0a8fb00f40af804b08da4b52a3dc15b021e44dc09f514b8256452c2ce5479822e3eb2a3bc79d0f9940fe043903ea8eb05f492dd25b26dd51ce01580e2a8e309841088226a8df14142d387190a894cf60ac933c8007227487b8003089151b60ff9075025541160829044a8d7)))) (q (q (ReplayFast.packedGroup 6 0x182cb668fe091fb22ec5c489e913da298c301941291775b2c5e484f517ce1df45a7872f0e161d2419a88bb0bda1f049ad86fd17c2186493a91271266048cb55879315760f641ee9299164122ee45d8bd5169e0cd4b658bc909ea2f9c3be870b11fa1d0c5f09275119624c6499893091fb1d24531860b0f8122ee5a783352d962f2427a87490a3216cc5f3877d0e1615642f6935b17c249d4b564559969e0cd42c484f50e5e1c2c531860319463f8447e87f1117624742ac96cd870e1d42b65c7490e8a1f043048a62ad93195431d56c78e5243a2b62c71f07da4a52b61c6bb10ed5a0e3c087a512825a0c49f53018e1613d4980564b89ea592ab24c7f1115a2474b2451278e1613d42c487f1224d5b0618986d2ad7f521c81e4ac78d461a8456356bd9226232c2e356bb8a4a45942e356b981c21b3c85b869906155ade3bf86190d7e4f7a8e6c6a123995ad638f83f90f415ace2f08bd4a39b17a45d543bf87be0efc8e656b18d961efa16cc69505b14c16982878ead5f1d2428c85b30f9a2f242c48fe294ef17d453b56ad926646e42ef8baaad570f7c8e6557587ba55d2b54d08525395a9e3e99114ad4b54f40e256a391ca18f2b50c19923cd55160759544ad3b085c3825673ad3a4ff2b36d6732cda5a760c9969cad3f3f647ee874b1f615a7634985faad371d143825673ace6417cb3643bfa2160efaae5d5e52b955a661b38704ad2f06c42ea47c18fa61f022fdc50d0bf6175291dc1990676478491d8699210d5a560cc9024ad270114021837cad231b349fe568f8bfe5242b46d03b27a54ff63a293fcab2b05b4aca568b88ba1d1c3639420a0231afc80848fb8c321b0412388fa83ef06940fb50bda17a410ab00c6af2c015a260708304ad0f233c8215685833e5672b41c91321864a12377c77f0ddd5a062fa921ca46f17d491b890aacff402c32453c7a78e24b29f4c87b27d11bbe98e86ef1226423c9f4c94127d14c76341931cacfb036c055567bab4e24faabad575122959e67ec8fcf0a3a393a05bc09301ce02dab3bc4790b7959d637a8582864b09dc19256738e8a17ec3e05369810e4da2247c7870d9a123ab38c5ff212959be2f69224acdb17ec87355d98c0610340cf95d886531d143048328acd70cec1f591d6acd307bc3db81f0a5c3042c0ac92e0accf103cb32c60b292148fe1f8923ea3af102c8eb53db8e5e4f6ab31c6c50c954c06396930120914a7e359929eac0f581c0a0564f8e8a1b34b2748dd91ee2372b30c71d2cbf1aac31a565d8c164d6ab27c6092c9d234627b88d0abcb011c0228634ab97572caf2565b881a590ab2cd23d0676143c94595e5032e08cc8ca56578e8a15e281ad035208559562069118aca7194c95853d98ca64f62b28c6cd2c9f103c3e255f189ea57c2b26c4f50ab14a9630c92a4ac971624b24d0492c7358e4290560184764e1cb009298ac8f015c8ca9433024159160c88418ac870644939562b866a1c3cb15471b8e821c6c19d919723c1430619e90c0ac83198c95855f989ea57e2b15c4f52c5558fe32983950eed58f638b959ea3c30cec8f0563b8d9e139ab1cc653085618b2b1bc29f2c6b10241e956338e7218eab18c33b2b3958be39f864aac5b1bdc37e8776ac571cec8044847908e20cab14c05500ae1942b13c2492c4b211c40f4835906a089a97fc72f25fd587e397961eac471a94b10c4850949587e19893e6ac3b091c480463d8d721954395863cac3703b436a867d0949586689f81fea377025407691baac2f1ab431652e1a5c204fab0ac10d025150d608681612869584e83a81feac2304340c4560f807600fc293560d8caa1cac3a755f98c3257e28b7c031006645bab05c1230a49582606a8106ac0f1f6c40f5605806610ecacf50498e164122ae1c70b2b8557d638595f4ac071b3c24a869aac0310ac0918526abff1b3c27050498e5a4122afed0072ba1234646895d4abf703b484155f98e6e244aafbd2492ba64aa414b94e9284149b611f926cabeb186439595a68fbb20fc3ee558f867a563aaf9c6c50e861932af8c5890a4923463c188cb11a2244c847868307854f9e38593e6abdf11e422255d3a552574aac7c2972b1d57b6346869905b5574e35792492ba6579aaf5c29d04a6087aaf2d3872bca18baaf4c4232bc915663968558abcf492431195e588f61112af1c0310341578608f81a0a5331c8c94c55df81fa0312aeec1a905b5576e11782daa4630fa491851f9848e47e2979c08525e50a96152849b07a957661eb86950d321f14aebc6fb0ba9219630c8739048e2192aeac4f7090a1732ae9c4210d35574614183b2ab9f198cae6c73f0c99572e1198034a7b34f6431655adab3e56b422255c988421112ae3c7170cc64864ae2c62f0c6611bc20f86ad0889570e39685890ea1570632982210c5d56fe0bc813a88b7015c22d8034ab7b1a4c2ea55bb91c6240aadcc4f70b9956de029805103ed56d6a74862d08eb11d4a0f55b3820a0cb2213c4270a2d56c61a695af9f5a160aa0fd41f0cde18b2ad6d59f011a11ec11e862eab5706441e851f98e561ae432a863d23f21d3a1dac171076956a663e891f2b4f1e0427b8910ab4b18bc80d8634ab470ecc1bd55a181ee0cb2acfc635283e08f285bc6cf216d567614f840907ad480643b84fb0bea480449f48f991f2240a9e7c6f1279d) (q (ReplayFast.packedGroup 6 0x12149ecd3d90da1581e386958684871cbc1c6838f0ea2090c0af960687370e741cd90f8adbb1ba42e2964b8f060a3c35188fea7d30cd43c185f109ee449a80ac58d20294d7607890f8a53f1e1494f51d3909e164c385872f0e920cd43c185470be613d42d996dd222540ce8e987ac953b0f0c33f86852065251e19a83c311e20a3c54e43f78d660fda377c3d90dde492c4a393e914e14c76367935c94e3592c594494787b25bac92586ef263a1d24147957d27da423c35b86bf128e444c2f685f30be229c45ee53e987b2100c19a872f27d222c44338861263a0e64386958706b60d641c7838d04ce54ac40a9352aa570844a954c158b1a1842538c49514e2141cb4b4a719832305453896a388ba5a8ab75c3d90dde492c5f356e788da1fb2b25c3f5158557de34c8308a4971cbcafb412da49604b2afbc7090f4d564e2f891a2906f084441b8226a6bb038418446ef8dde1c3498e83f92297179c58d46ef8bce0f6420183350e5e4fa4458886710c2452c1cc958706b60d643778751071e0e3413382110b1a4d7448788212a5720fc112535d87b24c7414793ed0d762efa8a5c3f9263a2c6a377c3d90e5e100c19a86ef27d222c44338861263a0e64ac3835b0ea20e3c085846d0a96452a98ed52b07b21c2c9ae84030e5e0cd4377931b263a13dc27a8b2917ba2f44ac98bf50d7619244a188f72b974fc4311559387b22b0c14793ed0d7e55c45f7552b87f21c2c1ec84030e5e0cd4377931d09ee178458f53f388ba160a97fc28f25fd4d7639787a7866a100c98d87910f4e5baa97fc6bb27d947363a386c90c99317e3a384550af10ae615c82c70d353176ac983c298a718649ae910291a31b0ca9543378c3a0cdc3f8487b85324fca427c559169d1996385964a8ab3213c33283f3109e1564823484fadce21ec5f445598cca1564427930490f719942ac884f881a298a333c7232b95199633283d925fe2e2419a855907fe1c2c1fd83f915762c841cc93d310fa21ec454886106b2088438e86ab0c6a17842f4842b17aa2eac24286a909411996332904725fd1996b798bd509ee4bfcb768be3239a15643d887b50f0e2e2419a878313d6279c4f689e90e5e0ffc38587490a32298c2078aef05221af438e86ab0bd22eac24288d127be06140c386190c3618745f087d92c3e20c432986670cca080442795f716420eb41cc957318bd213e5f18aef0d7a1cbc1ff8abb064e0c4c42793e518ba0e240e88c52ade7178497fca632de22f9cb768b8913da27a42ac83ff0e161464b798bd509ee4bfc1ee83df16422aec95485eaade7064caeb56f18e921f4ab76cb8917d25bb4b7883d9263a0fe459056f1adda5bbe9829046addb2fa4b73c5590e165b9c5f356eba6364852b74c4f711f91e9e496867f20761e9ab73c3ff2b522f8ab72c655048e213ab71c291278d4a7e367929eadc31b249f056d38e8e587a011c0232da55b7e03980c4abaf17fc24a95d72ce14f1e3cb83bc91fb23f43398679278e1e3ab6ec941194a244aabbc6bb2aed5b6e20f9550adb30cd42e755f18e1657c2b6bc2032dab1a7c3c756d380ea04eab68c28320d95b3e329961ead9b430c27b85cd0d02569ab65c45708515b16029805103dd59262c4870b2c91587e31694e9241d4c761cc8403066a1ca43c193e9263a587ab59c28f27d95abe123887b10ce0e32942c08501aa476a7f2c50d0bf23f948124203926624b448990dd250908061008065040559ee30c967aad5b4ea40aa56a38e8e17f428685830af2192cb48c14929f959ee32a9300a26b23c489a9102ace70c1413d91daabeb05c40a855a98d7655e2ab8c50d0bf240940c98fe491770a549e645cf851e0f7cb55910b077915662e785590b7e5aca2acc8bb0ab2173c64bc3f3208d22ee5ea87490fa215642e788bb2ae20fcc64b5571979216243a485190b662d3c397870b065e0cec59083ad073256a4ae14c9787a2064453148bb97c615642e78b4f13da27a438587452d8a2c841cc8a632ae2593c5f091f915dd156645d8b89169e15645f48403066a1cbc385930517c6192464b967aa60b1d243e85127a226250448986792d053f963a3845d27ee51e42c148bb91762f527b6c67f078522ee2f085ce8ab32d3c5c483350ab217b49ad8be114c622ec5e4964f2ce62bbc5ea8be3048e57d4b5148bb8ab217b49ad8be10c322d3c19a8783260219545f14559969e298c45d8bd50ab2180cb48957115de2f845f18401048e19547f28f6d21e309ec12d4fe1848e18f245dca63169e0cd43c18be30c164d6c5f086192bea1954472930122062f24b278aee8ab31e0c3a485190b6615645e445cf93da27a47f085cf0bda22eca098a629177173c2f68fe111762fa45a78a6321e2101c577829f01c206441e981bd03e943c645d8be917aa298c27b8be71fc21d243e68b4f0e5e1c2c64b88fd032249cc1988b208b9f3f845f388bb17d22d3c39789ed13d248745ea8a63033e173c98c4fe197ce22ec5f487490f9a2d3c397870b17120cd42018c972d5e3f845ea84f711f93f865318ca38326409247ec77d1222244c49f8933260922ee5f38b4f0e161d24b658bc909ea22ec5c488fd0bda1f049ad8a630dfa2f8430c877d257a596c55d8b2120424f6c49648fd91fa2f54b658bc90b121d2428c85b317ce2d3c397870b239622dc48f90f114c6) (ReplayFast.packedGroup 6 0x1842547c745151e2bb4b278a60951f1af454785e90d422ea27b6c6ab0e3a17a4b694a8b866e06145ec87450e161cbc3a483350ab2164c51f86190ce619e45eb86c515162f743e982210f7a24dc2f691a695170cdc39787450a321c743558a8b18d71aac38e85930e1622544588c0e951f1aac38e8a8b920e17a49f8961e947f1e0c385859312261fc449988ad123a0884290914317ba22be21586532385218e397870b0b260cd4ad388d9123e3db20c2c1850f1a1d2442fc7d3235908863c7879323724a0434f83dd13f227dc5928abf25522eba0c3ca8b0caa2a3a0c2c5590e5e1c2c27b8749066a1e0c0c28bf514d61f4c304964f244a2bdc51f8bee830b164c397870b09ee0cd43c181852c9e299c2f48a5b090a1a8438e86ab239a186433c916d23a506162c9872f0e1613dc2a38749066a1e0c2f4871d0d56473430c86730d02186c30e867923a6194c8a18925123e247445488f7115e217cb6688632c1e14842928187030a10ac31a822126a2482c1d6927d073231ac1ac804d07721f5c1c7881b121d49f658c96eb1649482e119823b24165bac369924b95ce0c4c559520bad162faa8e9c5192da618b45d6842b241547362c984f70e16569c60b516d8ca6449e9f19142967f0e6456a4a3f8caa314a19bc24317be0cdc385851904861cbc27b85590b2617ac24e8a3f0ce61a0430d8bfd277624cc496889511624374292852122861d442e6846b08620e741cc8185110e205c0944a3f8f060cd439782430b2613dc38595a70fe2247c496875107322cfc9dd92810d3e28fa59fc6ad167d3f96138885698bb0cd48b64b3f89ee1c2c121872f066a1e0cad387f1123e22b43a687510a42194c1cc842b250e2cfa520c78f23721a7c6084a3f948228fc59e92a915a1305e3f8891f115a303eb1c9142866f090c19b8bdf0ab2164c38582430e5e1d2419a878309ee17a438e86ab181e194c8a1891f115e217cad38521085618d41108c1707f22cac1cc8358982f1f44649433784862f7c2ac85930a8e1c2c121872f066a1e0c27b85e90e3a1aac60786532286247c48e88af2b4e5b3443183372c1e149430d83b9030e0614b7b87d50fb6203440f890f071e0e741cc8128981f13dc28c862d0856148445988ad115223dc3f886190cf25b4c5f596eb181d2b3e085932a953b0a441de45c18e8e4fca121c5c10806090c889864911a32f8c2f88bd88ea72eec2f88bb88b831784201872f0486192419a85c10e1623443a996e917b11d4e46882430ea5234654e85c10e16100c3978243214a19c419a88d0953b100c3978243214a433c5f785c10a321adc3a491d32d463f9247ec69926391d4e8898be70be22f722e0c403048619243a9872f214a19c4889833511fa2f642f885c1128f17945dd45c18be22f9c2e08baa91fb176c5e188d1892a23f23a9c70917e91bbe35987d12d69090e12186ef0a071e8cb77435d8fa2411a121c93f0fc2100c397833504861c24b7a835d0a062ad4b7491b91572177c55945038e12176c55c8c5d0bca2aca1aec35d0486140c384893f0fc2250445884030e5e0cd439186af0c465794329874d11a21d4c62e96e913aa4aa45d248d18e12177c8dc8bab0b262e923a9c7230d5e57944f291b925522ea2281c35d0486492c1ee8709127e1f84201872f066a2c6cb7491b9163e177c58c435d8486492c1ee87090dde100c397833506ba0e54280850318ba166e2f28b188a071bbc397924b07ba0d741ca83c30a0304e493e43c38bb62c7a1aec709127e1f844a088b10e9e194c31191b723722c62121c35d0486251c39783350f062f445e184fb0bea1c2c893435d97ce251c1218bd1127e430c8de85e51765091639089b28487090c5678243128e5bcc5e1424397ce14641ae8139128e17c449f88792186250c3778403066a090c1ca837504762b0c14783c30bca2ecc8d196dd17e9090e49f89470a320d7409c8a030e921e8c3e685f10a8e0cd439784031282219cb7b90c311620edc1c78503048a17942098af71766395446891a30216061c36f85010485140e49f90c3128222c43a887530dbe194c8d191b7176509164a0886708060cd4397838d047e0e3c49f8947140617c42a396f710f2430c458859b0bca2ecc54e91a3030e061436f850102821d3c40d86530fae47341228bee86bb1d243d187cd128e151c1d68b29127e21e44a088b110ce2184201872f066a1e0c1cc870d27a63204489850306b9251e5ee89470bb62b3e2ac8c16928f5c145678bdd080624fc43c85db2e020aa4b818946ae032504458970117852b3e5679705ae0a2f7280ac72f17a2405459457058bb6474e3a487a30f9a2f448e98bc2959f2f7419a8403128224fc43c88b10bb62b3c14783c32e07060c8124acf8f125c045679603852a1abcb0157018e5e164c8a186530e161cbc3a88ac30732188c59456ff8dd2468ab6ec6bb2db95bf635086d4ab0f1aec3684acb8d422b2a1aec72f0732561c1c7838d0ea2057c0a082671042206c407812b2a560d727b6c72f0e9a5bf43a848fd91fa13cc946878f0bda24b42ea900b20763db2b7ec74b0c215bee9108610aa8355040fe4f6da14a060c7b656f98be24a323eec03d0fba51c2b7bc04d00960e4a62ec6a50b834a348dc88fd0b8224b4805903b18b95bd61ef924aade71cbc38593e8addb181c9fb56eb8d42))) (q (ReplayFast.packedGroup 6 0x2e6e202972496e32e6c1218b70a7274e4c436905cae4b101c5a05723a016435215bc61501e203b415b5721a4125bea90fd0dd243d5c7e87a83a0ae3b0c6c18c947ead23181cb4852e58b0e4b923d3c3df0f4d17560cc85d4ae37180cb2855af89ea161c29045798dea1bc4ad78578ae331cd45aa53e98e6a4fa2b40c7332d015c5e35d87aaae2b0cd493a56a9ad524eeab89c60b21295c46086970f82c253b2a10c45928415c3639a87a6ae1712542ea57098d3e4eeab48d2b12dda5a442e057078fa64892b82d1cb15154ffe36393fea10b575484291fca3db47b48fe5703830a2e2aa01c72b0d3e1954a0153f98d3e18f49fc878eae0342bc85256f7a06e5b1ab7ac6cb09c15bce239845ea3631a9437286db2362468a95dd0a925761ea446786e52b255786a9e95e0ade3040419656efa59e4d4ab75c0a10341537e23f94deadd31aec90056dd892a474ab66c73d0f8e4252b57c60b21455aae2f996a38e6643a2b3ec5f5236559ee390862eacdf17c490e566d86621c4c48856638be242f2b29c7ab239624fab24c17d011e11cc23e84e2ac8b14142d3857cac73138427280e10c1958d622e95b4ac371cf43e2512584c244929bcc81d108a4de2b02c49d29d157c60a9814d0e824ea2ae0cfa51c6e14747ca55a787de3202096c165021a04b2a95c56909c54f6607e832ca6530a7cb3e52bd83225672943c277061d48ee27b8520a3ab1e048de84fb23e5155e2ab8bfd01622e4c9828c96a0cb40845624c81853e0644b1a4665a57a59148f345578e1202c45c9872f0cca2ed48dc8935126624b44748895116243745fb855707d60cec83283950e4a2f1439191d524a22b1409195f117a6320491d8af917be0a7caea818323c141965fb87090e9e58343298bf1256257045e945578e121cbc2ab874f0ea258343298bf1250e4ac45e9472587d604e439292508ccb1c24994893311622254832865317ee4f4432a86ad178a2fc49588bd30cca570c3918556a6531e3c34f8bf6a0cb24d449988e911621ab40588b93091649040588b930f162be48818bf120ca0a8cb458bd320924c062f28bc499031c2435e8fe106262fc4b2993168cbf41d409840b1848602c4980870915f2320432f8ac50d4e0f7c49387909903100412187092aea2caa32fc18504862f145068a110a970fd409c924927b24a6421e932889ff042c3f74359890a23fa058c243066a06143c183b70e5e1d2405893010f1a1c243e595a7075a155c1cd8c811f620ff41548b2b17a62fdca96893310c2219c458891306b20d6cb03875109fe152c0b2812b0cbe0e44a958814ab4f4c0438480b1048606145e28bd317ee1a7cad38ac507be1e4449690dd0bca176c5f48bb5237a2f7aae0c7090ea24a1e2c68be89483427ca13864c8163090c1db874926021e343e5928701620eb42ab839b1f620ff4121839b0aae1c2419a872f16562fdca9687210d5e24cc43088b106b257043a7439b87ba2caa058d301250e141438482430e5e1c9409c95a70bca176c5208ac9126a24cc49b88a911621f8c5628be91416283c5da8bdf2a6a588421580b10a8a16143a8874d0c2e11ac1cd55a7a50e090c14a8a0d14224f6241bc261106d54863569604a4f717c493d414780ea051a9c7c051271d42ee3c590baa87b0124a1e52398e1a48e29f9c2672a414c06121930117f94f6635783f50272492411d82db253210f405e9538a603179c943c18504862f125e5c1610fdd28fe19a96af18b91a1e93a86868ab31004525455787322caa110c7432cc5061611084f509ee06145e38a3f0aae4a1c385872f0ab2164c2ef8ba7237224cc49b88b10fc6450c5e686550c2259bc5e55015a6a2571251fc5570f1a5bc2431c21904b9155e0c2822109ea13dc5e885e1178d08862ab92090f1a061428c87490b6608843e98ca484431c2c2ab872f0f060cd4489893304411fc6078961a8e3f1b143a193510c99155e90481850e1614643978749066a1e0cad385590b661c7c5fa87d32cf632945f789110aae247c80a471f8e5e1d2438f83ad0fe231f42f085e907322c6458f8c6b119646f23f8c72f066a1e0c9f9471f8e5e17a438f85e10fe219cc3408679194a1e6c63588a71196241c4848bd927b22ea23f8c72f066a28fc2f788628aaf1c8c94387430d8a1c2c39783350f0624443f89301116e22b432985212cc6193421584470c66155c11982390bda4d6ca478a6aab4f061439783350f062f345e8871d0d56156460b8c6b0ce61a0433c88a7120e4f642f48ba6a413164c42744a7a412129a9f9c71d0d56305e2c9870b1222305a9f1c04f0096156a995c89511621992943c1850e161464121872f0e920cd43c18bd309ea16242d987d1194a244c48887f11266247c45695c30a420e642158b2b24921c8c56296492d561aac5fe527d8d565792922c07f008a010c03e83b306e945b643c88f0830b06148b683b72cda1d242f087d2a417021c92251d381c240f2893c6b90caa449a8b6c24314da328c0c24a8f83264c62545c8d90c21249e8858c5c869b31ac46543378d721b420c2c337030a1d245ec8a8b10be15642c984f3066e0614397871d151e2f5c35c86552286249449388e90fc63f8431d8aed088e593c8b687870e8a1c142c1834d239b05cc7b6d3a902992a3e19b81850a321cbc7b68653228622c4547516d8bda) (q (ReplayFast.packedGroup 6 0x1140238081093e49f439086350f9228dc3578a3109e21c2447c8970893f0f4cbe385e50f4601ec0208045008e020493e87210c6a1f2434e86af09e2127c50c896b142a1c2447cc6bb29864c5a24fc77f00820114023897312ee28f4155c6bb1a863d4c7f78c9f0da2127c15588f892ef1ca402180470e124994499892d116243743a691090b0a151427985070a0a564c512497392ee25cc93286bb217d5f2e2f896c6af8f011402397d087a70f4c50697c72fa601f4021804701021bc4be557d58b1a1cb43a857d3acce254abe8c6532acd5f3e34e95e4af9b1a7c3ca57cb8df61d142dd854487a70f4cbe38a0caf9306c481257c792a61cf4b3357c58e2e491abe1c1671c814b5e07095492afd0f4e4fe83d323be26e40c289a2a5a71cac32a914287a70f4c8efc08100fa01fc03d89d087a70f4c1f98a0d03621f4c96943d3941a102c96b829f07a6438c0cc85ed2ee65a544d189e1131e477c4fe5773a4fa2812183d04d060d40be1f4902ea64f1a9cbb951ed8126039cbcc932692f325b44bc85f312e141268f69048a8074824a0150d18d3e434293ec71d24f95f061fd82950d66512a9a4c41d00e252dc450851926921122bdfc19b06865672bdec2f306554d3601c804926994ebe9d7933329015eee171831ca283056c8a057b98c0a4fda629c73918a5477e1cc91deaf6f153c0a057b5842201a40338849107e2354126947107321982bd8c06500d25ec40a057b3883a1122b13d627027d5ec640f889d08915ebea58880f105e0802967c0ed29624b3ca7257ad821a51b2bd5c46721ed584eb098130af0b03dcbc25525aa4a1fa2bd4c10d0fdd5e9e14390fcaf4b5a545dd5619ac32519abd1c79d0fa55e862a0907eaf3f0a1c8364acf82b22b3abcec7fb016513fe0ac84feaf372124404452789ea149a815d02b121d4b060b792c0af334cb4059579781da53824bdc38b12f55d9640c9764a98b44cca62579588fa16d2bc9c47d288116762ce92090b415e4607582e528cd5e3e07881fcaf1b025407780b2af17247c3a65789905e20e4407816304d60d4c0948013044d5e1e04980b2af0b0bd4a51577b821a5deabc1c547121d5e060e7820caeff013413387e8aefb003c059577b82c204a2bbcc2b325dd5dde132838904915dd60b3954181e2550418e5773851e4f1abb8c27b04b15dbe074976daece0332bb5c09310ad5da6a339767a27a5d9641681fca1eb43d40fe5763811602341d9574dae9a2fda1b6c1e5061d05de0bb836caec31e743e7575f850656cabaec5e70f9d5d6eb938bfaaeb307548295757972610045ac575597fa5d4e1cd8b9287af0f5c1fe5751a5220ff2ba7c5ef23655d3657c831315895a4e2f78bdea52b1c8cb499294ae9703b4ba4c16103f95d0e72a8e3705ca358288fc47d223d5cfe7758d03055e3c12b4ac84f17c956c65768313157153567d094c39ea60abc6a1540988f6549a98cc7290be21c2c904921f28114a4e9048750a46b169c3b8436d86da0eaa8e4c4fb2469421e85f91b898771a24a6a4c378e12500a614c4952e7d3096365848b09d52a2e5458c1fa1861f8494991a296cf1b143a19628950b11cc23e84e094672d5c2008af694570114a614a29945217cc2fa8c2c945330942f88c1e8bab1754ba18a8516ce30ec5148c290be630da514c3f3033217b451985f3145228ac1524a33946228cc1524c3b8bc230ea5b3c495210e299a542d7432d2a2a12566c33107324f9a542c5d5159a2fdc53c85f315092bee37e95b0959b17545fb9743033e17b4566941528262bec8128a2895f717b40cf9415282617cc5184acdae8610240cf85ed15f624fc3f08b67146228cc5664b678bda17cc5b34acd854a0f645664b67833e40945668a2914560f641524afba39217cc5b390d5204a2bea5b3d02516cd472658290d516e52b360cf93190a0e2b32599d1c901952b363c9879516661c3c353958b15995d0e2ea8ba3173a17cc5ca8ca314b117562ea974314cd5d1638b9744ae8f573c357866326a2555aba2c66320295d0e2068b8cabb3064c85a45d5971a17b4a4884950df61752adec19f2bb21bf438195bc93a327444ea808eaa2f0e2412653fd80ae545a349c199202d17ee2fd869327f95d060b894848b4723042d153b7a76e18fa174c6c105d15cfe36584eaac77122cb1d573d86661c449e352238dc21e4251fc739147d402627b922293ff1d1c22e86c70b821c1432893a913fd1e5e24b80dd09d50f063cb83c08b8b171447f46e38dd21b7437186eb201112a607f938c894712a433a84a2ae4743d4103501fae4624b2373c6e72e7a1b8480f573da14a1b6c373557d87be55f2b9dc4032819459e34f879085d3100462e824722ce0ba2151c34105460f5a97bc27925ed5ce6391837d06f209fc92b573789f65cd62fa87332031416e277905aab4706448f04a578e4601fc022804300fa568a528ca57030a2942b81d70316a140563a186c504424054326526d8d7a1a7c3c7893510a60c4c480926d262d156e39687510e9a0e0c2ad47d990221f6402d8128ae0f1824b835733ae662d4ab98d73117095cce0c28b8cae6306145a5572f972206145ab5125809a4492b96cb8b05222bc2aded5bd0f8944263969108ae570f7c5625729926647f2b93c55716b10c9607b82f306495c960c28b468ab7156c32984470441) (ReplayFast.packedGroup 6 0x137c26d869a93830b84131937886f71c8c1bd49bf81d2203489e92f89373159c93049b1a27616723b1c7630eb24ea22a1c7230a8641fa4d7c0f520a526b60b8814d02a615d49d449a99a7a119469b49a785625e324d1c01d29bd267e2aa94e0933b00e4a92499981d258624cac807113a032c0088448931f042ca41498984d20b84a8c4985883a118c219497f8072039c3ef49798a7a05e423c85bd0b6a1d9c3af876f2a260dcc9c4850f2a3925d60768d4292e714143a0915c92e3021c042866e92df0384367840923e925b600e86cf0e8e117432891d30f2e094c86991950296160a4b5c0ed29c9259601d8039198125761d194570289256e3a08719246925668de85ef21ba235c60a42b58d460a3418982b492a7056c0b38d68929305c4af88723075524660ee91ea8f4f00f496a474f8e460cfc1be459782be0502294c2a101be02aa291c5290dbe148a27fc01d011e4474142877287a71b24ae794272b8d0e4600e805322a102062b589a10062117a023c38728b1010e38791cf2b710106344869505b5007602089b9003a011c924804312c9011662e910b201d010e021977307be0114bb983df09fe5dcc00e872313fa1c244fb87910d7a0c4c1c88934808b00740208723008a011c31986630b2e27da021c01d008a011c34e938680830f4c00e401f8e225b5200ec043141a007c4bf89f701020074188831312ca1abc020408193ee263c93e801f140a25fc4dc89a30d3e01fe2009588803b27dcbb9898f0102007427f873d0d3e0ffcac489b9280a254a00ed773131e007c4fe897f0d3e1c4400f801d00fe1af412a89a307321cbc8fc93e513e2194caf94081808a011c03f80810e9e1bc43a1873d0cde18ca3a7d4e3131e5dcc388877d29225a3c2f689f713b227844d184fb06621cecb6b45cd89f61732020c041008a45ea372c093229119367c78d1f05663d022cbc01f12fe2594189801f12fe27c44dc89a305d30a441744043a4fa010a1c8c8f7008a011caf286330d3a5662021c043140901f61a98e36808713fc372804280f700dc3244043808601f403d807f010227444fb86bb0e1e55e44d1435b8e1e56a2021c01f0b2e010c496900b0bca261486a89a68087165c4fb869f0d765b543888043128623dc2f2801f008a011c4c289952ace492432996c112d5010e02380430b2e27dcb6a87090c9a51bc36d90e906b6175c1c896ab142519360229023142d165e4fb869f0f1a1e8c03d8041008a011c040849d09e21d3c3e48f531a86165c49a926523721e5432682b3249225d22cbc9f7008e011435d869f0b2d1d3e4f489f70d761d3cb558043008e51bc4ec474f8d3e011402389430b2f23dcbe886d08723289c399801f131227dc87490a70b2e10141c846318e6618c2373c7330be6501a372c40713451b4e1ef86e68c9b1c24388899e8c6317cc3d244ff803e25fa1e9c72322d10aae874803790aa5b5200fc64d006e0aac27f902f052a007c1e989a313ee26e4502973b10aa18c2326d7c109fd18c63188041008a459c8fe83d92836272227fc0370556007c1e98965134618c493e8a0509fe1cd43d346318e1e5dca183c6bb0da50aae00f803707a601f403d8045008e01fc040898f0e260aac93e87170c6618d43318a0513ee0cb4344868f13e243441ff8306855700dc02280472f89007e8ef82ab24fa007a155c0370e32011c021946f07a601144d695670ca626c4be786bb277a0aaa00fd1df13ee007c1e9807b00fe0aa41968a050c625cec4dc909b12a518c61e98037127e21e43f0957d2042263c27fd1751371007e1e986bb006e1c64023804328de1e8c0229567204618d433186af12da25ac47c896f0a0e007c4bc8971128a1f8c8b043b1809613fa00fc3d300fa01ec00f807f0102413422f83b10bda0d6cb6e89590b2f17cc4ad435b86b6289c2f88a2487630f4c39a91130f5244044ae83ff13820a7cabf4391937e141c9f5435b8be617d451742abad5626ba01bc037133a24b480589331162219c48c83d32ee627f438482ab008a011c2cb86330c621bc437a86890722263c4ce893311620f4cbb989fd0e121ca41ad89730ea10d6ebb98a1507c201fc03e80370762267449983d313fa1c24394877f008e268c430839906624f9c1ad851d18f50e4639489a9143a266450f864d07320cc4b63823f0ea217b41c88585027a153c2be8a1a8b2f267449988b12ee627f438483d30e52194c3a78973131e00de4ce8933116224d447b9773142a1a9c1e989fd0e121ca41558045008e0d1c39186e50c66194c3a7874d006e561c4e1403782d600dc12189a9129226c42cb86bb2e3a1b4a4ced773142a1a9c4fe870913392466bb98a150d4e27f438492332ee6285435389fd0e1224644cec79107b24914bb98a152042263a48cc3d32ee627f450a872905561dfc499899d126622c449a88e907a65dcc4fe90cf0e121ca43a78919070a268a4cec619008a011c32986550c661c8c4d88a1f133a0f845664a1592ca27dc14a83d32ee627f43848041008a011c35d869f0d5e0b5ca25831107b2459c49a88f70da6194c31849778d761a7ca0349738732268a47cc48524011b9619d8a56893f1b9487442abaf8e17941e987a30efe01ec0208045008e020424f8a1724fa1c8431a87c90d3a1abc5f984f1055625d224fd7c70bca0f4c3d1807b0082))))) (q (q (q (ReplayFast.packedGroup 6 0x1c0c2828afd1606233cac98bdc960714142f3894517a21ccc3d487a522021adc2f38bef07fe1bec38185e72c5244bc917928295fb309c6178c0d0e662dc42428b03119e251490087a90d860ffc5839291225d21de2ed85e721f6179427987030a0a2bf45b88877127e251486187e3182a2c0a5b8c5f30bea30ba581cc2f2346303243bc729160630bc2fa88770f521b0c1ff8b0725222e7c1218b7496071ca42f987a50f521b0c1ff8b9716064a445b84b978e5217cc2c68b6ba43e457a57ecc23180e309cac988cf128a27d49fc83ff0d862bf49488b9704862daa87dc5db0a0a43ec5e391c90bb62f528e4c7090e5216342f996faa1f71c248e485050e5213cc50c8bc8855b0ab41a78aa096171afc35d8b0a8fb3043c0ad83b921f607f2005c2af2889002604a8188800f002c0048007000a1f649a2541386ee0cf412a49c19382529aa08c10b28b5501e25b8444a7ff039ca2153fd807203bc87b51c78096559423291c6a29f057c2d0914f0b2d4fe639485f10f4928161ee8a04a7e71f1c8d653ef8cfa19e4b5e4b9b97362b642018ae2829f538cb32814ea7d72ebc1898ae6a7cf1c5c382521793ea17c490b52bf93ea17c4b4347ab8be227d43d487ab119e4afa9edc6af2aad4ebe01d816101e21f7a973c26326f22014066800d001e589a965c1790a7a539a90dc10f2f6d1eb639a89f5119e17c43bf84f70b8e19f434087ad2cda24fa845c73f0cc6303e38b877293f71cfc90d49f58be225143d489450e6a17c4b8b8b5293bf0fcc2f549d782d651fa4e3c593181d26dea6880932f312636a5780c492fb0a6c05e818f230d2376270847f27690fa61f4958b05320cec94c86af04765772453c64520a1218630888dd0da10d663c083588baf0e248a045278eae4ef2253c69f25ce5aaa1abc9ef13f627d44be89df0bae280c38a87850a4e275c4f389b70f3e1e742f489c71262229c4308357139e5ad4253871313190d5e1ec8741007a00ec282877b0e0a0e541b0832f06ae26324dbd0470f8e282c2f89101128622a449893e692fb175c2f08a028baf175c4fa85df138e24c445489350bb65c244e745d78a4e275c4f389df13ea4ebc4e7908b0d3e121496588a31152437449a96d50dbe564c505878112a227d4a71840d2c9e503c4db829112f9149e4f385271406175c505873d0f8e4f6c9f3c5e9138d4f6e49888a321ba46f4b3889dea11717944e34931807200fc25145d78bae273c35f85d90bc6277c47c89c68baf17cc2c393db007e00ec291452793ce24c44ef8527138e422c49985d7139e5c244fa508b807622542eb89cf0e1e4b92293c5270bb6273a498c9e71262271c965908b237924c62f7803b27ce17944e792e5115a225486e8930a7cf1c3c2f289cea75f1c3c9d788b52da94f9613f83aa86bf00f401d835ea7b74fbc45644a7807200fc24286a1094e4eba9e1d1e720d20d0c86953c1abee5542957c3ff255d4ef608995be8a4f1c3c29388952e51149e01f803b0a4d4ebe27b960e86bf2254430960f0dda0d7a965c039007e1a94965539382ba0e1c9c9534997020f7458c5329821e062296ec2e5201d4b561c492e0a23f513c1aa883d102604a200ec01d223d4b1e00e9572a57700749fe52a9803a59222a5c01d0a954a5600e9412854b0074152528b803a591a93ec01d2cb11c6e00e871a88b7007422d5271803a574a860c01d2181494600e9410a25b00748965117803a445a922c01d2a6148f600e92a8a46b0074a9c511d803a4472822c01d208948be00e922ea45b0074916449b803a126a919c01d25b940c600e9030a3f3007494551f5803a4b1a8cac01d232942ee00e90baa32f00748cb5131803a44c2869c01d21a5123600e848ca1af007486b4923803a248a495c01d1255418600e9060a0cf00748335059803a416201ac01d0069023e00e808ea3bf118c9a44a259a5a0abc7a4491dac0e289448e51cf8f0e5a6a2c0cbb314b600748e78bb5139a48bc3818580a39f141c5d48505174e17bc27989cd0e662864388921f163224b48bd83d907d21e543538ab2a2f700749178703245a0f3c0c183ff24e145d637d86ff0dea5ab2887c01d08fa443a8b4c15d027d458625b823729491f6601d87d88fe31a843f850098f0240224e0c38b1381457607597baa283043c8a0515186764a528a4c3dd2e792bee3818afaa24b00f4892513b8be24aea3eec04d0fb925b6303896ca24f03d4bac505b8916416a885c19d2651434638493f8947f100451f412982b204a285fc10d28b540be23197b28a53125c294408188e6020280fc6012db9403e0749466993f1034ade4c7b8a1e5b2a614c5ff185131763919250959b1c8c91e4a578e464f0a1bbc72306ed0df6391837c86f31c8c1bc49e18a0a278229fc6f30dea1bc429f8372947b119c9f947dd84221f7251bc72b224d080e3c0820294631cc4b5b4a2f8e8e4ffa513c7112ae9289638693da943f11fca754a1d807e52da50dc05528c5212e133884a943317c480c4a17803a120414291308253042c0944a1582b2042c2aa89952851284e5358a0d94aa0f7c5234a058fc221e419993c10cee0ef24fec741256927de80f91b893e301cc01083fb018927a6344868d09c9278602b80530b4e1d042bf49d9ae122154b5549d1816229a24e1c38515b10b4615f82d11385272610893ae9387) (ReplayFast.packedGroup 6 0x53ae139951aa9c34dc44c254df82e64aeaa61c26b2a0952de25c8b06a8c72c1c0a644e98aa6520c274844ea8af1074bd8544fac2a0ee440a888507c5512e0ac8387008e515c1d044758e3a1aac23a91c2a63313dc98c542986862bea90bc4f7242d0f3e363878b079e48cc37e9628873b0e741c7815f0ea14b9e019959ea45f0b8c9734d77812a024c6bb4ef39bf63bcc777922f1dd9471e1c591c6a8370b941c592e6a7db414c106817d0ee94f5eb7780b2855b38fc7248e15055a38ba917c463245d391e38291832bd1342e2149234980f53547d08d431b9e301c7ef4a2584d609bc7a0464d8c9a342c5124e239c8a35846fb8ded1c460574723538ba7de5a0a9a7c24721a14d1621e8632a61311dc278526b88c600fc93552a5885200d2911c3df051e1a9c91183bc915f1a8447b88a9094222bc36850ada44a44540f28410891b1234856529382f6040c4d15291852a4a36357869a8da70a3c36952838d764a0a942c7232d314a0e14783df27d9495628285a50a89494e3c084850daa241486196ff075d0076028801ca45f039c50a522d883a223c21842298252204c3fd883d045608a4033977ca3ab11dc9bf4215842a08f28a7d209229d14ce0b2816902d637fa213c5330bd6145c21381bf08461312772ccf7055e3b928e4c0a1014e0c2a1bfc46d02d2183c1bf51a980764d3a8d2c16927151ffe45087fea347045cacd517b821644e28b2c553021653e28afc17d0b69271e38589c6a1f74d4413d9412a15f18d4b1e802f042e4c2261ac705186a1a6a617c5872d5617cc81b4c1d8d9e307254cc02b185d2a5e54b8a98a0cb086c12c4c05a332301422f503582c6059c6ec4d6f9ade35246b6804f08c65ea280cd1db250a02342784f55aa5e15125b2c7350e621ccc5b24ab181c207ba54cca991561035e06b81ee9e9f03dc0474ec181de03c40758cfb03ae32da742cccd01de38ba723c38929f538e67428d971dd63b047a794651ea938767228e0f1bee388c2eb8dec94ef29d453b8a88986b08741538c2f80520d12613c6c71481308e19887352d05308602a827b011d307607091da981b42bc8534c0ba06e5c5a604c05113d129f6329895a94ef29dc53e4ba184e6059cb9183a496ef1cec8ea4b43a2ca410a53dc7412c8929d653a8a830bde29ea53ac5f30be229d2584c2b323d92a8e6e795811a852a7e3078ffc95332a642038aa2952f2a5c54f4ae5807e00f401c8d0495bb2b745d08b7708022c2256ecadd15ca101c5a14add880a100c56e4c0785ca47b2520c73f1481148e21585229483198c5204c05806200cc1a24aad811a02242da44cb85fe132c34d4a9f955a100454f4a97880a100c54b4c038e220f74b864b9987e64e7a497c26f27e9185630a892f0f292e5e300929496e31c543e391ae96c71cf4b8d4b6181060eaa2a4c72d11ce22c4952863b0a921d321e8c34303360f425add2550c212cee3859292967340d48d44b379c8e38e41c28e1c966b0e643978750965f1a8436c4b17962e0952596c4390b5e151258bc27904f61dca589c7412be216b43bb4b078116494a581c1bd2e712b5e140828706f521de1fa92588f531c44ba745818b022fa42c085e5176a176c2c088770f522b5c58183470e222f7c5c9839b0bde4692581cad70f5221dc2c085db0a661c0c5ef8b9316562c041ec83df25322b1219bc6a1066d1ea62c085e70f522ff2580c6a527ae46f23d4c58114221ea443b85810e0617942ed922f17be2ed48de88cf126e29b40c895a323ce41945954afd837a069c9164ad78bce16045fe499783ea07e4104815090ef14142c08bd28f532fa42c0c5050bca176c57e8581165e21dc3d48733165a2dc459a47a990ee16042ed8b1f0a0a2bf42c08b2f10ee17c44cb93c50f522cda4cbc4f3243e24b42f2899716621a7c3ca83d922f64d223d4cafd165e17c42c088770e0623e49e290a90d861ea41ff8ad725222c5c8898b1290ef2bf459788770bb6179c61a85050e0613cc2f28711160e2e5c5818c21181617cc35291b9251a24cc49683ff20161e9433c86c312262c04199929117312c1e57e8b2f0bb6179c61a852b0a0a1bec27986f50bca2ce43988733167617c48d88b0718052cee5838c1c96731c4450c8b390be600dc60491b9126624b480587a50cf2244c1988b6c806f00dcb554b398e2228645e34b2f8b022bf42ed850509e617945e48b5b16722cbc47c86bb16752d6e388973517a92c1e3318b068b032d84282858116b62bf42f285db17aa27b45d58b4f0bea42a48898b8907d645ea5b0c5810a0a2f225adc7350e662d8a2c0cafd0a0a13cc2f285db0b021b6c39a873316b646e449690dd2b262d825b8c5f12361160657e85db0b022f6438185330bca2dc45cfc3f525312dc627985f1243e24b437d8baf0d4a42a43ca87a522020f6435b8b71171a45ecb1489f296e3444c1ef8aa48b032bf4299870309e617942f3869f16e217c490f93c5125a1e541ec92990b022acc1ef8b8096e321dc57e8b710a561bec37a85e7173e14142ed96ab178d2e7e35d869f128623dc3e793f10ee12dc628284f30bca176c5f98b71172f1b6c3998b0318412dc65ed93c517612c0e2f8901924f646c46024afd8bb6179c28285e509e61c0c57e8b7116062eca5bac3eb24592dc62f985f118452c1e3e787709607176c2f385e509e6)) (q (ReplayFast.packedGroup 6 0x4e40098deb06061c941bd81b1027237d48db8e0d02ce03c4627826f07f21c8c1a3905126a2502c2ed81c319a202541248ea12e3e0452124cc4f22ea1c1482b873f04913a8616f8167022a5db44188d5f10e20c040f483a526b60f924ccc9eb13ce26649fa8d5f08c248ac7304e9b81e2079c4428d5e9c9b077486d4303802604e41a3851906063c2c7218d1181e2216e0b08441a98e04c2181c01302720d1c28c826f060611040ae885b1a224e6c9a98389101e3bd4417978e9a2338847068df5071203c48a0485b84de04e41a385190bca06bc42d939b26a60e244078ef51a2236e6417974a90b70574025826f1c4238347268cd1071203c4158803920ba51fc439846110b639848ae84f101f2357a220c01324b21c0c37e8a5702721c8c22081c50bce35cc80087d30eee16c42d381511d5d35ce4cd8a3519bf11f42a24c7f8eee16c42d38150910b0b8cbb44441860609bc92c86fd14ae1c9418883470a3211040b1939b0262205443a83a50e92179c2ed85e50fa60f9444286cb0f7b1ef40f281a108220284053c0a7061122163a487d32d6118a6a3c862924dd110652b81391bd611040a6808b010617942788e608883388418881dd03b6394c1708c7e8607004c13792590dfa04e41ba8725068e146483e935105be179c2ed85e506060574220939b26a6205443a83a50e921f4c1f287bf060222140e28cdf01e203ac6c64cdf82160ec4230899b29da3cc2442c26f02ba14649a9881310b6203489e804b035e351c9fe93252b0236e2220c15d05be04e41a38e0d01e222140d784411bea0c04bb48d5e910b393416f826f19a2156615897748607496409c837520fa1bf4828827504de0cf452b8725068e14641818163273604c440a8875074a1d2432585e70bb617941f287d30f7e523c9128eb708ab15cc0aa43e58e5e02c4b938b91170e2e249e28b8086074d4416f907d0dfa414432580550e061c0409c8deb134249bc20f92350c520c0ca5788848027004c1f281bd0272390c02a851924b20dd47d786fd20fa414422a81bb0c963a6c69282b101de4f5c048845924690f960de83e5002604e492c837520a206ec2ac851902724d4416f827503760c044429353102a21d4406882502160cf40ae826f068e4e6c1d28749034e179c3e98cdf291e3df476e8d47012a215c1588fd499bf02c477080091a8d22161378e4d19a2357c3e5c2b12ed515660ae826f02720d1c28c81a708824d4c4068815104a21d42f3939b074a1d24b5385588883394c6fa810f27250f9600983e5037a146439181390e4a11040b183470262204c42d803b04de0dd422a93511d420b7c1808d73009203ac87b93250376337a220cc4f2ba637aa1f2c26f0026110428c8163068e04c440a888510ea4e6c1d281bd07c915663a480b10f96351c77080952c210f963a48139068e0dd422a90511d420f94743911487cb1d2405883e50f1a1f2c75b444180aa0c4409c8723189e37ac729816f1da2357c1728455037233448f682af1c2e09d4828935106ce017ca05862d08824b1c0a9445582de015452b8375029a054413a905126a2082cb708455011d004e2ac80131ece146409c8e4326a6203489e834706223d647618fb31d963dbc7e44f7d820608342f28b069edf1c9420882df082a146409c8e4326a6204c42d87b1037a1c8c7d78f6f041a05f43bb8e869edf039407d831d05623492765c1cb03aa3b2caa28db29b3b02549eb40138a3215640099353102a21d4085815d06223d641a3939d074a0e247be886d8e923a1a009c1391c4215641888f59068e36740098e5284931f2c7364013871205741a383a110da210440c8725027245a4009810f049237d416f81cb082136761c4815d1b3a0e82761c38b25c13676436884105c25ddc00993928ab31c9409c85591c8637ac0b781391c42313c1888ed11abe0b8c63f8e5303a2054c0a68ec3082931fe1ff8385060a2b622acd5c70e4a0c441a385191b3a3a6c7b38c7f05c20ffc7688db3060a03ac5718559038e3b2c086946726ae04ba768c16f01ea5e026dfcb9b15f13676ae383111eb20d1c28c81630262203440a913d10ea0e943a48fe91b3a36fc75b8e878bce1f4a6dfc7492bbe05bc3c38f6f2bba073c0e38dbf2a8a3b426cec787070a3a1c0b78d9d2bbb054c0a68ec38e8a0cfc95a4d9d839e071c6ce97911d853fa63a487252bca0e147f495dd082957963e88f7cab8f0c447ac8725068e1464ae3939b18fd577e0e8816f2bbe05341fc8a56abbf05bc0e8885f02a557760e887d11d6d3fa63e88fe898ff1c8c63f8fb31d36574e0b781d1082a054c0a687452751571e1888f59068e14641ff939b1d363d9c170816f18fe2b6418281cf2b363f22adec7f9102204ba9cdc163273604c2acdc723029a054caf8833f0a16473c3e855999c1a0ec473f557d8d5e55e638b862caaeb012c01d83b10fbe146440c97830b6955ce2dd85bd0a8e146499e556588e615aca9cc1730b7554c602790f8aa4b549465051fb807e47eaa73c17d29cd54be62491ed188954963c387850f9d2b6e201840515b5546e15891ecaa331c8c1b4c3690e09541616295de9ec701340248d7e9ddf013c0268eee9eb33d8c7ac827104c63d9a7accf631eb2099c7c14f6384ca09cc1378f629ed33da41318f84a9f7084c83b43e386a20f8a25ec4bd0189) (q (ReplayFast.packedGroup 6 0x2216a1190d7159921b62f28b070bce2464a4294e30f9d0036072808506220d1c28c87cf0442182c3db860523b6468c92f888510da0034b878a0d9abe024c6684885a0c63ccc79384652b3121b642d8e651c42357c0b482e32ed9027600981390e46266c6b986fb013a47fa30ac0eb1b1d12be6fb8ded1cce3974a328d60813b179439181391ae61604365899b08e20884381837d035e01e45ba850b0dfe28d492a847d08c203fc58385e7068e14640a89051129e4c3425784eb0bda182c3db886d04e20c4498680c5013a0c248cd898d0d3a02446ed88851742283430a4ba1807603c40b0943d076235bc6b14885910a382c7028def1bb237ec6a58e071c0600fc0af80eb238d253eac780bd21ad221607880c5012222140ad894f1383354c4e08d4c929f056c078976d287a0c4c4a748859bae37a46f18d491bca05a4935486d90da34448318d8d01d65662436cdf51c1a39947108d5f01e205a4442405f8032548a022c7d30d96586a009c1390e460d1c28c80450bca004c0d381bb037a496438184411c7e3b246918fab021a56f44d34013808a004c28c81391c7e0d1c78481610262203c41791a103f9004e2f38045002609c409c8347174221b402f81b11aa23c347228d271d9a058401d977b101a204c89e87fb1bc251147dd831309a238eeac08db49aa31c8c3e787d30f0e1cf43bb85350a56354270fc7871b07542c0a84d51a50a559a02fc045174204e41a3851900be3c34722865f1a4d017e92c86fd1742295c2f2804510da179c0098723068e146402f87d30eee31fca4b80f90c5318a432f8d832a0639da32fc1610cbe5d2a314ccf319b20584750405fa4b21bf43808ba10272071443685db0bce09c439283110e4637fc3148e3b0f9e1b2cb3294912bc2135402f8d5105ca292a314c1391742332401c86291bbe012c0ad8e1f0a6a543471e4e1f8272377c0ad804b1c8211b487c4de1809e5eaa658c0eb01de32c26edcabb06262bba66fc1612c2526ee0b2846d026246a440980052f3921b607880ef19e50116009827102721c8c1a3851910da058c0988813102a1fec43a80450bce17940d381bb037a496438184411376279e6a18fd7134e3b72022c51910da058c1a38131102a21d4022801304e2179c4f389bb1e61279e2f285db0bce14644368163068e04c440a8875008a004c1388725160e279c9cd83a507ca1d243a591ad29823cd2662d50b18fd2e8609c8723038635cc3819258966f335467b8b1388d60ec24f3c51902c60d1c098881510ea09c44ddc7d30e920e924c0c0f92611259e08b815090db0114009827102721c8c1a385e70bca21b40d381bb037a496452b86fd0e0611047248e63199a37cc4d387d30ff21d2463f88711bce05741d2444182061102436c2710e460d1c7048e0f18961f4c3e787490e7a1ddc2d785350a56525c4cd8e050e0a03e4660846b067e352c63f8dd902ba4d34a23444189e24c2466f43a188da5122022c3470a3203c40b38441068e004c436872507ea0fe41ec81390bb617940e1827101e201140b381fd1062279c43889bb140e259c4aa89e313960e841d280b106262c044c0964f13b521b60b380f103f6004c13881390e460d1c28c925906ea1c0c4368b37162607146b98df3021e175c9c981fd1c3e39444169351227a0b7c18094671ab12cde09883b1102a1974a804b138096059c0788139068e179c0d781fd13cf059c1388831106621c41d287490cba1f4c9fe8cd290db4964381816701e207ec09c8723068e21b40e28d731626379c4f38e6e96271c8c09c92590e0607ec0e28d7302ce0d1c4378edd1cc6279e08694ec90df1c8c52b92590dfa31fc743486d82ce03c41a385190882496437e813906ea295c00982710e4a21b43148de10bb606bc65e82b110de376c02a907d20a24d4432582df08b2215c048923490df279c0d08091014221bc42b49e783c25dd4437c2e31a9118a692c87030e0204e41ba8a570e4a1c8c0ee8e4d029a2c4c04580830bb6179427881a10bce398c3e486290f6a54f2436c01314ae496437e816701e209c43928139068e21b46f08ded0bce176c0d787d30f9e32f43a4966505620e940d0886f012228ea436c31124b21c0409c837514ae059c0788723068e179c2f281af13ce2e840ed81fd106221c459b83a510da395259bcb3705c20b946a64ba182aa05345898b070fa6398a59bc16701e207f4bba883110e20e84a2a8b37056233124f3c0530e061bf483e905126a2192c8e489a1246a107c937404582ce27ac5d089e70cba4fd2009c013008a3c2c07885190272390c181c161068e1102022c04502ba09bc18183f9002604e41a385191d3638349a9881510ea0e943a487d31e753a6e078815d1d363a8608594ec9d3703c40ae826f03fa20c443883a50e923a6a4ccc2e52ed9092616f83011b1a03aca33404584de0c0c1fc8013068e14640228163026220544078875105e0e943a487d32f1e3cea022c013060609bc3928139068e37ac70680f102ce01141248e21036237d453889991ca53a6e3e98e6c933304e474d80f10e46104420a82df0bca26646278e650a56473c9304c4f8c1e39a43db8e6c94e3059c87a9454808b04e4706816704de0fd41fc83d9068e0d9c70b81b11bea17940e18cd10016025415787f910ae29c45578aa5156621c402283a48493) (ReplayFast.packedGroup 6 0xc4409c834709a63cc407887d9038a3b741b589c104e2398c6a18ffd29aa05843fe49c19a8e39b4bbd88130ff6002c7ab47d9800a004c04f85e709a63cc40788139068e06c43ec82711cc6350c7eb8ffd02c20ac43fec46d000e46a23ecc013000a027c2f384d31e6204e41a385191a8e197c73644d382e204e43e7878709a607141b087d30e7a167c95a81508b3f1c8c9d444d382e2134a04fc00502720d1c0d7809f1e623b74124c0f12e22398a04fc1af000a004c09c83470a32092413885e703861f3c04f87d91cf641c47048f2b1e1e3aec0ac93530762205c18d88c5289e3c5c3db87d31e5a1d242a7859e8fb30d1c28c80f110b603c43c382711be6392472f8de708da545401f803d0002395c70a87d90a620dc43d88e50813f179c3e787870e46014c0b8809f0ff909260d78005002604e439185190bce070c3e787870492014c0b889c1013f14143a2926f239e4ea41b8814d0c12595c20f92350c5e027c04c868909cd092600683471cc204b4406913d13fa3c4c8388ebd1ade5664134906306323ba4a27935104923c624fec12d101e20bc00697489383179c3fec17102a20cfc6be801a8ec7078cb7546e580aa2702006c0f11e5d001600681bd0009088e098812902ca3ad2096c1310252059475940058ec604e4009800d07f20014022812d1c1e0dac18883470a321b9479d82711b1e3bac681973f01d6024c05987f9102220ec111812e825b14646888763002600341fc800508fa01141b58139025a03c470c8d6119a6024c627476383860032372c47d025b03e46a94005802600341b58139068e14640e18d5d01ca03e4096876312ca1b946b78d5b026209c44068813227a06c43fe80051aee2e842368cfc8dcb25946ec8df91c1633047068d4b009609b4157846d02be1b923b1cd5d01ca0d1c28c885b1aba03e40728139001a070c009836106d60fe450681b11b0e35f4ab3412d9aba03e40728083027200340e1801306c20dac1fc83470a321d8c01d89fd0362362c625827100ba3afc79a846d0259312e75e8ee91a02363408682af2b7a4ffa4fec7631aba039428c83028ec735740418013001a0d841fc81391abe383c62587d313fa1d8c0a84d5f9aba03e40728083027200340e1801306c20dac1fc81b11abe361c6c5c7d31afa006ca3781509b0f09c46fb8cd31cce386402e8039001605a423691469afb1f3c3e987590f0e460a6afcdf519a2385c6af800b265a4be2688c3471a213576009800d06d6354c23b95669ab7340407787ca9aa717942784d2381d603bc6564a0d81e2334470b8d5f141a313e157979929a11ff60658d8b1aca51f46be47cb9dd239fc6808269055e1ff41d8409d88ce0ec2006c1390e461794006810308824c24278858108e21b2c37d80130e46414c305966503aa13ac346862c80b3012402c8805227a1fb44bf803f1995016697c94d1197d00362f28b070bce004c09c83470a3202740e2800d08fa14d427880e501f2011402c87cb10b60dfc1388e811e4605644ccc46b2ae91f2e7078e6d04e201746f68e5904af056c01f950c80b3246402c885b1e36363c78a8d0305ca546a02cc3112e863584669951b1c9d01163b687d2801b02742f28139068e1464006804500b21854937930901ca03e412b89651c1e356c65446158df642542c042579a2203c473682711332358202cc00d027202740e285e5160e004c1a385191232134c2c0926f2612039407c80591c1e3cec138805d1e2a3cd4681816508da0ac48d4405990b60c4402c827119a6393c6b097430f9501665068256808b003409c809d068e146426a84cd008a01644b28e0f06fe18546ad437f9cfe3c4c6c68d0101d6354a02cc0f10a32016401d81610262204c3fd837f1a8e3f746ea82b12f0d0dfe138805d1bc243dc2368ff880b303c46a6805d19a639b401c82711a4643e2022c139038a179408b81df28c5003609c809d038a179458385db0bce004c1a38519001a1f3c26980450f621f4c436837f12ca313c65482711ab601a402c8ba09ab709c46ad8d8b1aca11b41d84d5b84e201245d0846d19fa3c4473e8d538562333e04993d699533cdc7998e7f0a9e2b3a627c965198238346ec8e0b1a9603bc04982710096057c236943a90db03e405081e129464c24205801b03410dfe0789645068e146442d80f110da09c44cc8d491952356c6ae804b00720dfa4cccd4d133235424e0d235006a084c1be49999a9a0004049888508da333a1bfc54f06fd221602490f890db39a46f58e650a9e313c5e44045801a179c02287ce90af586c3e944d39232538c4b3425781e239946af8e5302d22662006c139013a07142ed801306221c8c1a3851909aa134c266886d001a01e4046846108ee151400d86fb0b02192c30587b7110a00ac04891c904ae27044b28eef20c6215c5d0cd6f0262204c87b93fd01d632b24e0c0f1138100360098139013a071443685e5099a134c26a85e709e2021403980e5001a09c409c81c50bb6179c18883470a321f3c3e987870442182c3db87af0e92476c5d0835724be221404889c11aa6215e0e28cc1252e215c7004d539ade04c46a988131bc2361a6b7c16502b239f26a9d35f0261215e6a582b105ca215a4e0c85b1a9a35444e08d489aa35d9c0654d4d82b605a46f44d2388da119c72d4885910a06825d0c723023d)))) (q (q (ReplayFast.packedGroup 6 0x7146b98d8a8ab3198c002431d863a391474e8d27199e36d218ec26f063a15640ae8dec8ab309bc0b1831c81ab1b3c04f80051abe04e41ba872309020a04188872524b21bf406985b10cc6179406a84410ab24fb420a80f52ce5156610592c7257601448c886992aa1035604f80051abe04e41ba872309020a04188872514ae496437e80d30b62198c2f285db0c421dec0a887490e020d1c28c8dd7038a57842ac862900a203540474629a3b6041c0f292bb09c5156616f84f101f2039431485591c9d18a63148de384de33f22acce451c1e334c13785589baf027c0028d5f02720dd4391828114ae496406985b10cc61794310850120ca1dec0a88701068e35cc0d78d8ba61a361e4c680e51c46116e76e97111e610c2e364962881a700146af813906ea0a0492c833d0e021204392809f0cde140431085e501a60c2c91286c52af642b42b1830d26de26340e2430b800a04e41ba82811abe120433786c7068e04e404f872524b200141ba82811abe120428080d30cde5d34209800b0c420cf437e870114ae0c2cb45936e861758a40e2953d054e48ca005c1bb035e2e6c78d8e5500163b4a069c1390e460dd400285db0502357c24086210cde496437e87010e4a027c2f386c901a654ccaf0830b038a217c9b7430b8e46496437e81390e4a027c06995330a02179c6b98a131fad034e1888d5f000a120409c83750502496437e866f0d9258a431385e50c42140419e8a570e4a361c6c581c502fa4dbc963820d082a03d4069830b246a116c34c84289b17357c002848102720dd414092590dfa19bc36496290bca176c31087010e4a1c8caf0953d246a25b42dd8b070dfa1b24b148459248a58e26c3c6fd0d9258a419e870114ae2634a57830d246a116c6bec4930851357e04f800502721c8c6af87751eaa1bf4313837a9abf00142ed85e7062204e46af87030a0a0dec92c8ad707b20fd42f28581038606c46be8d5da33635746ed4d7d8a16142437f86cd0a5235dc337905100f2356a6bbcb670466435a6afc139000a179c2ed85e524de189c1ba83f5038606c4313837507b210ac68886cf0c4e0dec23d8529189619bc6a9c077134d312e37e9629134f10f491a409f800a269c04f437faa7a48d204fc005013e0fe4115837e90b354f486b437f813e0fd41fc83d9000a176c42c878718960d9c1bf8755144214146a98ddb233617946aecd5d15662ae45808ab69abb0c4c9f58aed16022baa6a9c09f18960d9c42c8787000a0dfc3aa8a210bb60fe41ec85e5062214242858d3f0d9a1e1c6a980511ab718841198ba10069354e2828305081e313a69fc66320a1312e04f83f90bb60fd41ec800502720dec38185e524de10ac1bf8d110cda312a688d19b0d3e1e5449a88a91a222acca9a8ab89a230c4c9f5953515d9312e04f813906f61c0c1bf800524de179442c87870d9a312a67ec16327320e92627ca6314b629ac52f8b0114c1312e18886630c3e10f48328ba1246a01440399191271a1a6402b955097430a848ce830890b3027c1fc87ce863b216418e49e7838a06040d081df2ca1269e3b58e868fb308bc86b47cb817648d2124c66f16ce023a009c5e70456004a04fc0050bce027c115c7690fa5027e00280138272001e1ba92590e06189c9374005862204e41a385190026001412480071dba1f2c7318d43021a03bc09788130ff6279ca21836b29a9001e1248007000a004c09c83470a321f643e585e7037a27f402287d30e92027c115935310261fec5d08fd31a7a269c76c4ba1a6a6204c0858159009609c423694f907624ff42a780e51a7e3b04829422b809609c41888e851be639246668e5f134e00e4236815f228d027e1388de719ba027c077822a94431c8c38249fd8bce1f3c3c387d30e7a0e9c022817b13fa167c937814d02a2082c0e989c112e527f60bd8a209383015c237808e9377043c9bd47d9849200140098139068e146476d8e61021a04bc40987fb0f96350407789a728863f54157836b1ea11f2e0dd80068493069c003422b9d5a26ec66e409f99ba0ac474f4007800a027c79880071dba0d1c09c824880175dec407882f01e25d22003c005013e3cc40058013062204e41a38519035e40041388e6302c204c4409883d000e0dac7a994d50455001e09c8e6302c2350c13880f1068e3f5c29a82b11fde001c23591a886ff0fe43e942579bce395c0258256825b4194828837c813f002c009800d8bce0112005c005002604e41a38519013e1f640058f31001a0dac0d88edd138209c47318d431d623ff42369390801b3cc480082711cc63ff42368ba080171f642f3809f000a004c09c83470a320dfc0e2836b06c2002c8388c4b001a1f2c706400b868e1464078812d04e227f40b0813110261fec00583b108da11ac6be8fec80173374741800b1cdd27f613880f11be6333472f8de71c2a00e4236955f0ff2002a096ce61025a204c3fd8edb1a82002c7a8437f8026179c3e787d9013e001409c8519036227f4838837f189709c473d8cfb1c1203bc1d8437f8e460d1c28c800d1c1a0dfcacc8d5b00a20284831836320a2084c86b905693fb0d1c28c87fd04e227f45d0846d0cbe34f25d0c1610262204c01d80f1076243dc74f8cdd0562001a4fec27101e2333472f8d4d1bce00e423694ba8ffb398432f8d408fb3179c04f80050026) (q (ReplayFast.packedGroup 6 0x1b2c322445b817614c42f2875b0016034c28583a90a0a054428487030dfe00142ed875d013e0c4409c8723068e47043de836b038606c45b385090a0a53cc294876f050e0c443f3845b0cd618d4604808e8fcf142428294f30a3211fc27884d500e61f9a3dec6cd0f7e45e41be8d3f0f7a071418e80212dbd1f9e86b820f1c7209a4113883d1026088c2578e0e8eb7160405d40d78d76561c5b2970080bf03fc02f40bb800a002c069875d01762b3404f831117421d74391876f24de04e42f287871c8e0d8456685db075254cc36680d7038a187caf040d782721c8c6b980d7052a03048c897a681af187c986898d083e108427240bb800a002c069875d0ede49bc56681390bb6027c2f388bb01ae27843ad80bb038a060c2a584130622189c6ed919b2e9a193434f86bb152e3c6c7f1860f0fce2ae205dc00b01a60ea400282870ede49bc23d808f027202ec31389a706f91d6e06980d713c2027c00580050eba1dbc93788bb159a04e414383110c4e0df43ad81c50cc610f48328b028eb7002c06983a9000a0a1c3b7926f08f6278404780bb134d035e04f800b01a600143ae876f24de179c45d8acd027217942ed83a9050e0c443ad841301ae29d431382d294eb49bc2ed81390e4635cc0d780c12f4e5b143068a771ffd035e209847b08560c4439186271a2218a41be874f011e0cf40a88b1701ae06bc3268a971e963954752911f1ee1035e20980d714e922ee1888139068e0dac1b081c30362460c6288c65188a456c62d80f12ef60254968475b8eba1dbc93785e5050e0c4445d8acd062204e4313837d0eb607143268663087a41944b48b03a46a063c050841506091d6e09c862706fa1c0430f843d0d9e2632069c0d30e0604e4581800500160a1c82a80d30b02179428385050016179c002875b07b20fd41b581c3036235745b3cb670e0657ac29490d68eb71604362870302720df46bb86210c8b1bfca5796a481a70014005828724ae001400580d30eb612049a5817f0c8a0cf4b4585ba8c8b1d6c005809f000a04e429a86448eb7034c002800b050e027c2f381390bb61794937842b0c4e406c30f843d0eb61c041b0833b076601d42a58d530d8a42b44c681c48eb70df41ec83f51a21034e002800b050e53d4069464582fe12042dd934b068e1464a058c9b18a231940b08131102622444c2845d1939034e002800b050e04e4937847b20361b2430f86450e020d8406a80d32d4919169378005001610f4143901b0c4e04e41be95eb038606c497982870eb649bc23d813907220484322475b80ea0eca322c5290069002e6af852b00150c763668d3f1ab5002e00581bd06390f96b6d9234863b002c1fa8d5f0e4a027c0028139068e146418e83e50e921d6c3228ba18d965abc95c4645ae9a104c5cd8fb51bc639521f2c00b013e179c1fa831d07b200146af84810e4a04e4391853517420f9432284110dfa44543df8689283d2e861ec83e50c8a1bf4b8946458e462b5c82b866e87cb0d1c28c83e48c874fac559455986262bd21f2d19b2e9a104c5cd8d311f6a3954384826f2aee4e6a18ec00b000a357c240809f02720d1c28c831d07ca1d2462592f50ab247042f28535038606c4294864506ce0fd4321464589e2133426480731a15156609c83e5013e1dec28c83470e920c742ed855888b7036408343e5863a002c1fa80051abe027c1f283670bca14d40e181b108b602149c6864386225354523445b8dfa1204391866f0c6a0c2c3468529246a116421443e5801600146af84810e4a027c2f381390e460dec56b86270cde415c2ed85e503620f94322431d80160fd40028d5f0e4a027c2f38139068e14642ed85e50a6a070c0d886430b621dec3ad8ba125ea54cc19f815115621d241a38d7d010a09ec9c6930b063a116c70e4d7d86ce0cf439183110cc618d412c868f2639190e32186fd2a66354e69883e5aeb60f943948b4f16ae2d349e28b469a635d6c5fc8ac1171e4a0c5aa464389020c4439183470a320dec56b866f0c4208cc364864317433144632865f188919162408ad70cde1b24391837b0466188418883470a32312c321d40b0e0a16ec322864300ea05cc5d081211afa00d2667d689261655424c6c98d295e01cc91a4c4b98a2378c64140d581aa354c80d40d58d92312a069c6fd0e0219bc21e86c9061652bc91a400b8a02002c06a809f01a61dec92c8d5f000a04e41ba82810dfa120439285e70bb618a49638a7519631044b584a758c1a29dc5098fda8c53260c18989688017140400545598c1a29dc7e38de31cd5002e92c800501aa027c069877b02720dd437e87010e4a1c8c1a385191bb618842ed800b038a156420895e10d965d3453a860d17363f9a2acd6af2e9a104c5cd8f1b1caa197c698400b82721c8c002837501a6027c2f280d51abe188492c90fb0ef6295c2d881510dfa1c0439283471ae606bc2ac841100165ac4ba64559a61a07bc0f884130f76361a18ec31100ce3a1467e8cb081ab027c069877b14ae49646af85b102a21d24002813906ea0a0437e872506221c8c1a3851905be0354a9986cd0f7e156483285db0f7a18a47be81bb27da03d4072831d1c460c6467e8fc28c53027c92c86fd01aa034c3bd80051abe04e41ba86cd0e460a042ac85db06221c9483287bf14ae1ef42f286210a0216c40a88701068e) (ReplayFast.packedGroup 6 0x383c7868f3b04e61d2c67e43258a6604e4097834707ea06c419388dd064a0bd479889751f863ddc5388fde91bb0c9c16f83471dba3cc46e78e632ef64d5c807453380b2179c09c87230fa61f3c39e8777000e016439185e70fa61f3c39e8777050a04e409783f5064e0cb4ad082df01ca237472f8e091ab214cc4a448dd80b21c8c2f387d30f9e1cf43bb828507ea0cb407283270d9a401cad081b10f0e0d1c28c88dd05be02ec098880d227a216c75d94671b1123762cf895311ba586a4ccc5332f85254e3c3840f2b3523763c3959b0c120542097c1c32ade0dd2069c0a103c2068205dc16302c2056473b40598bca04bc23e8b0709e2021402c83b30bce0164022812f0bca11f427880f901ca4dfc39181390a5611045838d73000a14642d3875f017607144b38c7701a60dc432640bb8bce0164022812f0bca11f49bf87230a5600141b08c770e09016609785e508fa13c407c80e500e602149bf8723027214ac2208b071ae614d400283470a3201644a98999017619bca7895650ace31dc3a386c7256a491446e49998bca04bc23e84f10a320d1c3918139000a14ac220937f01f201645838d730b4e269c0d88a5702a226646038e369333203489e8998934f11f427880f926fe0d1c7828daf1d8e38dc4df977a9333269c78249539f523c147c28f951c6e01741398161007e11aca1f40598bca11f427880f901ca4dfc39181390a5611045838d730a6a179c1a385190fa61f3c11585a700b207144b389990072254c71a8dfd1c4a38ac6ee88bb04e635da4a9c0390a32301c4068813227a53446c089531ace36b46d08da5009653aa4ccccf110b6331a02cc7870eae0d1c0d88e1f250a266463f8c071c6a37f47128e2b1176353c139846b00b131fe4068813227a53446b38dad1b4236446d2846b26c926666788d13198e347468a8cd702ce09cc4cc412f9af2179c097804510dd04be0028d791f4235e409781bd24b21bf452b81bb0a6a179c00281390e460d1c28c87d304561d2463f8d311ab738bc7cf8f931f02356c7474d3180ce34c47424d79825e06f429a813902023024924832c9abf350cbc38dce825f14d4924812e99a300fca8a4cc988d600e4a5d430380a23d3a097c5e706060114097886f800a3e82181c12f000a0c0c2f3822b1f41006600c80c4860704bc002813910de146457e8eff060638ba64ec055011d23f6406913d201e3b12437c12f0bca001409c8347035e4c343228eff10de38dcb888edc90df04e4002812f038606bc2f2930d1dfe1c942f383470a321f3c437966911fa284c71348fd8c8a216a097cd5f065a04bc47e876f25e523f60978d5f065a179c0228ca111fa1d7c97948fd8a6a14ac391870506c6559a097cd5f27b204e4097832d01ca568419385350bce1c8c1a3851924b2295c37e88fd0456327265ed5330d9a578247ec51911fa3276731885b1e6123f616f87d318fe327470488bb197a23f46ac4cbd917633246658cbd19a209cc01f8d7788d652ea64ecc7f0a32216c64e4d5b84e62c4a64ec5191e423cbc73d8c9d1e1104be6af85e50bb6179c09c81b12b42401c0978e6307b2356a097c32d01ca56849ec832705be0d1c28c8d771af23afc086812f101a44f4a338d8e9af30584098880d227a2a8a6bbc3d92b42401c6adc7d30f9e169c70f8d5a9abf14d4142827d2acd35761c5933a9ab71f3c627d669189d354e3e787d30e7a5992698ccfd1f0134466638d1b19ae459468b4d0ba0be550c2084ccfa002119c7fb46d79f3e3a3c7cd86d71f2d32de0738da8993b09cc1d84c9ba6a604c40b28e90937738c46f88ddd1c6a38cc23689ba989736bc9908d1e981309f41418374980f4d4c09881631d112e8639183a70eed2d9e0738d589607039c6bc4afd9dfe03b468c4a97a1a640f21f2c3e51b02039c6784a7594ea33ec0738d8894eb03b40748cb6938755cc74049a79b5e347c0748093019502ee23e8e371b5e347c74a8129102655cc3fd80bb160d252666688fd81265db245dc16702b6377a3f3c55529291ef602880f3011d1d6e0748dce8c8b4bec6d440c9819238d47188cc71bba38446a6846d007203b402586448e9f413c73d947d1dcd1b666e595811a791b5e23691648c8b09b489040c982c204c483a864480bf11dc02f400b9c3638447148cc71a9e002c1088261019119160ff83e581da03a4657431d9c363894714800b1385034e71b8e951a3e4f5c0498dae81771274a8f409f8db219c436b400b9c360b9c6a74005862202ec00283f5037608ec16940058176002c00280d30ede1d7404f81390e460c7431483e50a8a160457e8ba087cb027c00580d3063a18a405d81bb0bca00143ae8287062204e4391847b0a624e3c3138acd258e11042088c06863b02ec0de800b000a034c3b7875d013e0c4409c872307ca151400d86ff0e0614242c0837d2a664fb4039831c87cb02ec0d381bb037a1794005800501a61dbc2ed875d07520a1c04f831102721c8c23d8531271e189c566844106fa1d3c38083e513c24b1c4a4857f083e116e294923487cb0cf4391845b2a664fb4039852921a60f9222dc47b0e46198c848845b27da183408184e288b742441059309209a23f466740bb817614c4924875b000a002c069875d013e116c32283eb1741191622d86290eb602ec381800502720df4310823321ae))) (q (ReplayFast.packedGroup 6 0x1c8c3c3870506c20b1c3228305063a216c77f437f8262203c4178d19022a3bfa1b6cafb02a90b1e2f387cf0f6e016402080050c8a04e41a38519053b3bfc7cd8e2f1f3a183c66f42238f6e59a4531812f9f363bfc090c60f1f39004e29887230bce1f3c3c387d30e7a1c1402c80410386004c1d383a902420dc42f2812e8243015c090412f8e461e1c38287870d9613944f4842126ce2632090c9c1083e1f2a06aca131f15004e39180130eed021e54f8ffe808304bc141805902721c8c02081a7020205ec98996f10656035404380510606073c06d82f32b1e435c9378439006a48d409040d58bca110437d96670b01021e097828300825bc4080832b052a0b7c1549313034e06ec0de805902721c8c1a38519010e151438186fb0b020df4a9986cd081e08bc4fe8a1b21ae024411191ed01aa35649eb8d7081ab01945b38b03026235c46db80d51b79088e66e8d291a5e3334673812901ab0ee440688252651021e097828300825bc4080832b052a0b7c154931302f606ec0de80590bce04e429889c1010e0a7406a86270c3e0b6a06ac72301aa088a14ec28324ae0a0cb78810106560a5439f812d262655fc98a84e2844754bc38240d58e461bf43b883b2810f04e43e987cf0ed61b34110840f025a0c3a020c12f05060104028854b2b41010609780590bca04e439180d500824754baf937f0a8a0fd403c95550dfe1c0c1be82c70389010609c8041010e2e7c19340878446010406a8087025e0a0c02c85db02721c8c650829d0a8a1bec2c090c72d620bc4176836d06d6188465e81c486db04e41be821f07ea06c4196852900e6435a14ec7230a621c143ae829c84470354043812f00b2176c09c872304460dac0e2836d0a8a1bfc37d85810ee20dfc86395330d9a02a415c95fc86db0db4111837f84760c9a1b6c0d5027204bc111836b038a021c14180590bb60db411d95fc86db1c8c4ad87710e7a1cfc09690912aa21b3c271869906da1832111c041010e04bc02c81390e460df41fa82230a8a1bec3b895fc84471c8cafe895b0ee21cfc84889e90c5d010606a8087025e0a0c02c81390dfa1c0c1b0926f038a088c0208327065601cc2a5429d850657f41d980750a9501061b183610e020a0c14e80412bda4a4214ec701065a187c039829d083e1b3c1bf429da48a5542111c7230ee2188cafe40d5810e04bc141805902721c8c1a38519035e55bc07e93d921261d3c15480bd0e0649bc6b9829d08f603541c887490752270461085011c7212bc111880d1026206441e8eb125de042c7bc94831ee51406794906f1d023cd48b28e0e853b0a0c2804087825e0a0c2f285e702721f4c3e787590f0e1b64510874f12920dac0e2829d010e0144ad080a10fb10a763c3975f26fe1b2c03c82c6810f04e436c874f025e25241b581c50bce1f3c3c387d30eb22884298876b0506176c043829d064e0cac03986cb058d0a7609c81c50a1614243e787870e4659ac366829d10b20c3c50d86e5058e063c34748598d9a1e1c20780a905721a3e5098e48810f04e436c874f14ea04bc4a4836b038a179c3e787870fa61d6402c8a210a160ea428281510a6214243b5874905060d1c28c8087064e0cac9b49351055208bc039935521ae0b1c04887b30d1e058409888130ff602cc4d48d3719ba459469e468f94ea41c46b7895310ed021e09c86d90e9e29d4097894906d607142f387cf0f0e1f4c3ac80591442142c1d4850502a214c4284876b0e920a0c2ed8723068e146416f966b0d9a1a3c0b08131101a44f442c8057058e0cb4043919926aa094c83b86e51aa602440668a131b6d21661a381610262203489e829d0d9a0b7c110812d061e103c0d08091019a37046b88dcb145a3712347c29d0d9a0b7c53a85050a1614243c383470a3241c46b78131101a44f43478057058e0cb404393550dca4d646c442c7858e08bc42c468f9ade1b341a38221025a3d8c18783250f6e254a14ec68f053a0a54aae49539952099c6778d7f1de639ca4a4c6d90bce1f3c3c3812f0fa61d6451085310ed6559a43bc3b1064a1ff60248d648e9f070cab7837c8db304bc2f387d30ed61d643e782830bb604e419f836106760d8c28081c50db25684bc2876300821f1236cc5e7025e1f4c3b586d90c460c9a36cc13900b204bc2f387d30ed60d841b185e50e0649bc8ea82830a021b6416f8ccd1c9235645848e148db3179409782830bce1f4c3b580590e0649bc28091d514ea134c1b1833d068e146436c825510b621da36cc5e705be179409782830fa61dac02c870324de14048ea8a7509a604e41b183470a32188c21e832d00e648d4048874f02c204c4406913d0db203346e6826d1b251b660b08131101a44f446e86d908da1ff23a7ca751ade04c4409874f1e5523761d88325009235c243bd0711dc63d8c6b783248a03188c9ec412f827204bc0de8c090a025bc2299c0e71b9d0e8636596652bc10c9601d943e825f01642f281390e4604bc8ea937f0a8a023438188772b6504be09c812f00b20d1c28c8533064a302492c8375038a1c0c937862711ba25d44a9805d1292399c7228cd31cda266401c83a092a71c0402880f72b42028419582c7246a1084a4349498a320d1c09c8059025e14cc19292590e0649bc1ba862711ba058401d897500ba3ff47e19001074309cc1d048dd9e6a) (q (ReplayFast.packedGroup 6 0x14ac4cd80c903021c1210bc21729dd063e1a8885a82bf3e7c7c5827302bd060677c8e7b1c124d4c40688190302057c7874181859e0ff402383c51e2d032677c8e0901923b9a0afc35119f9053e13580c8825b059c096413195320682096ce831c2a341c7a68f510096042c076846b04e61fba079c197006903261a98cfc80271d5c3b487190f0e001429585350026559a04cc97f227a5602020c6391621004e13e969d29dd002e02587fc800f015413b808e800b016400580050e4604e404c812c800b001c00585e71da21f3c2f387d30f0e001c00580590bca1c8c39e859f000a03e4268938d09aa25ccafa8776800b002c020800502720d1c28c8e2f1dfe004c57e885a802701442f2854b2619001e02c87230272002c00380130133179407c930909aa18542a24013825a001e00580590bca04e4391975d000e03e498484d50a8a1c0c37d9491002606f4893925880271c8c02c813900160104bae800701f2179498485450bb6135437d949110da13c423084d1271a1e1c2f38005068e14643e9874901323444009865f1c6238cc30789ba800f179c3e980c90016001c4d791271aa5001e02c81bd000d03262f387d30f0e1cf428c8347000a010402c81390016026457e8e2f1936203c41797491dfd026602885e50272070c0798099261a03241d483a7011e04c4284850b0dca253a098c1390e4628845969234819304e4391925906ea06043bb8703046a43f4937400b8192002c2f281390e4604c4583844102061bec2c09713041904c6064812d808221ba064c00b037a01642f381390e465d74064805302de27f492c8a5706ea1bf4381814d0fa61ddc937820b050243f2064c00b034e06ec02080590bca179c0028139068e14643e9874901922c1c08184f1041a1184238860b1a2204b440294d11a9e36ac6b391651b4d04b6408881d193638c46f88ddd1c5a38cc0af810f0a9a0502064c041000a04e47178005008236a428c8347000a010402c8c9b101a44f400581bb29a2346200dccb71a31001e09c873d0e46001c3bb400b8016010400281390a320d1c7828e371b5e03a442d400b8bca002c583805902721c8c0a78545003614140a8872300b204e40a785450a12006c00580410bb6179c00283470a321f4c111876b025a0f9409880c9038a063c6638d4f1a9a0a768aa94d0831f0d1c01d8c9b02c22034409880f227a0b1c3728197031e0a72163c2c71b5636946d68d9908d25dfa163c04929a2346c68a8d0d1a3a099ca35429d90261fec406913d063a06841548091019602cc65740c982721c8c2a285810a0a17942ed85e7019104b62f387d3074e1d2439181390a8a16043658519038606bc4cd966900f211c450f8b75025a253c5098f871f1a3a2c5168f888447179c39180590272053c2a285810a0a1c0c2f285db019249620a7c00b0bce28d411184d30e4a179c29885e5261201cc51a8477160e016400281390e461f3c3e987870d961cf43bb959b0e0a167c0a786530c16599c197833d248a0b1c0a883ff03ba027c9da968b07b240c48c38907120a111c14588e710f21f841de8b8b0d7218ec36d87392daa2d12111c00b0bca4c240728073146a14c402080590bb6179c00281390e460d1c28c87cf0fa61e1c39e8705159a0cfc19e9245053a088c0e282c706e21dac169836d063b284c18e8e27100a204464d436d8f9e1f4c39e86cb2612021423b8d530c16523ca5a93b4863b068450980910196368a163c3750c4e58b2111c5e50016179c3e787d3053a04e40028059008228d498480e50a621c8c3c3873d0e0a01cc2ed83d903620d84b3482232c590a7639e86052c89088e329809f120a1f84452842b0446331c6a793210d42128496184851501088e1a385191936203489e8819087a198c91a94f30122032c6d58d67131e369a098ccf11bfa360464d8121901a035689e94d080170014020800b1f41004e6fe8e751e02459477e400b8e46016409c800b0a8a160428285090e06006c00280410c8a179c1a385190fa6004c3b583a707520544090837d01aa071409886e526a241f48e487b7053903560a88347035e59a409895690dca02f406a41318c8a3e6c7178f9f1eba11b40b2826711b904862f3801300b2002c00d87230272151428287d3075205442c085e50bb603261ec81b1189d004e2f387d30e46016409c800b0a8a160437d87030082001492c877706f6070c0d88d3f0e461514282801b068e1464009815102ae38bc77f8ec51b5226fc098401384460c1418e80bb06fd002e00280411f42010400981070a6201642ed85e702721c8c3e987cf0e7a1e1c3828acd067e0cf416381c5001603243b5847b04f65dc432390fb1842279c0c081210c824722090c7b7291e0db2064c73d2c5a2e841d489c1044204b2005c2c70bce1f4c09c8121008200142f380590a62004c16380c902721c8c3e787870fa61cf43828749020e0d1c28c962d17420ea4269837113821b5c00540c982721f3c3e987b7019204863b5862706e9032609c87230f0e1cf43828749068e1464b1684d306e23bfc06481211f35029e20880a703410b1e29887230bce1f3c3c387d30e7a1c1419e80410026041c002805902720d1c28c81b106c258b423d82c704f6308412a815705be3bfc7178da911fa04c2163c519068e04e400280410a62179c3e987cf0e7a) (ReplayFast.packedGroup 6 0x108c018848d07ea45ba42cc7870962053a40ac479088a4f6c210814e8fb302349c047638d5e507a3a7c28506051c9636593b52de915660bf87d885b3059c83c42c784ee419215fc68d24c50ab634482d881771c34488978a8027004c05d41818e222c9a0a7c2bf249d04b696693690b7500362ac8ac0801700343a7800a80371c849cb400b801605f442c8873041a03ec07a810301ca021488887570e321d244378763102a1c943c380050a3214e429585350e0a4844156801b058e04b40a7818090ef0f845594875a1a61392439c00b02fa216492d486f801605f43b18535048921b61898aa490b3182c005820b000a3a1c38c87690b4e16bc3ab9651292250140ea88592be64d4443685e5292d21b6365892309cd21663c38c0504ae3094a4b401b8036356a40ac1bd00151f9e046807925520754a4847258e4a1f9a3fecb8f17da2d5457a840127711f9e3c38e870e321d5c66247d9a72a16ea3e5c16121f11ea601a90d708511d8e3b494f08ebb05840b38e3e8eb305cca7885bb011a11e4ab0872129dd1d3e2d38e868e4b179c115400b80163a1a347d74920ea52c21a7c34f0d1e39241a98f46869f1a3c1a8834f1c291c063fc951e8dcb1a7c3518aca8017002c3ab81730b4e1c643c393aa86db0db470446d982c25ea236bc16729951a3e7a18e3f06aa3eaa337c27d05864844382465f85860c9a322d1c309020c72320c6ab2b3d185601d803f0072332a298c959156514be298852e8b3f02843b184db28464a922c0c26f04d2384a05dc0bb1bb205746ff4501a00e14022a2c25f04b63d62052c0f706060c84071802d014a117cb7a453181e22bf2297cafd01de33ea285c03b007a00e46614509805a578a280c30d220a16ea269c3cb0e0912be5258313148d10f6271847304ad10e61a9822887470e1c8a0437f8c1651321b8c0971aa10db67788f091d7627247734325843600d218ec66f0502597a12bc6cb09ce138c249845e8017002c7434217a90e0c9a064d7652271004e0b088ba801f1e1c3d883c50e09002e2f280050e321da43b680130a6a0c74096851901920c94007800a825b09c4134826f04ae3d12007c7c70eae1db42d785a70ed21c643a4821700da003c2358463025a525c04280f906da34941be8db286db001428c837106fa371c1b68d95029e14e450643719a7232e40fe836d105a20c4684913d10e2053c97c83a5141a33a41a781ab1a5504b62d785a70e321d2400285191f823fd4096808506da3d440a785391cc10db6a77803304264d52096c0570b6216bc3a48519011e14e47578e6126a6053c40a812d10ea09d41d183891ee9003e036800f19b63aac2338ea91d4e13448ab8d6c801f01b41b6949701f2003c690837d1b61003e0368519001e0df408a882f101e4d4c29c8d54801f01b465a81fd105a20bc89e937d1072032c0678389001e0b7c1898d0f044a4d44682436d8a320dc41b6437d81260454bb6882f062628ea1b8d353101e20bcba44217800a085c01f8cd106e2525c07c85db06fa0dfc6b480490132058429c88ba86ff00141bf89cb13d6281c4ed89910f52278a1bfc167007e146487b809910e60e9429c8d492f520d446b181b11ad50df666c8cab02ce22121b8c0051d320dc44e589eb140e276c4c88711237224b42ed90dd237a278a1b8c51902ce00fc87b8873074a14e46f397a906a239bc0d88e9e842f1e1c10b83711d2e059c754949701f235b4024809886e300e4a8a436d8a72395a10bc5191a42336c0ae804b0762332c699852f292e1c1404290f9042e2b92005c519019214d418e832500261db43b48749000a3be41b6800b1e423c7423584d11cfe34046c6809326c214e4706400b8e921da43b680c90a6a0c7428c832500263be43ab87190f0e0dc41be8e771cf6525c07c800b1aca026429c903486fb3be428c83b106fa057429c8dfe86fb14641d8804b06fa525c07c80990a72352a1bec5391c110dc6002836d007e14646798d0119aa2cdc025815d19f633043f690f7292e14bc4028873010a03e43828cad25f2338c0d58cf520f60e941c4834f19de33b410d94ee86db33dc73c8f0702ba3c7ca4b80f91b0a024c0658805100621c489980b305523b941d1942707123bb204cc09300721fb404c87f9062602ca192c0e501e203ac0778cad19ee335467d9497093a13542688cff0fce33e218ec5390bca14d406480130eda16bc3b48719000a146419f831d1c4a3dfc7448f8301764d4c235804b10260ec43d382571e790c762d7801301920cfc29a876d0ed21c640028519063a0db46ad949701f206c41b88167064a38d46ee8cc7199238aa192c16706fa3a4c7468d671d1611ac024835106490df60b394ce86e337f477d8e7516263c0a1b6c7690eda16bc19f87c70b4e14640e285db07b2356ca4b80f9189d0cfe07284f115f90c7612b815e819306fc064425784be27147ac422392aa43e20afc26b04e63cfa064c0130eda16bc3b487490a6a03240af8223133638fa111c22304de03c44cd82571cc1088e4cd8e2e82bf14640af822301e2266c163cfb71d323f0423582710761088e4cd8f8082bf14640af826f01e233f41a881c313363f5474f8b131f9906067418f5116263d320afc5190386266c0af40c98eda16bc064899b1e11032600987c70eae1db42d787690e321d243c380050a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175a045c37f0d961cf400596b10a72087404581c50f0e16bc26d944d261a0bfc94645af8b5e14e410e808b038a266c00585190e490dfe2d78539043a022c0e2899b0e7a002c28c953306fe002c392cf311dba398c3ad868e88832aec1f08b20811714e40dd85370a5611042d8821d0016146404594dd222203949308fa10baf3f5c7588d431dba398c1588d9c848b0914ab3930d0eb207ba280c2450a01174e03b84fe884f109c5344581a7ce55f4ab3836304fe484210ec21d0b0214e42d945818b0208742d985350a5614dc3c380590ba64e0c3a1866f248e14022ddc07900ea16ea2e9c9b30a011606005821d096616cc0de81c30a32141e2978edd1e621a3c73144b388fa2c1c2dd442794be298453591b514b508760e0821c829f053c908442584de43e2160c71507f24ef207ec71501fa27c427f421d85821cf4045800b2bae5ac42f589df0f3e0fec212800b2bae5ad438a8aad207e525c39e86cb0f0e4614240821c884b1e1c26d8d0a843b1c54520842509ca1a6ca749199043a567a212c49311fa42ba1d8c7050ee60d848c2436d9af60df4675436983fa20b489e868f25f216046ab8d5505a3118c87c42c180b21cf400596b105821c643c3852b0bce0b44382434581ee13fa168c3c507f90b0638c82d10a6a0b02168c73d0116002cb588059055216c42d785190f0e06f40e1836900a2135426e852f24c20b441a280d90602023c12f836d0ef23ac47318ccf07610db6297836d1d623b747bb85d71f850da60e181bd0e7a002cb5886cb0b6216bc38c8787068a0a5418482c309924a32161c10706d20b0a1a2c08b07de1cf40058cb0858741843b942c18586491a115c66d011e52fc012834527cd022e00596ae808b141cb85400b808a11f4005898d207e16cc115842509e10116022808b10b21b2c16087870016263481f85b304561d5c3b0961b07fe1c9425980a1023e06842e98953084d1c9694d892323e24602259d4390152139a213c7870e09022e005898d207e022c23e84f104561f4c212c7610965022e005903f131a216402286cb05821e1c11587d30eae1d84b0d83ff084e022c45d8425091646042708725060257cc8cc8953865e2532392c8590d960114005898d045640fc3e987570ec2586c213808b11761042212c3ff0d961e1c2f59439092a5c2c3928703084a46649aa830114ba29ac5238a4b0e1e49b245dcaad0d964394491848b23021384071802d005622ea491d0151245253652e8a6b148e173c52a49238d961e1c21e893d01c61a340168a852de61c9242cc0450bfe002c4c687e78bda161452e8a6314d65c14530404580162634022860b0b66354c115876103c2064c2f59181096712d4b0b4045808a12cc38fc47d133512ce30582c1008a002c3f387870d962164986848b09c21c7c0f9840d0f622a1407080dd131a12cc11582a7043200cc9aa471f82e61c7c0a848598fce182c3c381f110b2138c38fd50b1299011630586cb001626340228179084f16d44428a84808b002c4c689230c161b2c1608787207e16cc6a987570ec21034207804508fa13c4a4f85b5091605cc0f8895301ba1a6c1538033005e177c28b4045801626346a9840f081a16cc3b08757058240fc55680450456109c491860b0d9607141fe898f09161384542871f29be264238fc78706f61c7c8cc499183e203741fe923506ce50724c7c4270bd62a3c24a851321821384542837b26a24d524c6c7c70b65254e0f880dd0e0a54fc34d492380161f9e305915f207e16cc3ab87e690df2c5458d8b0f030a2c9a293c15d0a4d12461f58410815712440554859a99a07c21b4cc210602041a128c2212be60944180810725750b061b480c30581123eb978bc28583002c16085b288475c0c5de42c18ed21e1c00583690ec2108c24787b52afa23f4160448f8eae5242213c07900ea16d2211c00b10b10e860a881f086d3123c0bc800b0b6640fc1b48aad08460e84b0d92bb0b6a11f4213448f8016123c81f94970b661da425a957c8a4f0e24917448f801616cc1b48423207e2ab41d0961b0ec21d5c293886f038a248c19590e32ca2123a491c423001616cc1b4903f155a0e84b0d852710de071435a87610eae1e1c86f82bf05360a5c08f84c508f216d403a898c90df1ad4556903f29ce05f410684c5081e0cac15f4527801616cc3b4957d0846002c2d987690eae1f1c29381c50bd6174c0cc87610f0e248caf745278b66539cabe44b185e20caa213c4e32dea50ac15f43a18d9a0cac1564369801616cc3b0903f0f661ebc3db84230f0e0da423e949722be16d435a85ff21960e840bc81c486d3002c2d987c70ec21ebc21187870962149c965811310de1ad42ef84c5084e0da4af644b1801616cc3e38761207e1ecc3d787b70846253c2f586b512a60714258848b098912c62f586b50f0e54f408f8479096216d434d8075052e263621d803492a71ad4556903f29ce457c0be84c5240e083434c82bf2bda075c1959051061d253e2e8860329ba07124a4c17d29a5248e311916e91fb11e4ae4448f8d9a1e1c35a848f2bc123760b98966917709549aa4885891612542f544238d96002c2d98769084655f2439ca5514962934ac48a6a90df002c2d988598f8e20562ff85ea891b0b2c8b94423801616cc3b487570ec211e43c388150b6a01d442c951d0066) (ReplayFast.packedGroup 6 0x38dc9678ec68fef181c271856b03e11f9e3a087170cda1dca3dfd22729d2160a3ddc76929f91ee623c95268e4b52641e3841283df07bc2b381f48de31bc4b3a437d988a31941be8c488baf07f4aa0882d04de44f471d8d268b773e4474a83871f0916c674a8acf1c6d167e8b884e28ab3181c27143678f164a3a144c28906ce52f2295c82d2e9102de05b83132b010b0e7828d8f01d60b0a283c26f0dad14061b685d703f912ce6c793211a0511667988e630a0e3b7221ecdd326423512191c3230642023a184c6cf2a922a5c10d8308864b104c0fa42d781d203b4659425da6a2097419e8376846f08dc9ed425b9e4a3c247048f2f08ce00ec8be408b80ae52cc22c832480b34efc36a400b8016022c85185b30a72016208ec481283d0296a89938880b3002c045922500b2428c3e192610102079c612859e80b3096c08e80590016022c91290a3014904d624090aa823b14ac005808b026a070c08e84b3244a10f49868059289a0aa43e1830105be14043ec938329ea3cc40098f592a820b5a284c7150f41016602c825b8a560472096c2310c69016600580592d5e16ca02cc00b01164dd409a92250a3214ac28084b3035e070c02c87d9025a156412d8f311cc63b7416b850781e21a3a280c1bb026902d607680b4826b14ac08e8134814b1f0c259843d05ea0c9c9b492cd014904d629585b30016022c09a852b244a14d49c18500826b14ac25981348997132c49e41358b7616c409a852b0016022c91285b3061a4e0c28c85350a0e47c436590ef0e4a5bcc2ed85088e4b138434691c48b77002c0459225087916c609a852b28e904d629585b30a56002c04592250f8604d40f0859f896610f209ac08b0016489429587c3026a14649ba830d025a525c2834135826a075421e452b8116002c85145178d3e42c48b344bf8c4e303a1f2c72507c90f3623c92272bde1c5c8b74043890a010a16bcf8f1c6e3e141a887e6845705840ad8dec834311ac2338fea814f05840b38e448117022c0d680a68153085434d40a78152029c08ec5e50b6502a62ff80a70b6606843dc860b0152022c3c3852b0a6e047438241a1814e002c88a93830c1616cc02c85bb0fb202a4259808b0ba214ac29a81b10a6e1424b7981a10b3e00bca778632834327a48e240a98116029c16b86cb0b6614643ec830d293a002c3c3852b0a6e06c492e832b01521ee426940a9a4ba4454a11892904b20a6425784be814f02a423e899b014d034e07480ed1975029e00580a908fa029c2da86cb0bfe5abc0699179296e1cf404587870e2e5782069c73d001602a4053903f0d961efcb579497091611f42da808b08221cf43df8787079a52dc34d40a78116174405480d3045619b4ad9873d0e32022c3c3811f0cc6002c30596b10f761354a44851722f20684053802b2ee1145e33695b30e7a1c643c387bb07fe2054af080590d3a18841fe864d0b0112fe7c88e951eca357471b422b801602a42f2873d0e32525c0428059230904c699d8e3681a7022c2e8808b0152182c38c873d0f0e1b2c26490990d5e5782054c08b035e022c2e8873d0152022c3c381310456002cb5886cb0a2e122c0d884bf01a5160654d8ac3155e562455044bf8d961d943b7873d0f0e0f348658c5d097e1fda28bc00b011604c4a4542ffab22145a08ec11d0b6104c63c3808b0e7a02a41158581102a1744295876500b2047c09892f481a71d94331811f01a60bfa40ac3cb0a564bd22d8c05902610bfe28495e12de627a216bc191011508ae39e80a90116002c0f287bf0d2a1a24a998603030617b411593a10a6a2ab481f832b0c4e0b5c2f481b10c9a22ec34f8ac285873c146c788151d0248bc77b419d833a0d0401a422b8016022c301948b0e7a02a43b2808b0f0e002c08f95330a5614d497a819104560c9c9239249297908ae04580a90e7a1e1c29581910b62078c0e68481020e016411540a9811606bc17f873d0116002c3c3885909165ac43dd82c3155a40fc2e888fd0e2e02a247ec787079a428245dc64d156a2b0cb548ab890b30b0c81f88bb129e22ec161903f155a16043dd82ff0e7a022c00587870bd61c543d0919f01521a340bf9179257647c427240a98ee602a40bf92bb09ca047c06942c381161744005858105fe2164045852b0e321cf43c3811f0e0a0f2c16148bb8362022a161c73d0e3216c48b587bb01a602a428481a109ca00ac9aa96f320ee0b0c85645818e7a002cb5842ff811606bc2c0808b0016079439e87bf274211e429a82fe8b031cf4005808b03ca1efc34486030b0217ac38a81b10f41160639e800b0f0e1c643b9852b0a6a160242cc08b10b2022c005873d0e3201644a480852309216681f8948902b3c3474083891ded1fde3569521215d1f9e7b28e9525aa3e123bcc21904a9175e416882f227a44cc97c896b1975022e2eb85b300165abcaeb808b0bd21f9a3acc1fd0fee25aa3abc48b2aa116be2d78fa88e4b03c469145d78bca022a2d7cf650c723e62213c6b5052e0b5a1bfc38b07123ed210ec715256d022e10e800b208e022c40a42ff8b6a1c5c8954245a08e17aa045c5db048a022c2f385ed084d0916045821d001612cc29a853900b2146417f81c5048a07b43924245801644549c1824485ff022c10e800b096614d429c817d0376074c0eb94f10a0214647d08d430a66)) (q (ReplayFast.packedGroup 6 0x10441e681fc882303c46f68e7119c2160ca7243cd905a206448781410822043c65f42c383860a2400787690a8e0b0c1ab854485870a24303800f0512070c0e0876f0ed216b4240854703e607c42a284b901f200748d680e118420a0422d8724851306c4007876505860a242d685a7079a17ac3c295f08997434caff43cd8f1257c2161c5a705121a4481285eb07f20fec0078769235a525c07c876f0382004c0e186530b0a132c35082c30bda298c43086110d76236453991d115050b0e2d390250bd61e7c4ef949701f203943b780130eca1d0424087bf0586509c31a42c38ed246b43b785470586105418284af07991a460078769038608822a2c52f1d623cc40518edc8a03225c226445b98de316c6288c8318d2456c4e444399c1e340c75f845b1d010d9e1b38f38879b3a540518ec68513070c00787690cda16b414481b10ede0704240801d093a13bc04780530026132a1b3ce6b1a8a1b5c76f428983861ab400787650916131431382890ace15ac270869112510a260e181c1001e1dbc3b482891c1e3c346818eeb2e7e10e47404289801e070c29781c10ede1da4491400f85120f341b385350a6e003c00292b1292e0214282847d238a559c3b186890d161a3490890730e0a15a49da43cd8bca0d9e144800f06ce11f490584f1096a12742de817302ae53fc4cd81b1079a132e1f28c4b0a0212ca1e6c4d509a21bc4b0b43b18a5e248a144c1c30762003cab28367038206f41448f308763070c1b381b1037a0886297822086cf003cbd1425b8a6a59da0c3c1871525003e0de800e8133243c4ca881e801f003c2d685a70e8216ac12d85610ace15ac04c8f3107620704798899b093a12d41b38f1d1a063ca47918d8f245a1c021b3cf31003a097c78e89651a06383c7828f291e4603bc91683670ff2058c78680b904fe5cfa1d8d497010a03e419281a10e2a0ec21b3c04f23bd02662d584cb1336096c2b5800f0382151c2a2949701ca03e41b3809883435f242f540998342026468f8f991f2a1b8c6d741a19a8e3fec7f986e31ba9026630a81a104e202641e6816119a639646b086e3a05e024c40580ca879b01743f6904b0fbe201444b80cb205e370a04cc05d1cba34ec6e4816101310d9e2b58567064a46b42b085a70e821c5c9f3877306c2254c45d8367079915162a284ca8daf25ac2c1d1331b71151625c84b52af1132e007825b0ad607040e18289999e398c0b0803b0a5e40047d082712a623fda12dc1b1001e07042d685a70b56151c12d8e811e62266c1448cf11d7237f4487881b103e44cc403889d09960f9419f84b509a23bec8178efc8997539424e949701f24be46c042899d7e340c07789651a06383c79d890f02b209c440d881f2aea3784899846b1e525394b028f2284b7003c2d582891336151c12d80e501da03c41f284f119c2339426884b5021e345ca2b8d1484b707042d582891336096a208c82d105e2064899933702810d5ea4b80f90c0e07c2144c22101e23e8212dc54704b633840518cea84b7096c2a380a302b607f44168819121e37da12dce71012a08ac3ac849d292e03e46a88d7484433cc42a38edd1d62028e0ad810f0191003e0de80a30ec21db43ce85ad0b4e16ac0e081c303625d84007964f0822052c2b0856b239e088484e8545051217ec2f5849d0a5e1d241ab825b09963c2478b83851de1132e3ae84ca8513014c20681e7020e0a2404744cb83fa0d5c41788332266132c6f08edb29ca3502265ced529ca34da208d761001e028c0e181b103821db43ce85a70a8e12442f5849d0a5e10447048ebb1cf633ec22dc45b121d124630490128823004c297841103f9116e89494e4882320b44178819226610444b58e6f121e37ca208cce719ba09460879138801f5d843c387610b5a1d047b697610c0a5d84051879d0b4e1d0400785830a1a17ac24596f4801f5d843ce87610146070c0d894e30abe473c007832f07fe16b42d383d914aa29ac52e894d0dc61a7c3ca83f510e624cc526825114ca404c52787392012298212dcf5908223bbc12d44118eba07f436b88311f824dac7dc40a3837a16ac4cd87610f3a169c0d880a32ec21e1c30290250d96538c2f584b9095a12d4277869b0dda132c1e3954900ae157c8e7841107fa116c2484411a6e6104247ed18b1529028e0d881c10eda1e742d685a70e8216acbb087870c1240943659665280a17ac82d84b9095a1a6c47e80a300a2079c2688583232a253c14b83fc93d312042d48721023a308486649e7a62237524f1c0e903fd09763849316833b497c12e419b83360672258c2770961272e0b194c286af1d241ab49c582d2486a1afc71306bd25fe024897e9383098499849bf82b24e8a0afc26f02bd26ee3909344936711dca0342378cda08da4d7c603193d1bb62498c7a8ab71bb42ad49a987d649f21e5c3cb2175269e017928a933b181c4ff499981da26724c8c70b2805263e2a59270931b1a6488b49538ece24a24a7c70306f64654116808e8b63023c91a8ad680fb3d042d8807d1f0924a62d695f09177181c0f781f10ac215ac0a583251175248e7318fc31ea65e24ba448fd8d9659a42b584ea9177014c0f3830986121c1242cc609244a2164344811c864b1a4434b84ea86130f14184832486fb0f9462b8c8318ee05741be48598c12439a40acf051a3e) (q (ReplayFast.packedGroup 6 0x7c481281872c7606820c3c14f29c6003c0f987cf03e2138c22e811d06220f6419382c90342127421e82bb11f9053e00781f3082207c418883d90b0a151c14485ed0ace15942b186050bf21f3c20b82f505861d5c2f585a7026a06c41b6814f030d0a2600781f303e20a242d285a70b5200143e991ad082e1b3c17a82f109c6139c86680570ad21a3434b813506c20f1429691c4851307cc0f8800f05121f3c3da831d22b20bd4a50431d83e207cc14487cf0f6a4604a1c85ea8513003c8d684170d9e0bd4a1c963b0bd507ce0d8800f084e038407b832b064e0b24142828304be197c30381f10512354c0de81f30ad6333c0e0850b06390a26007842701c203dc1958285064e4da432f92cd0852169c3e991ad051110a69ed85bc884f06c40f881bd0fed105e19383ef082d10460be911087cb401c90591050b790cfe53a8439067e1fd46af43d78dee1c8c1eb43cd8b5a16ac27f83230dee1c8cba843b18fce16f2161c2f705e21942009c1b10382070c00982c314ea07f419f882c874b40942f5437d8a1a5a5a18ecff71e621d74027897521f10bb634f90b32f99088634f90ec83e3003c23e937f0bd207c210bc2ed05ee1a6a0fcd007253e4b320f8c1f9001e07c4a7183d9042e17b41888585029e29aa10bc00f08fa4dfc0fc81f129c6041410b84d1063a0f64110431d8e8e4334a1297bc842f538c245800f07b2085c110c11d06220aec535421788ba1b1c27541f9801e11f40f894e30f9e085c9bf848b0c0e07dc26884d701c24b341938221063a16f20fbc1f703f10db675b8f3b13ce3b8218ed49b0df212320f8c00f08fa4dfc24e831d03e2022480392cd286e0b249b98c452642312218ec00f08fa4dfc24587cf0f0e1ed41b6832705da12e434d41f1842e07c4007847d235a4dfc2ef8105096243341ff831107b2161408e82bb11fa2a546058a8685771a7c85897cc83e306f4007847d26fe1794303847d0b7a08840d881f084431d04082847d00a2088210bc00f08fa4dfc24585670ad60aec3c286b107f60c9c10b903c85770aec2b0800f08fa4dfc24585672d2e0c74a7187cf02e6014c887827d0ada15ac0829045093a266c25c85e506d216f427f87070af200a4b5f87cf06220f6419380e3091a10f435b851711f90aee0de800f08fa4dfc245856b0ace474c19382bb05960c740b98053221e09f48228369293206c40f743698de618ba18ec56b0ace003c23e937f09160da4193831d06db1e1c8d687b509190c761b4832707de0c7420b436985ea40f21b0c3fd0646105a18ed1d305134324209422189a21bc427f414f8d3e1e5449a893711ee1f8c36a86110d762a2208ec6bb0d722a32007c1bd001d03761a98f40816f398c551902b1d6101f67c28e951c6e512c7c8400f8362003c05b97a2801f070c007807d0441003e00780b701ba0a2403e84810a6a141429b856d0ace55940a7831d023a1d8c3458705000a50a41fe414f8ace16a42828481219a28bc27180d9184101f6144800f000a4d1c0078481016e510414483610b52179427889710a0a170426486c708ba039404283090a6a14dc28c8547000a0df4839814f0026017430a82c300fa0da41b64361816e003c14485a90a6e03742b685672aca0d8418483251ed90d8629a86ad09de27a2144c00f016e53f40b9828886af2f944278bfe81bb070c06e433f845620647588141121e043c6fb42c39386383a06ec0dd016e003c161828729e90b0e240944108220d5c1104289801e120405b944129fa05fc2a383cd093a2c1c2a240dd801e120405b94410ada05ccab294fd04b6146416180dd1e0a3afc7948e0f1e1a340c791810d009e058c13780ef08c61fba06ec00f016e05cca7e851909025104144833f01ba0c2422c40dd816e003c2b6817329fa096c2b3853710b2052cab2856100a603740f7433f801e05cc2f294fc8513510428c82891d8e38dc19f868e85874d1c1b58361270e1a2c95a42898a32127440a40b7838602da10dcb9b2eae36fa05bc1b1001e1da405b828904360c247984289816e0a2416181c100a6003c3b787690b5a1d24240821b03ce0c241d2852f07620a04047960926a23f0c7ef8f77070a141a1d2c0b704360c2400787691f410c2607c949684370a24161814b0ad6159c2b08053001e1d943b481ef0e8246b406ec325061102de0078769093a037425980dd058615ac0e0800f0ede1da42d68481016d041e20e8463089902de1f2849d00a6041c25a80a7189602dc18c83150bad02de30a805d03fa43e441791330d22118c6e180b71a69041e083808f05020f9449140dd893a0a24161814b0382158400787650ede1da43a0874901ba3afc7828e0f1e1a340c6328095021a058c13780ef29ca1c143fc87f510e220941d289cb03120d1c77583b72979037600782890586079c0a5856b0382158402985ad0e821dbc3b487650902086c25c84ad096a03e400e84d70852038406e8c21050216c401a845b0546109c61a421b8ed21dbc053849d0eca120429795250e0a3e840fe882f106244cc10d8583097e1854348804f0fda118c7f746919dae539469d458384de3da210dcc210436582458b44bf8ed21dbc29784bf12450b0e0d882c2816f20b4417913d226602da208c49d079b004c2a383cd1e0a340c0778438879b0f3474a8d1f1d8e03b405143cd81e2) (ReplayFast.packedGroup 6 0x5bc9d54917850202a635680a891fb05fc2da48bb88e254ea439c60326ea2d8c3e947c38c16354c3e1472587e21c92438d10117d521862f990272d550aee18982ba90b32fac1238af2902b13ec2f7820290171c3459a47f78e521c2415547f58d0219e445747efa47225023f3d5b117b11ea62f8879f924246c4874443f8e2e19ac21f40dd81ba3e123b9c6010dad1d7658d8bc107322d22380c70115cd1d66552840715351d5e1898ae88e9f23dc1834725a53e508c8694701976a101c5a346f98c321b041ac46f38cc627ea378cb1f169a0e645ed463d8e6618f2371c7092da9137e38b84de8daf067c24d92508c7b1cd431e4699976e5cc45e74697969a2ee40c28bda8d230c4c575466f8e7e198cb0f41f78c3207da258c4b1050a57ca334c7230cdd114e36384530cd258ba345d725174919be0d087748c7b1ca45b4463b8d72195431e863b047e111c96b465f88062d3230ac48f17f1175e3c183330e2641022e9c7170ee102ee19980ba8b63188c58a42538d92094c32845498e1e1c4458d4381ac1a0e042a444fd8c3613f448945a9ab761b422d2c6c72b99168637e87748b0717b41ff85828b3f09dcad94583833e505494a45799fb23a8c2a78fda8ad31cec19a89128acb0fc49754563a11e24e4be6452781d6149a2a2cadd1f9514de132826f1ec914be06980e71b1d07ce0ac934103e65852296d7cd255629ba28bd51905a5142e13782711f5d13fe5e88b8507ba2c721d4c3a91785139e5238a6b07c2293226fd2e7215d021e0438f3089b7274c2c389da89af11dcae444cb812a025c65d42a18206414a055c2a10155132623d8c20897f04149c6402baa0a0b14015956c897316342c38c0089670e1c8b444ad949a29ac1ee8a548923153423285a088b744fc97c412d8d5e04b21e0c71106660f0222cc3512e2110f60ad81fc884f1c3c213443996ca1e92214cb5308062962213c7292e41105e13c8778882b17ccb4943d787ae2edc2c98bce882330bc59243e5963e46f458c43d78b1a161c5e043a9956a0f7c5c141a1875206821e9c29700690f3696691dc86e303a41b843c9963e0f8455c43c597ce2e241ee8b2085970b2c5f943b1969e02c45c4436d97e62d4c1cc8b2486d3293c4e88a5486c35d6c5c38b4d04862f6a1a2cc39173a090c5b9431daa56167a165d733177d0b262f884f727150b0e07f84bc858305e423c853d0b790a265c680b116a507be028805709c5006e007801b17c503f627b96ba80370a241f9801a816f1f1c8bc401b85920a2407e801b07de0b2a00dc28907de03f43e7828903de10242d687410b560644ace86f7003602da0f7c32701f902de05b81ee85130b049f982c901fa0b04165800f07ea0b0c1ec85a705122efa165d64f064d0b062d3800f177e0b2c2f0831d05820b2c00783f917b22c94389833fa7d22d4a18ec00f17190bd62018b528597169c0078bbf07b2003c5fa870f05822e34b868b528583003c5fb40fd858203f43a0800f280a299a160c0fd27e60b04164c00f14cd0b062d3800f177e0b0407e819309210b0eb278af317ea2e3459285df175e1a9403f8b52858303f400783d90513463c5c68bf517b21c3c27b91ad0ed22d4c95592b1066a24cc93a8bea83ef1dfc39891f7220107ce389919283430e9c04741358cc655f207ec5a701fa04d41f981a0826b03f42d381a10bc2003c53385a7001e2efc00783f907f62fdc4fc8b8d17b22f8c55f8b25175e13dc354828f06661c4c95f8485146204d44b68bea83e30f4c5f540fd8b4e003c1ec85e901fa177c5338bf5177e2fdc5f192ab125a402c84d818716da435457f41878e1e053e27b92b3143103f62ef800f14ce17a42d3800f17ea122c5df800f17b2003c3038bf701fa0ffc09a91d301c215ac0fb40fd97c617c407e4135971a101457940fda39624fc3d540f78be229fa06fd009126502862f886108027517c5f4400f8026179c009879d001e004c1fd83e50f0a1d0416087150b560c9c16f900707e607c42a385e901fa006c05b93f301be028436785ab0e8202dc271859f09ce015c22e869909fe10540429065061d037e0d887f6816f01441a240a18ace02da00dd0070202174cb784013801e053c00d85650ac602842d285a9000a004c02880f709be136c181800704fa04d417780df06460ff43c58187032a0f2410f852d0f51061e028891705460d0c29a87a8802702842d485a70b4a006c2b3814f29c61f3c00781f303e2151c00290ff0822004a050c1b1001e02840f9814f29c61f3c00d856509be136c07b813505de01440c383ef091a518464c4187801e401c1f285ab07ae13fa09ad2cd0cbe4da4193874f05960da424640a1803617e42b181f1026a06c405041358eae17aa050c01b0bf207cc0a794e30f9e159c007841103e2151c19382a9059207042f5849d067d006e0a7800f03e607c40c385a50b52001409a805101ee0c0c003827d00360284aa582ef06460ff40ca83c9043e0a24265401b801e16a42d28135060609f43a78051000a006c06f832307fa245c151942906860a2622b80348037006c1934135800a14142d3800f09c615a422e81350e42549433785350c65061e0d881f1029e538c3e7818705121b3c007902501ee01442f5848b09c215a41e683e52a4a4dca144c00f01ee01449669369065644741d841878362)))) (q (q (ReplayFast.packedGroup 6 0x347c076814521f20846782806d02b605a40b08e951f4a38dc48c81111d8e50bc4d085471f3216bc63787ff089d05166078f051a3e09fc7a0803d010a023404490611eca08441438fa904be3e446328daf028a3a540ed8ec718fe25e40b08e3718de1fe441d8c692ab131fe2338fa118f713447cc497981da3d9402690f8835705a4236860f27e9051612f8085011a0224830828704fe3d047b28211007a303c7828d1f1f2231946d780ed1f52056c1c581ab1f4a51f440f814516c6153c76381e31f4d06ae0ad8f911a3e03b41438fa9010a023404490611eca09fc12f81ab1c6e302c0fe41ab9e8200f40268c7712f23e5423590f70fd2207c41c8b632ab23b1c0d5864c98df347ca228c6983821932632c0ed1eca01347d4809305ce52a440288452762092c1c586370b5e3a540408fa518b705a4b734c0f837a0ee474a827f1e820214046808920c23d947c781b71c6e447c0dd864c90570ee474a810f0216303c76348299c6e118423e847708e23e947ca95c11f32059420e854d08924ce444c43b982de0ee40e88c5687733b446d781b71c6e05bc7c88c5b038e3b1c0868097037a3e3c1dc8189105220ac4088807217e3e1404b92f901a2019417396151eca0d1ca6b4c5b82de315e9e48fa098a32a4c5ef4c4f8ac20dca22dc0e908b6278a625c47f1841168e418839f0b4531261398de0987306b47634c35837a3e3a607c1a31c6d302e416882f1032203c487950926a5301e28c85b4980b03a4600cfa1003a36ba5ffc17f0ede53f25d0c1af1a3d2e7e2668f98973b13547d04b7582b6058474a91ef1c6d26360d78ec691e70a1c82c45338a66357a440c60f1f790f8e1a892e0842f0f8c440941081e70fbc0798299046223ca079c1950bca03ca0cac343032a479a079c0c307de0a644c688f321c209f435a878b16ea405c10b80f296eb030c1f7829911e6438413e86b50f164dcc0ca80f3931a4b34195813b020250640e2843b01e52db635e86550b523f823bcc6c7219a1a6c86287788abf1cd4b7c455d8abe14342ae801b0b4e1384346848b0f4217aa5b4c06903fd2d9e8288213210258ba5b2c3b926512d8e087838b027d2d86172976e9627367c1c48d74937f09dc58949818eda096a3dfc9bf121d16ae02991888af747a4b1644dfa9d21efc2d5857a87ef127421594e90942120c275898109c10f2e5dd83cb14c60fc65dd884f17ca1cf43e387150f0e17a41f886090c06411c355902907f20fec26f922722de11121f8cbbb109e5b345f243cb909e2f943e38c96845f0fc435982990e460cec725958b07ee0f2c117901c967f501420686fd07e656aa46dd6b3169d12e659f8bb10bce0d5c2f08ba7097217bc5d444b9974e179c1ab84b90e5a13d463588db0c212d165d38b3f175630bc5d74b3f8bce2e9259bc5e117512cd62c391a6965b0fcc1ae47518f8e4b122bfc7410e32141438241f98e821c543c5803521a6465422b81f92be215fa395c6c30ea102ee39580ba962f1cf43e396b096274d44a094b11af365602584c9bd14120f7c4b4445facba538c22f486990d22ba21e9c29b07a52c0eb958b92806700cc12c45a18b420de257fcaed2b122c7a32fc65f170d2bf65a68aed22062f5a34bc697170d2bee27b92d890d32bec571439390d20e4a57dcad9030a2bd2343c6190d0d2b96b9d8b4c95bb56a45a64ad78e2e198c357961e95a32d1cb9d8b8095970fd4b00493d88ba48a488d84e30d1a020c49e42bb8d7a0aea560c6632da52a8e3c286ab09bd1a2e3458b80953f1a843548ad08d171a2c5d84a998a0a595a54bd67f12052a5634f95868cd31d04334485590aa5c5a176c6bb05d91ec620e844c8db71b6cb6a44d38f0e1ec42694a9395da101c5a648e18c4608ec3b5837489332384a94402d805a00cc24c892a951b5d8c8f24a89986e153454443818e125b5449988b10efa1ae432a838121a12a2639586b92d9102ee30c865501751a463488ab68b431bdc2d04a8796ca4292258c08509612a16136866087830f741e04a838be646aa50fc5932ded26de1f88a1e8a5f02b429744d781ce26da255c4ab09ad156e370855a93531c8c4d4439d8e5e0e72540c6a124a526c60b489b094ff19ecb4143cfa8460f3a33dc67b27dd29d613797748a0f03c4283408b8dfa022a322c71d0c8913a623284e88da71a9c36945018a021f7a539c10508fa4472538c481288129be1ef932694af07ac9fd4a3b8d9e4f02518c07900e613c2516ca69241229724dfd2df137d28862ba942e943f4bac3db92e8943714dc7b44995949a29a41cc8a4e86ff3dc41bf8ea489cb09ec3bc44d9801e002a15fc4d90ca10ab615682bf09c924a64ca89288ea31ca497887509433099c6f04a1381d6506a506cbf30aae2dea4ffc9df2eb527f601d803f1cb114263a087150a1227ee00d8774929f253c58c49f1896e53a206ecbf916520e645ab407d80fa037471b49e9903a165a4f3c3870e96536a4b2cbe512ca2c824efc7292e31265617089948337066c8fa495d82ba25724edc00d17e5274656c8b3f15e925761c3895c939705241d542af855e08922d6c5ad0b56023a4e4c6632af1270e38895a8932b0b946cd497584f242024b2c399169d254e5c783991681253e5d88399168d253653d87d292730a6435982ad057e1a6a494cf5b1b45248e0428b609243) (q (ReplayFast.packedGroup 6 0x6d40dcd4b1101a44f426a92f91b5d06d62c285192b82161c2c884b529d2135423b8f991b5e111420d81aba74e4be2090ce37021a025407681450bda161403e8b7518ea31cca36943503fe46ec93b81210a3e146c41688310d523e6441288c108ca06240c5859d051e0ccc24285510cf64f7a0a2cfa70c1e01f453141219c6e043403e8b7501da46eca36849d0a3253a4ae0408d90462064462882d16d2167203ec1b51b5e3e84268807d1f4a06ac74a81b51b5e06e476381e31f4e153c0468f050c1e051468f80ed02423e620dcc1b51b5e3e840468f05028a347c076807d1f4a06ac74a815b021e13447cc9765290505167d081b51b5e051403e8fa503563a542a98c7a828b3e840da8daf028a207c44e8a3509a23e548178f98828b06ac74a808d1e0a243c12887ff1c6d01f67d0808d1e0a06ac74a81b51b5e01f400e817902fe38dc7c2810b028a3e44023881b1032203c416945b2e9606e47c741459c6e06d46d781e103da3b1c7d384d1036a36bc0d58e95011a3c1403e8c771f3215544878acf1042206c1a3835106a621248998f8f1e820514a13823d042a3d9429b820f071209342d78621293106e60e18d1e835706d46d7807d037238dc0b681ab1f4a3e840e581b51b5e07a47d3808d1e0a183c0dc8e3702da014403e80f9011e11842388f99039b15344d841cb811a3c140dc8e3701da06fc68f41b9836a36bc0f48fa7011a3c140dc81cb039a3e943078200839b0234782807d02e630120e5c1b9011a5d2478241b9811a3c140b08123036a36bc0f48fa703b63b1c4178831101e2304a58851903723e94ae0860f241212447cc94e9093a13048dd8d1e837306d46d7807d02e606aa0dac1b91d8e06b40dc8ec71c6e06d4416913d035e534468f41b9811a3c140dc8e9502b60dc20dcc1b9011a3c1403e8c7700a604440e5816902ce3e947c2853f2ad657d42b0818d06e61c1483685a706ca4eb20e5c08d096506e671b808d1e0a05841b841b5811a3c140749748828b0aa416794451a3d048623289b081a30e240ad92fc811b0ee474a808d1f4e07340eb81d91d8e36bc7c8809702423d941c580d1100a200c40e882728b238dc5b281b51f1d03460468fa703ae073476381d91f2204847b28daf05ce025c068412180aa01f4963812107723a540c68fa50aa63e642388fa0826313347d041219f4202347d381d91f22075c6d78145026201540904131826201f4963413187723a540468fa7039a3b1c08781311f4a165c40f889d03ae36bc04b804b00fa118423f847708e23e547cc803f083a1ec43ed86370b5e083c12c4145811a181c7d3413187723a540468fa703b23e440eb8daf00fa05f40c68fa1020604c2046c07d011a3e940be8145180106ae00e8fa0828b02347d283b91d2a01f40a285551f32015c23992c6828b02347d28145031b11f47d0414580fa4b1c1dc8e9500ae3e640a2881f121e4db20a2c807113a534481781ab1a3d04c664e808f1eca0c14173897a811b04c41dc8e95011a3b1c2a7810f0b2e207c403881b104e06ec68f897f224e53446d74131836e3e141dc8e950a9e0234763810f0b2e206c4078e37217e30d2046c3b91d2a07246d7808d00ce01bc098817502f638dc7c28a1b142a09cc5128f991f52084ca7b408d87723a542a7808d1f0a05ec098c1a303963e440e48daf07723a542a785850bda01f471b810b1f42040c414808f193a16ac090cf65060a0b9c4c3408d83963e441dc8e95070e257490481a3026101f603e83b9031901f60f28f91037238dc0468fa502423b1c0a2839504be0f8c7d381df1d2a01f4085828113ce3ea21f1c1211d8e023478281451f4a05ac12f80850c1e27ac1f181db1b5e03a4102883328d63e547d085bb896a4c221f1c08d1f4a3c1430781e5028a0e542dd8b4e83cb06e471b8145011a3e940b581211d8e072c0ee81e503c23c1474a8fa71b5e153c30780e9226e45ea0dcc121187106961a387be811b0484763808d1741063674a81211d8e05141ca81cb034606942dd8e3707c63e3a046c1211d8e0224046818d1d2a069c0d68f051c6e302cba5418d82423b1c0c689a11231048609081b9123104860908f05028a059c6d784b386e23c120dcc4d11f4104860a283b910563a540908daf03aa3e44259881b101e209c4bf8d1f037206cc7c790bf1c6d25fe7c883b91d2a02544bf4121828a06ec68f81b71c6e30d409090be92ff2d9461a49199f420234042891909e125e60d68e3692333e840a289791e0a0ee474a815d1232347c01c849d1f3212d47ca8463083a25fc763810f143a039c6d781d71f4e1554bd84a1d88c6013c12f8a1d21ee146440f948302823e942a38aac92ff05141dc8e9502ba0e5412f81c9039636bc2dd80e726fa25fa4bcc9191a3e00e424e8f99009e051412f816701da3e8425a8f9508c6266476381ad0f9638da48cc4bb1f4105167d08145011a266a3ffc1a91d8d08467d4846b03573e8451a8f94828b3e146078f0504fe3d0401e8085011a02248308f65009a0a1c7d48d1f028a08440d58fa703da36bc3ff8467173e3e823ffc0ed04be03543ef41ab9f0a303c7828d1f01da09fc7a0803d010a023404490611eca01341438fa904be06ac7d287ff08d6119c7d08f952a6e3e623ffc25f1f0a0a1c042808d011241847b2804d04fe3d0401e8c0f1e0a) (ReplayFast.packedGroup 6 0x27600289f880fb35840298d75068e04a440980551b3e018c6cb81891b6a0d8c0ac80191b1e0f6402b8dc900ee017494c86271baa099c23393fd2de2002202fccbb00e601dc02f834700fa0aa4158832d001101f66e180531aea32ec094880d1026225c3fd853300ae372420e846300a635d40c48db500aa367c03a8449089604fc6ea40638566447a02fcdc300a635d40ac810b0032363c0c48db500ae3724012807700f201f46cb823d0046146428e8dd129fe1dbcabe4023a9c204aa00cc0571b9201546cf80531aea009403b815b017200646cb823d0552027465d80d30046358402f8dc3083a018c1338263270a3754004849d0241018e02b8dc91b86118c0298d75031236d403a80792722146428e8dd1026255f42de405f80ae372402a8d9f00ba189c6ea826708ce40e424e805e804701dc012823d0552014c6ba815b0046018c2a08dc280c7015c6e48023031a146401c805d130a223444787e90ff2018c0da409d817200646cb8077004a08f402a8d9f01860b14004826301e2063c0298d7502b6015c6e4805d0076017c1688dc280bf015c6e480531aea009c03c8627088a375428c809c8033014c6ba80551b3e01d403b80191b8606e40df8d61223e0aa402f8dce837300646e180551b3e02e40298d7519760acc88f8d610a82008a00cc0551b3e098401e80531aea056c02b8dc900ba118c00c8cbb01a60acc3f4911f22663584a2281b5835a35ea00cc019031f06fc6b0401980aa367c0298d7500ea01cc03b8079223e0aa400c84bb1b9d02e602a8d9f00a635d403a807300ee01e405c8d61031e034c078875b001206d46cb911f055212ec00c41b5804212eca82418f868e014c6ba80b91ac204a440988910076056c0c48db500ae372402a8d9f143237540c78d970c4e370c0988984831f0d1c0298d75017235840948813107a0154a388d9e81730d1c0298d7502b606246da80571b9201546cf802700f20dbc09c8d97031e06fc65d82b32ef2449441d84630ff2370ca8380b8831f06fc069418d88c611946e1853d1ba1062602a80531626269209fc5470aa637443b794c08263146428e8bff1ba1048625f8dce80fb0acc1aa8228806701348ec400980663c141dc8e9502423e9400485531f3201f40988fa6801304fc71b80331e0a20ac1dc8e95121e2b3c40d81a72266203c41381bd03763b1c7c78d1f012a42fc5b280091f0a3e441ed912727fe36ba03ec13f1c6e04847d280331e0a0ee474a807d0a9e243c40d880f034e06f47638f8f217e3e141508fa0827f00cc0db8f04824300cc782807d02fa315a019c0331f4103260058a76806700cc76381ad1c6e04fc68f80ed00fa2dd40c48daf09aa13447d38f9902423a5408585550191048603e80331d8e0484a3c8fa4831304fc68f807d16ea0a720a2c51926c104fe4c68033828a14640908fa5027e05fc0dc81450a3204fc0c48e95021e012c0908fa502fe00cc0da807d16ea1dbc7d4821103ae23f42a38141103e1e9c7a0827f0f7a4c446d7418982423e9403e8c770316072a09fc033037e38dc0e18f85036a11647c74033828a14640908fa500fa347c019817923de3a540eb818f0b6900ce68f81211f4a062474a8033031a04847d281450a32063c47e40339f0a38dc68f807d16ea06d401c81891d2a05140198f95298a539421694a700960434408881d0fda5dec1cb813e8313051428c818302423e940fd8173039606240ebc121031a3e920e5c1211f4a05cc0dcc18d0b79062e0b987672be100ce68f81450a32060c0908fa503f601f423c80331d2a05cc8f7825b031316d400d81c4806704847d28479085606d40a2851900fa2dd401994410b6616f471b854702fe06241d18f84806704847d28479085606d40a2851900fa2dd40c78aad11fa4b2c7c28e37074606240c580d11eca5314a72849d088a422c019418b821e025440d88192266203c413882d29ca062c0ff85ef03e50626087809502824c8c567881b09ee1c4c89988270a4251140c4968d1159063e087807d16ea151c0c78140836b04840da8fa4828b04847d28145036b03b47d0871f1a3d05160a281bf00fa04847d281450a7247bc74a810f16ea347c0c781211f4a05140bc91391f42151cbca418f9032454a0a2c68f1c6d04860c781cb024207ec7d08145146a07120a2c18f1d8e072c71b814503721614ae081b4831f075c0e58e37031e04847c7858500fa3e141a88a690b4229320ebcfa1028a17440e58e370b0a075c0ec8e95267a1464ae084b52915076603e91ea83af01f42a391a31d2a13342a98f98839730e403e8a630b0a01f40df81d70e4604e40e58a5d145a161c3ba874114bd072e68f812100fa072c1b78e9505a61934087944514921fe42c389e883af06fc68f8145037204847c7807d16ea07f44179133288a0aa482384e6831f051403e8c77031e38dc0ec81e31d8e298c0eb8e9503cb150c4d641e3831e25e20ecc18f1c6e48240a281b900fa2dd47c281fd14ba25544a88a63106204e42cc87ed073e29320ebc10f031e38dc03e8b750b1a165c0df881922a6347a0e5c11123d1063e90481450372063c01d874900fa2dd4531858d0b32216c111933d068e097c1da8e94831f04847c7818f1f0906e60748b9d1b5d04860e18120836b06e40a241219a3e03b40d88ec7028a070471b81211f42))) (q (ReplayFast.packedGroup 6 0x1cf4b2880df0f06063c37086eb06660ce419a8ad9161e1af414880052daa24d4454884d10a623dc47f81b9168e0fdc36a924910d906e658789a50bbe48f45a68aa5090e12241ef89010fba0ad20c7c0df00fe08a434f860b0d96586c1ff873d2ca207b40dc871115aa063c2b1824c8373182c39e96510d96586c1ff81b90d3e07b411e82612b12063cb7142618d3e2bb456a952d140a452412e8935120a19fc149858111521794ba38ae715e25bf419b8fe52c4508f6305873d2ca21b2cb0d83ff03721a7c3c181ed15fe5b54499892d20760934ba2823c849b56240c78a9c847b2b645748ad515f62bc20dcc69f03da1b2c3c384950bb606e42a493c704ba0a2c94685808453037c03f869f0c161b2cb0d83ff0e7a59443c18787000a08a412e8261126a24cc47b823d151e1c0c1338ab50e1e0932133c5130bbe579a130c0052e12275455a8623249248f433595c9281253a49da425d851e0f7c2b183bc847b1cf4305965104c208f2126c895000a093493a825c84c3001434f86dd0e1e27545748ab517721af41488359247a2e9212ecb4915962a9211ec60b2daa24cc47b87870e7a5944365961b07fe08a434f8783047a49d4126c0052e8a2bc455e86bd2b95090639d8814847b22a4002869f154a08f45a383f7249108f64d2923c84530014391869f09e61b7c3828a8f2daa29bc19e8935125a40ec1148b4909ee2d32114c8e90dd21e0c1148ae917721af414885c511e108a627a84f7178e2ae4b458afd0ca6188a100c8652c7e314a03fc0df03da01fc10083350f862f9cbd28be507fe103c34f870915de5b8c00283c484232ba45b68bbc840301fc5a741f384022d4203fc0df0c161f0c3e9840f244a46b403f8b5715b22d540f98b5080ff1f4c8d6800b0c1648943e1840f00fe2bdc5fc8bd117de091c32a858d1ef243c4802407f8fa646b430587c3081e0ffc06f81ed0d3e489403f972d17da108c8a48005164501fe03f8bcf269e2baa03fc69f066a48941c08af500fe091c59381d90c46492432990f121221ff47bd85551ee507664ed83270011037e0f6860b01be1f4c91291ad17222d045c78b8b07022e1206fc7c3081e0ffc0f68b9115c6037c55781d9057600148a641d98d3e2b8c5a08b832e8a4eec5c581cb926a214cb0e40df83da1f0c20786cb03962e04ba381ed17161b2c35a878709161a6c14b829b0c16416c0f689bd0e7a037c21f87172492068411d843b006a48d4089837a81bf07b45a087390c322e4458a85df0bca0cc400f8b8701be2e0a0e5c1ed04221f0c2078ae30d7a2e4434f8b410c161b2c1148b8b048e090436881d90ca610ac9ed862304622c543888331003e072c49a8ca3115254d45c341cb97161ce430c89bd170a08f43cb81cb16ee2e1a120c907120a239c3f09103003e194c2d8423d9716111c848863f2b760762114c6cb2e8d088e39e92b100161dda10ac739048e4eda108c1ed1711083e1ee8a3e84031ae432a85a90c7507ce32a86bd0d3e1c2486896d504ba30dc02682e1048224cc18b858d0b32562445889ab13ae58320f6c40d0f85078e58e8b4b07322f3a0cec7d929e900b643981e3135e151c5048b9117862fd457b802d0b0e002c30a8b572e8a2fbc30c824703da579c193919b1ebe0ba41ec819c83db21cc0da8b2917222f0c57b8b5714661cec2eb41e389e65c2a0ebc7132bf106d61e281b503722fd40eb975509fe176c6178bc283af12540dc85ff0d9628249878789095a064c547802d0a2a0f4c94641cb892a064c300892a8373063c1ee8b8d0396063c1ee81b92ea61a7c98785ff0d96176c5c191fd126a24cc45488f711620f141fb81d7026a07665c583370ca655f20ebc7d3171e48949698b8a8397177c9a441b9831e0f745c6818f0e220f1401b84ff036b06e4812418f831a2c7c0da8b290a922c540c7839b164a12b454783c50a1a00dc58e418f831e063458f878913264c3c2ff84950d964a3414d892b0373064c256418f831a2c7c3c4930f052e063a0dac18d0785063e24a86cb25190636256818d078a2c54594818f163a141430381b52c9e46b4a718b0f15aa0ffc19a82910bca4d243528b25129a1f4c069813d2dda2c8c12387390df20e4a0dacb2907362c3c201913b0b35063659483c5162a152458d818d07364fa4587418d96362ca41e281b5235a2c742f78587031906d65948549078a2c6c59296d5125a437434f85bf0efa2c543e981b926920f942429085163a12b41dd964f281e06d20dcc7d31652152458d8b252daa24cc3c384f70efa2c549879373161e0cd493a81b5ae8a2c8a0c7cb290a8e063a0c6ca8b0c222c6446c91cb0319063e5928b1d261e176c2f28b1f26920f144ac8b27237a233445488f72a6a10ac35791c50cc6194c19b8b22831b179458d41899636179c59441778be223344a1849f0b8d04fea5785288263267486692b1067a4812090d1cd0ada4982069c5a7001502fe36690ef0816215a05cd2490c4611ec3b493dc815702fc05540438d4a010a03ec1172499017e08881512ad6313a00cc0191b7606f402f8cbb003236ec0c48db500a635d403a80771b1e14bc0ad81fd105e0eac0bb880f068e04a46b0405f8032070c6dd40198032363c0dd805e80c7466c004405f8032363c0db8cbb031236d402a8d9f00a635d403a8d6100c6365c02f807d27c9) (q (ReplayFast.packedGroup 6 0x232209ec733246d037e508824d01bd00de7b583891f61009e09e803714121aac013403793da083450889f903de085401b89e483df1c3c38889d5000a264a01bc9ed041a28444fc803713ba17e40f7421580aa17c493d82ab13ba1cc486689f2841b04f412481ef0c0a085403a80730c16083210ac00b042a021c126c60b12ad09260f7860b12bd0856531860b03dd009e2f3802683e70a3437c4027ad6a009401390470e3a0fec2f495ac827b04f43c687cf12ae04f43c68044827b04f450485e9260a179c3a4807500e601dc03c8249004e11148e1413d827a27e44f681ef03e6085211ec9032df9085650885e903de17b4039805700aa014403b86bb042a0cb451d86291b523d744e696fd1206402cb5591012e2e0b9c4c590cd130d08561fd85e1139a1aec4f2848502ee1a8402b8051115223dc25296fd015a0c44156420b915e05da0f9c7c70c16258209ec7cf027a258a0f6c9e113b904c639f830a81b34ac424090cd04f61d1c3639629026217040b9808f03da138cacb80d9145d07b609885c102e64ac4b2094fd0e8e1b1cb148481219a09ec04784ef003a4ed419287210926125c09087052752080401a8341133904c69588481219a09ec3a386c72c5255c428281ed29fa023c3dd876f0a0a04c4277801d187614242f541ed8a0a144437a92b1219a1d1c363962903c2138494494090d1a434c109863483c31bfc37a90cd0d8e2c1c24586ad09d61a6c17e877882631bd42ae40c5864e5d34004400d808a182cb66800d018a2cfc16540c58bce011205cc0ff01890036022800d0172182cb6686cb0f0e04c498685e703c21e5caa482c30ab1078622e94e908e904c63058045001a46b406f94e301725b343cd87990bce04c410581d503a207b410a4131801a46b402287990262473c2f3879b0f3a182c06f86cb29c602e4b66878703e6482ca4b87b9063a07840e28a71238507ce2f381f3042b58d4aa941f38a1e14442f381490ae207743cb81c50cce04ea098c0450bce00348d687990f36593c36583290172182cb6687870e0604c40f995b52cad07ce90594970f7219120f6d2692551003630581ed008a597405c840f064e103400596cd0bc200320f6c0b90d9607b420780e103e6441c80c41f381c2103c30596b92ab6095a0f6c045064e002c05c860b2d9a178459f800d8bce0f2c434869707ae1a64981800d0d220c4c29887e6818f01fc022964f0c16599c3a1840f0d96031c017c0e125420a5435983fb06420c3c828825905b600bc0d78996818f182c5a98045018e01fcb2796670e7a1d0c393840f16aa17840f68aa9155625642f48aa683db1a8c0f940c7808a02ee2f383ca80ff2d4c5a78045017602e430596cd0d962d5456c8b47161e1c3435e85e1169a12144ac8b4b29c60ca41ff8b410e3a22bc43e88b327a62a942f38b490b2613dc03f85212d1610ac09640bb96a602e4022860b2d9a00141fc965b0bc20fc43918b55168e2d245a689590d422d2c51b8b512d1643349588233067a4bdc87d40b98bd2011203fc78316a22d3427b80ba808b00b45a9813d03da182c063964f008a00b403f82cb29c60ffc57986cb21ce1d145c68bbf144e0cd42e78b2501722afa107c9270f2501fe022802d03da0b2c365860b027a07b406394e307fe1d14022802d0f0e037c03f8b8d177e5b6455f413d805a2fd2063c0450f86103c063860b244a5d143e940c78f86103c1ff8045005a07b45c68b53177e2fd45e68af317d61e0c19a870f09ea314c5138a6f0ca62c943118abe808b011406396412e0d031e3058045244a00b411e8bf503da2e343658bcd018e1c245f9974708862f8c55f8baf07be2c042ed8bd8818f2e345a98af308020cd45fa87d32e8e110c10a404583da00b45c68b53047a2bcc200833517ea182c5f580c72d5e46b45f98bcd0e12083c0228653236e04f410acac9157e0f7cb714045866a1e0c629913509f6060c0228bd8841f2d4c592836d041d04f64fc854a818f00b45a98beb0e7208f442c81ed171a2bcc2008291066a2fd44fc860b0f861f4c5f1813d179a031c89183dd07be2c942a58abe818f2d4c10a84470d821004148860b0aaa154c12680c703c20bac022885117b2307c127c5e5175d09366128c29175e2a2c5ec42158e721b042008291066a18fc47288eb10f21f843f2886b11e2488c1759097071a03ac137831f10ba4be209ec6c1129a25cc09e8447042908f63059375081e354a114c4b10655080639192350e09063eb4590cd08ba114c1278c9d029245fa06fc05100ae07bc6128a3080ff122c82d8229251900b60c780df16ae0cd403f8be70c161b2cb0d83ff0e7a59443c18787005a122c82d85df0d5a1a6c5ee823d00162f4427d85ef0402466c12642018e2e2bdc5ab8a090bca48f4ba38bc316522fbc3898200849b0c9c7d18587178600148db8917204508f657b829116ae28243c1964117de218c1238229064e2b0c8cd86a32c3a23ec7b088510b8645b2114c23705360a5c2d69030805b063c06f860b00fe1cf4b288af705221af45ab8be70d96586c1ff878317661a840168bdd090a08a45e8964117de186412388fb281e0ebc18988a310a2588426b82ea84531a8457b86bd0bde46f454088cd23361be4ba38bee805b182c2ed8ca3032600b45e841b9a7e24ac20c7c69f0c161b2c03f961b07fe) (ReplayFast.packedGroup 6 0x5e944ac8a51005e01fa104c3290d425e9451b85e1041206140638a4e84132e2c5c392090f0213dc58a86052562036432983ad1682254c63e891c828f17a41fd8323164e2ec41fd8323171e1c4c1998783026a1a842f085e90bce0fec19197a50d662f6c27b84850e3a051c57a86bd05220c2c46691bd14d22f3c03f87450d0e2fb4b0f96912d1657a4096414787f60c8c0178a68823b0a5416a931d063e4142089c3fb043a1c542f4929f069e04d435084850d660c8c2f3878525460c4408991c3085653a42509219114622ac86e890d20865bf42f684e301c20472089c3110b7e194c33587690eaa2cbc1508113120a082486190430bda051c53b434f8bce0fec35984ab238612fc25492a284170fec359821d213e0b6c3b581bf069d047e13686d8805f103cb2786cd2cba182c01741138226047c0e241b9871a17841ac836d06fe0fec35985e9026a179c0dc8485168a2e945d58b1909ee17c4389833303ee296c0c78bac837306e45d28ae7175613dc202838083731aec90086a104160e4cb9d87350806250cb3188f715de2f240dc8291072f40445f0420b8d76082c5dd43938d76082c5a7438d8bc20d641b6837f07f61acc2f481350d76179c1c68397168e0e4c0bb8b4e872f1aecb9d840312860e4c5d28bab0f5a2c621c9c8f711521a8425286d5015a0c44951438d89064a7a1c0c5f1211a27d21bfc5e917520dfc1fd86b3026a1aec5728943115223dc9ea96fd0ca60c4495180ad094610acabe437f8bd22ea42f38bb9026a2f546178bc7026a2b6c2f38bb907f61acc35d877f05522c7c576871306660dfc5eb86190e62433c4a18941127e22a447b891310f24f54b7e84f921d6194c18b957908564c7c251437f831e29821b6c5e1170e179c5c1835906da0dfc2f481350d7659045c58731217a2e021bfc5e9026a1aec5a29043061623320c7c607031d0db62f88b8886b30d642f081350d76179cbd28bdb06da0dee242820a86db17a45d8435d87f60d721acc3fb0a050d562f48b80826b04d45f14351850e0e4202ac0551e110d262f08bde867b17a45da43398bd22e92194c5e90d150b2e5a48b8301622f02117cb45176904d611781350bce0fec1919655059504d62f38bbf25b60ce42f4833d0a8e04d45a18328867b17a496d83fb06ba0ce42f38bf7175e2f348218741119e25148808ad717d504d696d84f7067217a41fd85470652410c465813517e61cb46354135843a161c359833d164a410c46585870f021c4c8c992e50856048c09a957917d61da43b5834903ad0cf647092490246148a19cc5e111a22fda196c2b30139063e86692b104ce063c9a884e501820b6a195ca29186217bc6154329968a3042117d2db254e0ca45f9822f2e650ca611792a707f60c8c2f48baf17ee10a495f422fa54e08bc5f987510bd20ca40c18baf2baa233c4a28bf70bd2179c2f89101063e2faa194c22f17e617a43a892a72b1615941ff8b53065230443d68b3086534afc548422f87f61acc3a4822f030615949cf92e90fa20c963da829a845f4a9c19287490fa208bc0798b530e5e0db45d78b3b23c65752192c3fb208d0c8e3e3821c864305bc9e4431f8e7e2b5a18ec723067601dcad1430b890a22ba11cc66d0472555a106c29504190c1660696fc81b3117406c42fd82e609fa175c4190ac90ba619a83bc840322cc49289c68033006410040f3803203ca117c019045d0b4600c83d283f300640fc42cf803229ca161c0190cd10aee00c9292856b006443a419b8032066a159c0190b590ab600c86d6855700643b942a780321c92152c0192da1068600c81a085430064191429d80322e5a14dc01927850a4e00c97a684ff00648874267803225b2130c019142d096600c89a284af0064bcf424d80324b1a124c0190549091e00c8666848700644d4421580321c6a106c019131d07be00c923c83db0064822413d80324542098c0190935037e00c9232813b0064818408f803247e203cc019232901de00c919680eb006489840738032434a02cc01921ad00d600c803480af0064047405591023efa029c8c72379014635d8058804f17ccb558870804b17c45b54019803207b40134021a06e1e9200cca09004e006406f807300f227b44c9871109e227e410a85df13c9006604e80210032037c02a805107fe2e6c367830e8033006435b8021013a037c50489bd134a1b4c39a8969214a250c47b8025062243cc4fc402587ea4f3200cc09d01be26944de82431402015c01289f30f461f3c00c89a500aa104c93389828033014400c82df004e01cc03c82a923da13c40618c4526e500864d2809d01be1e8c010829508262e6c34a80551306014c02b89f3048e1f3c7b8405780ae015493f405380ea015402980770f9a0ecc1bf40218042269404e80df004b2c244b489bd10fe27ca010c021004a027415380df026226944de82431401027609e80df0676479c8f0829f013a176c50489691306275435393bb125a402c86a89a4813b015c09e91e100a255242f6927307fe0a7c06f8a09130627943619653013a275209ec13d0bda060c06f8957032606444de89e5041a233c4a281ee841b242c30389dc83df444c4d2413d834e255c0c889bd2b6e064c0c18027027a07b62f48a30827b037c4f283ff03de28e44da9217048604f451181ed148507be4f687ab0be2))))) (q (q (q (ReplayFast.packedGroup 6 0x18ac4d3429180c2316412f816f046a31c430e861903a2073c6428c4701d60b94a338805108a226c1258c6d04f2132463c815d19210a16a858c92847709ac10093332a8d08d664584b523a90876082817305fa07b4003825f04fa3244636821d18cd08c6141820c8453151c082805b02da0a940f68057000e31e4648825f04fa31b4633821d191a1d2c236849902b9089e056950e843b00f430c806b01ea5ed444f421782e2458c0e24211a0fe14648d2420d88ee04141c8420b88d2055a100c61d06a6089a0aec6190e9609cc236866082af186c28e843281f71f5c04a81bb188103d62b58c89009e016c03584672a2101f60788c8b18e201b613b827e80d7186c30c85470ad63224233844c80cb186c219843508c21274a9d8c8a80b7016c630815b18aa0584626811102ce31e40b48c8d00da055c61f861b0c3250bc02f89a10a8e146429e8c892926321a02dc05b00c231540ac81a3189901860e3807c80b70194036861b18b2016c63c816b02c605746468c4d18aa47bca1781cf0a8e15ac62381ab1911016e62c81b7189a056462a8165191a0434032806100b630fc30e861b00d61c8c09081cf188e025c3eb880325f101ae62c81b7189a056462a8165191a0434030805b00d6055c30e861b041a310407d820b11da21043ea8097188e073c07a820118d9082e9a38c9100da01ac30c820a841b31640db8c4d02ca32349a38c91021a018402d806d00d6187430d8619012a1f5c477820b85ba1982104c61d068e0dbc1138c668403187430c824b05be038c0148fac81eb073c07a8279274a419c95d92e3286225d49f0412d8e2e04b20fcc93512861b6c8744131833e04c20f0d0a50b061e9208ec6ad023906e636590ca832b00bc5624127824e1654292418f8f9e03120c4c607205a2f4a0c2c5e7177e00bc0c2800d14b906165dc8bc517760ce409bc6bb06f504d619380090eae2ad208ec48b248103de08980f71859044e2f88a6280ab015400640d78e221c24593800517e503062d98a82817b1b143c387470c0a117406c8a2f2236078449e402f8d660fec01780bd037e030414a80d6818300bc11d802f017a1e141fd86b32d6a04dc0df82d3023a044c060411d8dfa1bec9e794172ba1044e14b95da818300bc35980bd026606fc09b807f0bd2179c1fd87850182044c34a87230c4608ec92495a50cd60b4ca7491d506060ad2089c02f0d6602f40df83fb01af08ec16d40c181820b4406f40c18d8e508205ec6b3005e5ad41fd88e1005e0154377407f80aa1acc01796b507f608d403f8375074e1f4203fc02f046a0fec0df82d3050a188a02ac6b307f600bc191805500fe1c8c311823b2b4a0a14169407f805e08ec01781bf00aa0fec1918375151a188a02ac6c5005e1e1410686c50e860fec19186b3005e17a42f3878500aa01fc32894e9249101fe03f837706ea26fc38181bf0a2d01feaa7841705a9015611d802f8d6600bc03f805507f60a640ca80bd136e06bc16d83cf0d8a41a43a1840b26a20afa05ec6b3005e01fc02a86c50e8617842f383fb0f0a438c91287c50f3202f449c81af273e0a6a05ec299032a08a496680c1020204ec16d81c526a2134c86682fe80ab00bc03f83fb06460eb42f397a52caa03cc14c8195076e0aa43c280bd23ae48fc1ea81a7035e06b449c9369259a4dfc0a685bd00aa29147318eb11f86085c7eb40bd805e01fc0ca83fb0d661bdc38183410f4202f42698197006a0a9c01783fb0f0a06bc49c81a70d661e8403f85e7064603cc1d697a52caa4da4966937f0ec616f421090690f66015205ec6b307f601fc01787a1064a159202ac99500a901fe08e8113005e06bc97487d100fe08dc849407f805e04740d7856507fe04d497487d1017a0fec9cf91e70dfa1bdc08982eb018202b403f86bb01e6179c85c8185168a1a8411b8ad7150e250c45484a3085653bc32980d6830b4e7c37e823706590476089807f005e03cc14c81950bc204d42f383fb0d661e1449c82db06224da4966827d0276015c08081c5030606440cb835d0e2a087411895f10cca0f3418f86fd030a2d14350811c830b1c5413e83110d7607e43b494ef09be17b40c28943127e23dc86181892dfa2ea20c4d29d0b9612145d241858d761e94880873516a1047635d8a77207e10e4b1689430ca61d3a089c02f032a0fec089939f00e64a7a089c02f2b4e01fc0ca85e10bce060c15383ff14c6298490b8a5c80ff00bc0798bb506921e040178135165a03cc2f3807f0cca0cbc37e8ad716562f145ac8bf109ee1c4c30c86b90e720c2c3f9407f805e569c536402f837200bc1a4802f0372179c5e2802f037201fc2f48b9316562fec1fd8bb506661c4c2f386b3030a2be414a929f069e124c24b820b046200d4089956f023a29b20c2c3fb17d204d45da84850d4213dc3c086b30d7a0a4418588cd237a29b45e9818f17e2051e3438b5880ff00bc0dc9726805f179c1fd8323005e2f0401785e10bd21e340c481350bce0fec19197a5174a2ee44ac8bb70d6601fcb278a5c80ff1c745d28959176e1d143508ae90d7a0c2c4928a5d018e0844b679606805f17842f383fb06465e9409a8147065208240178b8712b22e12017c6b307f6179c09a8323028e082419497a50bc21e0c0c2802f163e2f1c199871d0e5a13d460b87f5040100be2f383fb0646) (q (ReplayFast.packedGroup 6 0x32240be810318960aec024ca2b005331b463c89c118cd007644388170002315400e935318990076445803f002f000462a804b0c3a186c0d981a31882316404a810f0fa900060008c4d036e0072000c01d00c231640b78001190e00fc30e861b021a00a40e78c470092025c3ea888b04163234032851900fe0004643861b007e00740308c59021a00a40e78c470092187404b87d51116082c6468017114218642a3856b020e3222014c01d00c231640868001190e016c30c92e30a8e00a444c8107191215ac646851d26ee082a014c01d00c231640868001190e00fc30e861b111a082c646856b1912013c07d401d8002321c01f861d0c3631840268029189a007464781e903be311c62c804901d2025c08687d50a550076035801d18c230fc3078c8b191a324c23e81731b0654e2035c029189a00740268c610002321c30d86190a8e052c0a4806b191e183c6458c8d19262684644804f08c61ec444c8897111a10c4219849d0a32514c3dd8c71192209c49d7406b805231340268001190e016c2b381df0ae6323462c8c890a3a04340114029809a31840008c87187e186c30c8111285e151c0148c8f0ace07a40f581df144215bc2b98c8d188e321462c8c8908d203a404b87b11132222444688050866519c96e94a90a320b7c6388c6d20fe0dcc4df4029a85e151c0b68111003a31840008c87007e016c61f86190c1e322c6468c9308fa2684ab585610a7232241b9907f0f7606fc02784630f6231e4a8c8c41112e08740af80ed0fbd00760148c59003a3134a1780810a8e01ac644401d809a00a462c81db188e0004643801d191a11a4630805b02ae223441789e280530004643801d191a11a46308029189a14740ab9371296100a60008c87003a3234234805b0c3250bc2a38081191200a43d84081a85e318404080f118e2322c2388228810350bc2b885770a8e0004643801d191a11a4630805b187e187410883470e465464a198c6706ca31e41358835040900760b9801d12ce3164630942f189a05440848031009a0004643805b01023224239845b188e079c0708c8507a2117c10d408180b6008c28c807faf2a322a00ec17318c20004643803f187e186c30c85470ac215b42b58c89009e118c3d88899113e225c44688d5105a10c4219851900d63164649801d0f7631344278c9120fe2a14a8c8c6680d7000464384630c321ec4444804d18c2016c0ed9145188d007624e805b0c3a186c0c1810d0fae278c0ff80af188e322c620801d261a01fc1d2404d98c2298c8f78c4d0002321c30c804d191a11a4307851d02ae323c4458887112e205ca58958318b2042486d84550a8e1ec4644404da3de31346458001190e016c61f817308fa3eb4930856b021232240118c930a32542c2de40018002322a014c897117a1672000c23518e230fc23b8001191a00a4630912d00c2097c62c804d03a2073c6428c4705ca03ac04b80cd100a222441d8845010a31b413c827504f631e46338c91040201aca178c4c809b11dc7d68121006214ec99f4029800232340b98477187e00a40a882852a7100a6014823518e203c40008c8d02e618642b68c930a6a260412d87bb0ec23244285920f13de03d2014c001191a05cc23b8c3f134215ac040811b02324d8a000c477046a31c402d829118c203c4014804d000247bc626808902e231e4137815d02a6322426689f1191e1464307823b2956319c23686271921054e13780f1009e11940a990f7125e151c409858702aa0424ac1415d846a31c423b829100520134000808902e231e41378c6101e2016c0ae8c47044e322402781530a9a1354647422782ba08662688c4682bb310411a8c7108ee0a44014804d000202240b88c7904de31848f780f100b6012411381550a8e054c64484cd191e183c53141538c3618642328500811347bc02b916301fe0712026c03b00723134620816d01fe015a000c001192211b411a8c7104e20a4463080f102ba32242668c8f0c1e016c2688c4700924fd2000c29118c208d46388c3f009a000463680891912054c0ae826901c5057602780f100b6186c30c90f70fbe20cc44b844d0a8e50bcba48c4c82a700f4071c62718cd0226267861f011100061318000809b08d4638829118c203c402d8c3f00de119464484cd099e187c647860f011231b40268084811353dc10c84c70d35021630e861902a500a611a8c7105223184078805b0c3a1864042808904be00a40718c91189631b4000846519121334647860f040a20b4420815384960b841718c8503ce311a071c25f01e2016c236800118da09e463c815d1136529a000c0f100b6187430c8001188e07a40f38c8f190a183c170824b009b211c1024001809a187430c82e30496210442287df100a0004066402984be0224042829118c211dc11a8c710c3a186c8b1814d02a647bc62c8029021204642a38c4d01c600ec63c829320c23244636846d009a0a549d78c47012e1f52148c477046a31c402d861d0c3605bc89680610206097c62c829125c649348f785470052042408c8c4d0076038c63c829320c23244636846d009a0a5462380eb012e420a14ac61d09a228f464440e3989a00a412f8619052a32441408c4b18ce31b41a9883705be0b8c0718c46852b31340148547187e186c30c846d02ba23b44778897107211341008c8918ce) (ReplayFast.packedGroup 6 0x5dbc41782df05c644cc7b580b326a2193203ac4650c1e3f442668fda80df06ec035800909a23f4426a8fdb1e2a03c41848fd90c1e11940e6406ba61a32540354069992a03c40748fd71f1e36ec034930d00d70af4166949880d312ec7eb406782463ec40b38c95068e45dc0338fcb008e2064416843d022a039407880e91a5a3f5c7c78dbb058a026c17c82ef0979019e16f816700ce3dac1c4826526f220c421e80f101d23e3cbc28dba80cf0b7ca1382f1055229d400440659e2a3ec40b3803b0fda20c40b9843d1d45016e7d882730c4e3f7202cc1d503923f2c767838b16c658944c4404d836e393a024c625085609f464a810104c23f640268e4f2cf201247d8817b11e63f4445393a91d46154c0d283aa809b05d40f68fd6809309847ec816b08d204242158e4f2cf23f5c024849d097d01269bb843680531074231842e803b09f403a401788fa457a000c61b0c3a000462a8029189a042c00e804b002e3234040859710361f5c645861909d232242688c4700b2025c0378c40802f322c0248c47002e32240008c550052313430d861909aa323c2aa84511142208c4874049800231540148c4d021600740258049009a310200bc017190e54dc6454059800231540148c4d02160074645804b09a2311c026c0e7012601aa024cc8b002e28d46434029802e321c64584770c3a01340bc853d00ca00a462084b701fe01fc4d9805718ce00c4a5295bf0552188c112933500b100a600b8c87009a14f40bc8c8b08ee000462a805b00ce012463882cf020a07b413f800704fa00a463c8c9118da319c421884908ce0e2441c8821191251c4ac283470a8e04ec08481428093019c00b8c87009a322c0248c9108ce54dc644404980ca01340bc8017190e322c23b861d00d22024024805700b20a044218c6710720aba034c06700d2019400b8c87009a322c23b800118aa212402c810318c201f4416843c8093322c07c804880fb322c00b8c8708ee0194026884900b203e46238093107e14f400e800118aa012c30e861b227a1f54ac0810905be0b8cadf8c6d041243ea033c065009a007400b8c871916000462a804b00b6186c30c8085112e21040148c7101de1fac46a807d1922019c644844d0a8e4b2a03ec065002e321c026853d02f2322c30c807c805301340bc8017190e322c23b800118aa1864167810504fe001c13e8028810b0194026801d002e321c0008c550096016c30c88ed0fbe03b40778c6118e209841608c910e921982032c017190e01340bc8c8b04be09fc638827104d2038c648404d9916005c643800118aa323404094691912119402681b711423184411825100c90206645800118aa153c2a98c8f099a322203fc0ff08ee05e429e916100ad007601d8039003a3132035c61d0c362cca026c61b0c32154c22640179916005c0268c8d041631340db8c61000231540d68c59021e18642748c8909a213346238c8f0a9e4c42026c0170c36322c23e807f18c20134218849d2a750136645847d00fe31840be810300ae097c0358c4d08d6118c0268c911912210c15d8a2b107231e41008c6680ff01ac6268c8b08fa000462a807f18f205fcab9876d192501fe30d80170102310403f849d0862118c6448c8b00d631340008c550216021203fc0ed1916000462a806b189a042c01f807f08c63224042c4d1188e4c1c6dc40818e3e322a03fc00118aa012c02d842528a631c2037c1af18b101ae00b803f0c3605e40358c9108d610cc28c81b718c201bc63c8c8b00023154025805b0c320b3c638827101e201c447a807d8cc21d24a28406f836e318430d801700d632442358431093a00fc03e8c7128a6322a035c179002e00fc30d848100d610c424e8c8b03da31c40378c7900fa54ec630407d84de000462a80f12a2901be645876f2f2501ae037846319163224033c21902f207b46388481000231540338257184231e42938c6c80cf187430c80ff1882019c63682e31622092a033c64712e21da464940598002315430e861902f2095c6108c792a2e31b200bc01708c632246458461111644f44cd84d118820126a688c46802f005c630888b1032000462a8049191a0164626817900ce03c403e806b18e2322c6368c59059e034463c406780b2313401f8887009232340008c550096016c038825f00ce31c4137827104d231e46488c670ede0dbc844406780023154025805b110e00fc038825f0092323402c8c4d02f209fc6454059807e221c0248c8d111620640008c550096016c30e861b02161f54048890f0a8e019c038805918e201fc63c82cf191501fe0008c5504d609940238c6718da53ec6424067802e31844438817112620fc0008c5500ce03c40768c711882322c167812918f20d1c10084bb0056319a02ccc3f04de098c138826918f231b46488c67268e084c31285b9114e0d8c02c87048093005c6308887102e000462a8049189a042c28e958280d703b40d48c40809300fc445801718c20124032c1ad18b1012640c800118aa012c30e861b04a2043c4e285530faa323c644809709ba311a00ec1bf1881005e445803f003a0124646851d002e3132024cc8b02fa224c424804d003a1464445889711aa000462a8619020611f402b85bd22be097c3a485470cc2041c6488c8905763084024404d8002315430c846908d6118c6468c8b1922))) (q (ReplayFast.packedGroup 6 0x4600185791fb23c540018ea302b6023412881ad1d9d000e001942f007e393c00a8f1500623f640b48023002201246dd89e3100251b2024c0151e2a00440118e4f007e5eb47678003022e076c0aa403f802a00f602d8f148063008c0088003002a3c54a1788dd1c9e5ebc7674023802a3c540118fdb0c1e3f647eb847d000605cc2da85391c9e058429a89fd2a721c6402d8011192a23740a893ab1d9e00c49d9875f296252e47ee8fb1102631247e840118006005478a80231fb61464008860f0079004628c8003002200f67ec8173003b16d423e8fd68023005478a81690b0a146400180231fb6213cbd2942f2cf200447e884650a9a124445e88970892106c00e4011a1221c5c997942d0b49000e7eb803d1fb2005478a81690a8e008c7ed860f00223f3c234859d118220c40018fd109a2278c6dd401180fa3f5c0018fd108de107c2228721002a3c5401e8fd902d2008c7ed860f09a236ec008882d13c500460118fdb002a3c5401e8fd90c1e298c6dd80e900063f442bb8547227a234c97c80cf0bee3b3c16f87a303ba066c2a24003802a3c5401e8fd902d2008c7ed860f0a8e111c232859d117a22fc44b9133205e11247e7841b00223f5c23b803f088a000c4b98be4807f3c5424e84b7016a34b2001cfd70a8e00f47ec8465002a3c540b480231fb6183c2ce88bd112e40bc7e7844f118600fc00180f101da03a47c78d2d00d636ea01fc25f0cb600ac1068fdd0012189c1348f48807b00f428c856b1fa2151c29a8fcf205e22644468984807b15ac7e885610ada05cc2a380151e2a008c01e803f1fae11f42de804900b6013423384631fba3f3c3b284b50c3e1e842f581932e1501360278173002a3c540268fdd0ede07b47d884250011013623e804f02e6005478a8c95009a3ec402f82cf1c9e002413887ca80b703b40348d2c809b09cc02780151e2a01c421288a11f1e113c08280070c723daa024c0151fae11f48f794791336071201ecc95007600f47278f492a3241fa01fc173002a3c5464a816702c23ec402f8e4e803b01247eb40159fae00547ec8103007e3b3c19081b71c9e00cc0b2810d0256204400e8028809311dc99f401d839e00746dd40418bca54ea01fc1c7064100ce2dd9678803b2014a68401580663f5c00a814b279500567eb847d225a018476780330ada15ac2a3816f029a073c0e88fcb009a36ec04b810308fa3f44091801d00120b9407580cd002a201423388111fba0aec1408fb129023d2200ecfd1050609846048007003a50947d88fdd1ed645dc1c28040802b00ec6dd809704be013c06581ab100a00543f681631f620a1c14182791fba24a44258f6a806705bc0a8926125823b3c0dd8d2d0222393c0b78c95039e01746dd80e725f220140198fb1033a1d9c3af89208067204401d8109072a058c01987ed08c2301c09540339f620994137827304d600ac7b58f8f1fba3d240248fce8047008c0e983211fad00a60dd8d2c80473c5404480230052016c7ec8fd700ea01b4ba08a571d9e3f2c26a817102d201746dd809716c23e3c1418231020a07b41c88fcf1fba11c401f808128ce20140198c5b1ed609b47a48b670765020616f82e72ac63daa036cf1500b63f640b4806d1d9e02040f4809186e236ea040c06d1d9e3ec478a802900b63f5c7ec807502d2008c04495951c9e071401d84d5097601742128f8f012212fc2c38fdd04e61b62036c02303be436a02dc05b03d226e202dd49d1d9e008c78a8dbb012e01b4727816100b6295c7e58b611f1e0b3c7eb405ba93a3b3c6dd817300b63f2c0f589b8805300a403fc07f1fa100a6014949d1d9e01b4727810d1e2a0224a368519295a3f5a036c023285d016e04b8f151f62059cbb78b6105ce3e3c7eb806d1ed500a6011942f1fb2119478a804f0046022472780292e823b3c0868a5728da59e478a80891fb205a401197411d9e07fc416913d1f96016c0f48dbb25ba3f5c1188f8e80b7008c9fd40299c9e00ec78a8fd902d200a4b3c93f500573ec4135805a80533c5401d816927ea3ec478a8169040e168c66f40239e2a02242a385670ae63f440408023005600a4696405b80b63d2203ec4b51fad00a67ec8465009e3c540b48fd700fa13540488dbb093a12d4a8f8fcf2cf21fe4447802880fb3f5c26a807c81233ec4727803b1fb212fc0828fdd2d3e09cc96493092cf100ae0118fb10102393c01d85671fb215cc7e88465009e3c540b480891fae13546dd84bb035e3b3c2128f8f097e3f74aa6880525f1008e64a8607135a1c8c01181710102393c2b38fd90ae63f44232804f1e2a02247eb80ff04b212ec0d78fdd1d9e0434015800904e22f2c8f485192cf200c44d9402b82e203fc12c8fdd1c9e08c40159679023e3d22011c0811c9e159c7ec85731fa23c540b4809103be07ac0f48ecf1f9636ec265810d16c23f5c7c782311f9e59e40114091842e02062ba856f1e2a022464a8091010207940df856f0aea325478a80890ace3f64048808102da05a40ef81eb03d23b3c7e58dbb1fae132c5b085431f1e1c140f68105054a0d943b893948123325401f803d1f9e3d24a8c97a0811303a4042cfd709aa36ea040c16d1f62159c7ec85731fa211940278f1502d210947eb8f8f03da43e41398fdc80ff13347eb407d9b763c547d88093015a00240b380f103fa) (q (ReplayFast.packedGroup 6 0x1a941fb83ff0d8a005c52d8a63007a29745359709126a22a447b87f112662254027870f0e2e198cae7957d0c664ac41119427148e297c1b58363068e4b949a891d72e220efc52a4057809e1cf452e803d14d6299cb84893511ee22a400b8a5b0d4a1c3c53283370d72194cb7e86cb29220fdc1ff957d148e12bc205805a809f015c0278a5e80af005c52d8a63007a29ac5349265126e1f8c49a88e900ae3052027c03d10be298c01e8a6b14d22974536804f0e52297cb378a61204a06641b4405b94aa29bc19a8a4e807b298c02f803d14d2016c536871d0d56005c52d802f148e1aa43c28a5d14ce256459c8a3714be17b4532874529c658d400e80bd219a094c28882fb01bd00f602d8a6d0d56005c52d802f148e1aa452e87c7208e5ad453385e107e613645268a6114aa00f438983330f0213dc242828f0cc6299430c86b927be1cdc9f98a5e80b7299c02d805e80c31ca427b834d2b25017e2f08a6080b7005c09b8a5a802f177c02d8a5d00be0184031848b0c0a4fcca7181b9291a29ac1ff8017148e292c5338a4f0e1e29940e5928080c729845368a630bd229acb378735149d018602f8a5d14c213dc531805b14d228b40308a6d02261ca45b5406194d2299c245860529c6005c0dc948d07fe29945238a4b2dca293a02fca5d14c213dc531805b14be161c2f78a6700be29a42d9870b0e5a018452785e914d65c244c891cb0406299445b891f0ab501865348a5f14c629b430687d11505017e5318a6114be17bc02f8a6d0e664874030405f8916298c5308a5f0bde161c365805f2e0a29aa02fc78b0d622dc458b83c70d35016e533805b14ba29b452a805f14c2293cb9d893f0fc25c242ee8a6a80bf29b4531805f00c317a4535405f94aa1c3c9f48a4e80b7297402d85e90bbe2984535970912661c3c52a878309ee122c30294e3002e2994b8a8a4e80b717a45318a5f14d65c2449b87e30bbe298402cc5ef2059015e5358a630be629b453485ed14ce1f4c544922514c9013e5368a6b14d2298c2f98426809b22ec275404b88da53e2024c7c90005011e49b85ef0b1a469a020c73309f6487c49687950ce219d4900403f862a0c5c87b403d8e7a174a01dc32700c500e61fe930f000500de5c682f517ed00ce05390f880631e0c2b4402b8e26049a014c5e90971008ea9e813e803b03649fb4017a562433413d845d01b21b1c275830104aa1d1c88d808328e500563c082c880231d044fd4003802e00f400a8003002215e4042801701ce00a2008c01500063a8c0088e4f267a59e47eb84770039005e7eb80231b7600547ec80031d460044727802b002e3f442a98098802f005c00a8fd900063a8c0088e4f099a3f6c2bc860f1e2a040c019933c8057005c00a8fd90022393c00180311d45008e00a8fd9002e00ac7ed8fd701f2183c78a80030af23a8c0088e4f0216056401d804b0b2e206c40f880f006e43dc01196790255008e23b8022806f00547ec80031d460044727810b02b2164409540318b16164499e402b89aa3f5a011c25f005605ec02b4017802a3f640188fd108ca004472780170046000c751810b229d00c600a8011002e008cb3c851900fa53a2011c0031d46004499e8e4e802f00547ec80031d4615e42a9807e802b3f5c0018ea30022393c0ac80151d9e005c0fd81c5097601bc048401788fa005476780031d460044727810b02b23c540be81bb1a5a55cc0188519002e151c0a0881f100e00dc0118fcb03aa36ec07392f8806f4f2c78a403180063a8c0088e4f08fa4cf42a38041002d008e3a4847d020605f402b80031d460044727815900460b3c83081a127ca00247b58f49142601646dd402384be000c75180111c9e05647d88047070e536200ac1a7002a151c0018ea30022393c0858159028220644168f15035e5d2c6964015802a008c2d9830d0bc6525a011c011002a008c78a8e4f00063a8c38a91af035e0c24a4b8d2d1b760b5c81f80930289008e2f38016802b005401181031291008e0088e4f1e2a02240018ea30216056401185192991008e78a808908fa23f47d880031d460044727810b2e1e10f48bb8067105a2064a2c838926a23daa00ac1af1a5a3f6c0018ea30022393c0858159034e008c7e880150a3204ac268880d01aa36ea00ad5371f9e06bc6968f1501da11f40088e4f00063a8c64a97950b662ab447e87491f6200c47ee80150a0e4b8444284cf00120d1c8bb82b9015212fa018cfb10022393c0018ea3009611ac139806480473c540018ea30022393c085855522722064416974a803b12d4a9d4011836e06fc00e85391fae3f6400880031d4600c469681ad1d9e008c78a401d9e2a004400e81ad1d9e06fc6968fd91fae000c75180230063154c2668fd0804703b400180a31d4500760bc801d1e2a000c75181ad1d9e056c2a38251103606fc8998d2d012a25ac991849d0b7e0912008cf1500063a8c7ed80110c1e3f5c7ec847d0a7206b40bc85b51d9e151c9888251037e36ec40d8d2d226625ac24e83088023004429c8f151fb600440018ea302b6012c0d68ecf037e34b401c80ed2f2e07fc4cf947b0a8e20c44198fd100461fb40bc80031d46012c64a894b002a3f7413987a71f6202947a4402382f2000c75180230a7a04e47e7846b1fba41ac9a38036804756147eb401580063a8c2dc906b006d) (ReplayFast.packedGroup 6 0x592c00c940f002e21f4188974d1146307425283ff05620ba200cc6a9090a1e0435c807f0daa0a2c147828d120a430c45295d5094a12840c180ad085600641f6927880331e1457196610dda14a4119807900310186030804e80c700a45e9405980b2008c026804f00a600a40308bd3009e016439185190d562b02030c7c7014d0166011804d009e014c02f975a80a713dcac988cf128a17c439185190d5604dc030910117e619bc5f5404f802a013402985f1004614642f08061164e04dc04b804e80a714640498055002d013604c8519004600a45e483cb169e1464bd283f917c612145f486bb0e6a01345c480532c96250cb9d40538c3259045f0404d8e82085409e819107fe044c81940478d56090a011cbab00b22ed40298047002a00a45d387810a3200bc3c28b1917020fe41478baf0d461aec00586070d562d1c568964108064fa448d8943175a1b740c1885311fe58742418ae701c2008c36790b723a602e4026845700ca091a02cc053002a1f1c0538b1880a7011c28c868a808f005458c8029174e014c28c8047176a014c28c835707e6018c5d8404786761c8c1f98357005e1d14b3591cf027a023c03b83270c86019c0cb81ad008e01e462e822d29ea0ecc58380090f6e04ba029c51900522e9c00a8b19042a064400b404f97d600bc02740298bc200a45ea85e9175612145f180532dd22fa2029c0bb005317a42f080150052179c58d854707ca233446588a90d561c74029932b164d014e00a802f15422c6435485e1163e1214048873d094210ac55140298bce02942f48547014e00a43e3822f237a233c4a28053177e5aac5e24053a37a437446b8058805302942f7854707ae014c2a38028814f0fe4823400d801a005a052c5e117722f642f08c2f00be2f7a051c6a903e5026600a8b20809f1cfc0274093802a2caa048cb2116562c742088b1a811304c4b4240858cbe2f7a03fc6b9281e08f200ac01500bf00bc006800a809f1aac04994e913910056005801506920054017805f009e024400ac5e700fe013c0178015156a2efc1ed92ff1691005603f804f005e005455d8be307b61aec46d4015809e01fc04285f109ee1c4c19981f7002a2faa042c08507b617c427b871306664bfc0fb8b51002b00540178347184d0216389802f013101fe2f38bf7067a0d1c0178015009e309c5f88089178a13dc3898ac50d460a3c1998783090a051a027c0150e2a00bc1a38085158a2e4c2f083f3032201fcb1b85e917be2d640c2804f15f22ed45fb878106621c4c27b828d0d7a2a7c24286410d0e53a490c8bf0810b005438a802f068e02140518abb17120fcc0c8807f2c6e17a42f38be3169e19045778bab158e53a41468407090a48641cb40a3868e005404285bf0e2a00bc2f880a307e6064403f96370bd2179c0c286410e2613dca7492191616308c5a3813716a5028e0428b8d026e0d52042c085014300bc2f083f3032258dc2f48bd9169a2a4c3f38ba90d761cd4182409b8c0e2e1204cd3e91549025e35f8731217a0612049c6630c9e509c84f409187b64b6c2f0808da5fe2d32045c08b0c95022635b86b914822fc200ac015005e002c2f08bdb0bd2022400a8bb117ca04dc5f94089801a2fea00ac00b00aa0052042c5e1170d020eb2a800c802b020cb9385e10e920ec41b085f1002a179c1654083ae4e1784005870d0e920d1c2f383f3030a5e946409209010617c400a40838e922bb462886f10e550206904923a80ff06445cc407d955e0c4c571405f8bc22ae200ac7290e1a4c6490480150696017c33e80fc80eb1aec54b86d080e30c9c3f3800880df036c055406d86661c34489406b800a2c52034c005163d019e1f581a306765ce2032c1330389018e904870b0e5217c400a84f726320cbc90f839506f222b4b05405f8e1a1ca43bf85f109ee4fe43f786e90dd629fa011c6cf0045016eac680f280af2be4867805715e22bbc2f985f115d655c45764057ae2e2bca027c5190bb20612023c33b0e460ddc97b821f032e01e201ec415178e17c45e940338c0e25ca005ca67002e179c01e85850066005c535800b0bda03242d380d914d230dc532400b807a00cc5308017008e24b4805800b01a6169c53696c314bd002e535803d14d21f4c3fb8a6d235a002a01ec05700662984023892d201600f4536811321b2293a023c04f14d500f602b8a6314d6005c471805b008e297c02f803c808f011c53486cb237e1e1c00b80570a0a15fc4a68a992f720464527857b088e299432986b92c65017e38890dd006629843c084fb12121a04a008a4e80b743740198a63002e29843028a5f237a179452d404780ae00cc530874900be24b402d8a630fa646b40238a5e80bf1b8c535405b94da00cc530900b02265b1a02bc5e7002d013e00b801f007b001452640338bb6005e00b804f14ba298c01985872c82297a00bc04f14ba298c019858714be1d042c2803d14d6299cb84893511ee005c52d8a65066e194c38b87710f9e181402b403394ba00f45358a6314ce5c2449b87e3125a402c49a88f71152005c52d804f0d4a25544a886170fe2016c53687cf2d56561c35d80a114be194cb7e8a610e82409495882710f1206b453286570e2e00cc87c8771031608aa02dca5d007a29ac5318a672e1224dc3f1801714b618442f6805726b61b1430b89351152)))) (q (q (ReplayFast.packedGroup 6 0x17ec95789d0811302ec05c86f1017a265404180890f2624b481d886f0182254c0f187452c9e18244e892af015d03063ae80bb10de00044a940bd818202f4bad875d132a064c812860117ca029c0f185b30be624ea060c0bd2eb6029c4ca875d109e125430095d90182078a05ed75b0eba02ec37889ff2cde5a5205cc7090301022e5918b5107322fb2044c0bb017a0f744a9405780ae590c02b8089053a2bb2044c08315f200440498ad50322015c80b8a9b07c21aec56c87350b6e2bba02bc08300220ffc0498057127e1f84044801f15a90226049869f000a4eec57440478682011a003c4d509de13b4003830e81030bcc835955080e70254b848b4880930124079405f8dfa022a021c70b0101009e05f80d2802f17bc59a40118016006402180110016009c5f98bf700be1c24282807323721e3c00b828900b62eba039c92d201601cc1a28b730322435401b8b0512de5674163909a80e701cc2f8910117d600de303801c804f00440138bf70a0a1d045668be300e6017c01b85e522762eba013c011004e01143bd40278022002c022895b050e272c3038a7a8023002c00c8010802f005c02f4011979a01145f180730b7e0cac02f84fb0022307c8d890a9236646d445b870717e62fdc47c80270d6e1bca008c011049e2efa039cbd90bb6010e0088bbe802f179456440118a32005c0218bd917c60064008805f0e1e0cfc5fb404399462f34021801917ed010e5f1805f0e1e17cc39992212059004628c801107b2005c5c6804305562f62021c05f01722fdc0c38be2802302e4021818300be1c3c0228793000624cc4968089171a004402280f700be2f8c38783ef029e01c2008cbe300e617b4075832b2c62567437b86fd0e062344022805f0e1e1df46188b7b141a2cf427b92d9003600445f5857d0ee2317c491835080e7402c02f870f0a321df407a963100e630c45bd8a0d167a13dc96c95a703e101ceace83412f7e10243c5910117d61b2484d896f04ce01cc13b848d200e5bc40a88ab0811317545c6805f0e1e1e4c496900b008a000c07c808901e903e628c801701ee0a741ff92ad11be2b7a021c0430baa03d405c8045171a067c3008ede81ef0fbc06340b9803203d2044c6010111010e5ec80f700be2f8c28c804314b214b449690dd0b924a7453c948d01d5010e02f804317c61c3c07c878b0f2624b486e929d2b7217b42f884830172304484d90b712de4dcc2cf40f980be2f8c3878793125a43742e4929d172a17c4b278ba281ef146400b8bd900be2f8c38780f70f2624b486e929d0be200645d140f78a32015402d805f17c61c3c3c9892d21ba4a742f88019018d03d628c801681e3002c0c9803081d703dc54840e9809e008c617803a81cf02a400440e58e521dfc27a964d2b860e0c48840e3808a3ffa06fc0452d2e000a06ec0050051012619d92310092199206ac8552e11034e05e8b1e81a313b4b1d40cfaa2a0e3a020c5f500810336220803a819702a40ec40838106002a064d2091015012686582f721c100360068048818f00340c7402d801a00b205fc00d036902f6006818c8177003406e40b9801a02fa05bc00d261d02d600686e48167003424740af801a1f02055c00d225d02a600687d2814f00343e440a5801a280a050c00d158502660068bb2812f00345034095801a2d5a049c00d15ed02460068ad2811f0034609408d801a30ca03fc00d183501e60068bee80ef00345bf4067801a30f2031c00d172101860068bfc80bf00345fa4059801a2ca202ac00d0bd5014e0068b5e809f00345e1404d801a3062023c3430069011600687ce807700345f34031801a2f72015c00d17f10006bd2886f06660f743be84f50e26151c2c392ab0b6624cc0eb802b007658ac39d820f00620ffc40a86830ce6329400083c1030651dc0268bdb008e0112026c6cd0d8a2c32023c6fb0f5e5c2a022c7c50c06005a01dc3dd255624cc3be833303ae151c5bc803b0e4e18f45be87870d8a01141ee92ab125a40ec86e8333077a24542e7868515c22a94484960316dd01161ff87c50c16294a01dc3dd255624cc199877d09ea1c4c48986730cf21b9c5be80c714a500ae437871307ba4aac499889525ca0494ad784f500560d7c3be8333116222e42a385b30b0e1cb491c91092b8613f49f186830ce60004235839f078218740e181bd1886318c04a95fa807300341d4402f801a2c0c5fe4029801a00e2011c00d17a100660068044802b00343e7803a801b002c02a8015001a00bc2f08abb157217a45598137157d00560ca800d802a006401785e7001a2f1200ac019254e006401185e1002a17a40028bb9026e2e9200ac0152295008e00c8bbb000a026200cc5e90046006401485190bc21a5a014c0290032008cb4a804d0bc22f1c5d48bdb0d52011c3a38bd7146e2f62026c5e1002a2c7a011c0190bc22f6400c8023005217840268bc717522e1c2f093f317be013c4a188a911ee4f5432991c30856128c158808c809f17849f98ae517bd013600c80230052178459b8bc7170e4fcc5ef86bb2dfa240c8058ae480470064011802f016e17843e38070804700642f08bdf0142298200cc05f0032008c026804f00a65d6a023c519008d006602c80230d52013402780530a3212143c0802f00c2018c3a08bf117ee2d6430c86b90d56011c11c8b93051e) (q (ReplayFast.packedGroup 6 0x1e9439a8094802b24fc8618943009602ec030802b002a013c82180ab023a01ea025c0bb00c2002c02583ff223202aa025c03b0016328c01880bb00c217c40229717128600ac02792bf00f6181c02d8ca71fce4dcc209402b803e012c05d806111ee01e200fc01f0f4601fa00fc02b00c201cc00f803b011a250c47b807100f34f540454071803e151c01586530caa01c403c401f8076008c015807300c21ca42c696ab128224fc45890c3003e01ec03ec5db00f901ce04780730045023e027802b00760184394808d128222c48a192d30ca64ac403c408daf9601d601880f1204901ce03097a50056013c2c485470e1602a42f996ab0b66250449f8ca5117222c43f080e500e501c69588022809702ec329804512b5007e00280590e1a4f443a640038bca007c24e80450bbe000c0fc87f711ee01c4046804b04423b7c5dc81a700ea480a025c0451cd604340718e6b200612d454a92030095023680181bf035a06dc6a28edf1e7225ac0b4934280e3161400186bb0bca007c0388bb701b22ef4398802080e3161434f920d2775000e02280710006177c2f2869f17be2f1427b870f2e12472cb54848b126623640c18895011a1614309852503f6048c0e280c309860314920802e811b177c5ef85e5178a5c2449690dd201a19f48e589050d3e5aa4507849d008a400c2c88595011a06fc0db8d451e72266436882710da902360229203096a038a038c045093a070c0de81c103620d9a00fc01f0a8e1a7c24e804501c601c42f284b50976400c26d8ff11a8a161c2c7858b178a129c39996e900a2121c07782b1270a47ea038c585003e18442f288d911ae472c80596a31789007e2ef85e517be27645dc40098012001400f4009810601140388327018e04d400485f101aa002c02b83130eb101c60418071009201ea038c7a9010601142df80710d3e2f1457c870f24861af4843803d0ca60fa435787412319007e00580570d7a064404180450b7e01c434f808d009244648f3807b07fe0cbc89d8b5916561c4400f90870482194c4ad8bd2811b020c06385f10f3e022e2f2807a8033006458f407f8176018203ec023237a00c203dc01101762ed4008800b00fe0ffc03e9119011601f403f819107fe4464046959d0dfa1bdc04c964300f6023c5d2870f22ce24d447b82a30d3e0c44ab683070ca6571490982c712dd023e04c807f07fe01f4b21911900f602340458311011e194c176408f83220a8c88c96432ada567414f967b13761a2434680472216036c94393d8811b01fc3d1870080ff01fc5d2800501321a7c2ed8bab17522c645a387110abd022e3d1804500fa002484d924a80ff01fc00585ed01321c3c03e808b17520ab41ec9577168d022e04c870f0be256a45ae407f81aa026203ecb471702026403e8c03163101f65a38b81080602640458ba50e1e56a4008407b963221dc04c407780ee033403d80b70016015c05380110196005419380e700e2031418987f7055a17f42f98ab680f702dc640800a80ef020c05b407181061f4401f801500e2031c0ec85f10fed01d625a808680cb01845e98bb520922fea029c0ed1a4d009e1ee8026807f0fa401f8010809b015c005403f81065d6c01f80b9009a01f4ad48b54809b01f401f80b900f500fe01f808300c100fe079809900ca1aec1f780f301220134029872907fe42944a188f72dfa22a435080750106003449880670d761ca485289411162219c32e870d076e0aa41f38883010619940498097012a0cbc1ce803e80cf569c00540538106019c046808f17ca1aec24286a102ee22a447b96212dfa02b4188887a809b020c1f796a103321a4c12486f70dfa0ffc2ed85ed2f4a00ac026807f00ee48245ad880a809b19244a088b1009a014c0648ba4809b19244a188f7143e4f5432986550d5e587c026409180b22c9c041807d0dc624b48058649165501f61ff8065a232002a031c025005100d60228002804b002c05d8025006a018c03e804500c901f60228057064e1a7c1ff80c500120c4c552940d127e1f849dd800502690196193807d0011018e01a802501760ffc0058409008a03745c98b4106b62e0a02ecb89170627645c24035804a002c01a840900c500d605d8014804b02ec1ff800b018200940228009002a1c8c03086bb00ba2a940588735281a0cd4048894311ee1b5404f86770d3a02d498d8653123618bc316823907b2060cab7823308765bc4032806f0069017635d86a30daa240c805940d012900961db80bb008a002c060801501ba0ffc012805d0326028607086cf0c0250e45478495203e42d445d8b070a2a0e8202ec03b00c2013c01892bf013100961db80bb008a002c060801501ba0ffc070805d0142177c1db834706360c6401d8061014a013c059809500621aec39a940d066a17c4012894110ce02f497640c18176030456280bb01820ffc12e833516b1030635d83ff0da6001434f83ff154a503449f87e127762ad2012c4f70b22009205ec2d9019d02ee016800a815f1c3cb8488b525c9022e002801081131ccc2fa871112ed00665ef8b8718062d32000c00100322652000c9952eb6000405d80b901121bc4057894f2cfa46e40f1892d0a0a00dc80589650be2440404540af8bca0002044c5db00031d7405d80bd132a02240c989af10de02fc955892d2076254c00081e32c9e) (ReplayFast.packedGroup 5 0x1ec0008ab90f3e17c455d4001800a006400680010d76005c03d80150d3e008403487110039008600a879f090a5ba42f88bc8803b2f543738bc6800300140068001002a5f3449a88f7002a0064022895b0ca62a52006c0190026005c03d801507920f843cf85f116410006002800b002a006435d8013003e02a406b80dd03224a044ef8001075a24b4766900b0f4a007403b800c803b02a400781bd0382070c7e28f0d1c8a014c30797ac803301ec00b8bdf003e2f14009800b158a00645e98015000a2cacbad8b590a0a408449a88e9090a00dc0198bf1088e186435c8739014618fcb258af9047e25bc5c94019802a2b140028b2b204224b486e801c8027007c00b807b002a1a7c010801317be2f145c98005004e2cac3888791125a437400c8bd3003b46f45f440198026007c5e28021000a00545c9802700f62cac388869f0f2224d4005975b0a0a23dc303801d17e2011453e83368027008400b80150056006400a8021005601ec3cf85f116422d3c00989c28057005400f801700f60014011cbb90ea61e7a010c3e900ce005400b802100461c4458f80091641008e00a801700f6008c5a68009169d008e4fb804c8043005c03d8bdf002a2cac38884850efa2d641988023008a0082011c03f0dfa1c9c39f874123ce2fc45e981830c3213ec8f985cc804300545958711007e1abc8c686530cc62fc435c80150d3e421a00fc51900aa005e00b801f0106066400582ab014203da00fc0170bb601ec00a80bb008a2fa45058a0f178a5c2424a893511ee008400f8bf1066e194c32c865700562f4c28685f906fa008c01a8623005d00aeb8489370fc624d447b88a9015e161c30b87f10f95007eab884530e7e1c5c00f4021802e176c05d8bc5002a2fa4b8489370fc624cc458893511ee22a4387807b1726283c50580450d3e1df45fd8a372412155c5f886172ae21fc45e985b300ca13d4057872d2faa3294139865d00da0584a3f4017802a1aec2ed807b0d3e005c5dd89d3139e01c45db86310e6617cc430894300a200840b488f70b164f54138935c802f01c400b4023817e037a00bc01500f647f4496900b0d76176c005801713b21ccc0f090a728ba017200bc07b0016064c00a870f169602844fb8aea802b02ec0308015004600ecb55893f2186005c03d807d01d1005e2ef85e50062005401180bb00c200ecb558945002e013a00fc663211623f43b840158076005405d80610be201d200ac04b0176018400a800b194600c401d80452e2e02544a1801f00c6181c7f3401f8176018400f802b009e485c3d68183042a016200ac01500e901c6651800a802b02ec03086bb002a))) (q (ReplayFast.packedGroup 4 0x143a0831d0015001600280032f4900260008007001203cc00a8003179203340448b20801300540038003000a2f24b408bba800f020c5f4800380020054005800300b60644004806f213625bc07086cf053e4af4bdf84090916401c13b96f103ea419402f80070c0e0202001c00b001a000400a800f005a2e4c2f8927b0136000a007c0150e1e1c440358b82801b002c01683b70b7e005434f8045001a00a41a38019003a5c2400b8935125a24dc562802f018e213486e87e3051e00d40078bd3007a02bc88685c9056e5c42007c6cf01c200b402280010c0e003c068905b05865d6a00ec5bf005a011406e8001002a00e45e287530082000c3038bb68033002c0168045076e003406e801917750036000800d128e0066005802d17d2005434f93bb125a402cb9d8b4e801b002c01685bf0002004c0068017003200f400e84ef096a5d6c00f82370565007e3a0897d025a027200ec02d003217b400a97091266225427b870f00021ad406180450916131421580430a422fec2c28087087e08dc1264019802a5c2449b87e3000200b40c48002802f0054387800b005a0004b4085f127d2000c3038b4a801b00b40008015001a17c40018607176e5cdc0f7854880271794000400da602000605d801700f6005400f80190046005400c8013002e) (q (ReplayFast.packedGroup 2 0x1bdca90804680130094b214007800a020c0248000800b00042ef80bb0006021400180bb17be00540098bb90e1e2b72001c003001a2e240018001000a1794bd24005800217940018bbb0012002c0c88005002a15243a0800700060004b84892d20162d3cad490d507fe015c1518c8100de006c04e40058012) (ReplayFast.packedGroup 1 0x4400085df000a001c00580090322020c0018001002a1a7c5ef86bb169a1cd41e48b1f0e224854628806f257a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38795 : (runProg 6 (evenMask 217) (s38795,get4 s38795 0) p38795).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z232 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h40 h64 h78 h91 h96 h103 h110 h112 h114 h120
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u46 := (R u110 Z2348 110)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s38795 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3382,(R (R Z7842 u40 40) u64 64),(R u1 Z4 1)⟩,⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4460 u32 32) u96 96),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1564,Z5669,Z1564,Z1564⟩,⟨(R u103 Z2442 103),Z7072,(R u103 Z2442 103),(R u103 Z2442 103)⟩⟩,⟨⟨(R u68 Z167 68),Z3601,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),(R Z5034 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),(R Z6529 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2731 53),(R Z7201 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3823,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1172,Z5289,Z1172,Z1172⟩,⟨(R u57 Z2100 57),Z6791,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2941 121),Z7429,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z595,(R (R Z4203 u32 32) u96 96),Z595,Z595⟩,⟨Z1343,(R (R Z5509 u32 32) u96 96),Z1343,Z1343⟩,⟨Z2240,Z6934,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7637 u40 40),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3428,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z4579,Z864,Z864⟩,⟨(R u65 Z1692 65),Z5793,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u114 Z2599 114),Z7105,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u65 Z212 65),Z3651,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),(R (R Z5075 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z6672 u40 40) u64 64),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2756 53),Z7255,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z436,Z3860,Z436,Z436⟩,⟨Z1209,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1209,Z1209⟩,⟨(R Z2157 u46 46),Z6831,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7466,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨Z651,Z4303,Z651,Z651⟩,⟨(R Z1415 u32 32),(R Z5571 u112 112),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2267,Z6971,Z2267,Z2267⟩,⟨Z3206,(R (R Z7677 u40 40) u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3498,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z924,(R Z4720 u120 120),Z924,Z924⟩,⟨(R u114 Z1752 114),Z5989,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2646,Z7123,Z2646,Z2646⟩⟩,⟨⟨(R u78 Z268 78),Z3727,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1108,(R (R Z5124 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u110 Z1968 110),Z6733,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u53 Z2819 53),(R Z7319 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z515 u15 15),Z3883,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1279 121),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u110 Z2180 110),(R Z6872 u40 40),(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u121 Z3028 121),(R Z7511 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4402,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1472,(R (R Z5614 u32 32) u96 96),Z1472,Z1472⟩,⟨Z2308,(R Z7010 u40 40),Z2308,Z2308⟩,⟨Z3260,(R Z7721 u40 40),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3566,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4983 u15 15) u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1818,Z6309,Z1818,Z1818⟩,⟨(R Z2690 u50 50),(R Z7161 u40 40),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u103 Z327 103),Z3763,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1134,(R Z5219 u91 91),Z1134,Z1134⟩,⟨(R u103 Z2024 103),(R Z6763 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2918 57),(R Z7397 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4112 u15 15),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1315,(R Z5473 u91 91),Z1315,Z1315⟩,⟨Z2219,(R Z6900 u64 64),Z2219,Z2219⟩,⟨Z3090,Z7575,Z3090,Z3090⟩⟩,⟨⟨Z745,(R (R Z4438 u32 32) u96 96),Z745,Z745⟩,⟨Z1518,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1518,Z1518⟩,⟨(R u110 (R u78 Z2384 78) 110),Z7043,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨Z3331,Z7788,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3388,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u78 Z785 78),(R (R Z4464 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1593,(R Z5683 u120 120),Z1593,Z1593⟩,⟨Z2446,(R Z7076 u40 40),Z2446,Z2446⟩⟩,⟨⟨(R u68 Z171 68),Z3620,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1018,(R (R Z5041 u15 15) u112 112),Z1018,Z1018⟩,⟨(R u53 Z1891 53),Z6541,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2737 117),Z7227,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,Z3829,Z387,Z387⟩,⟨Z1178,(R Z5297 u112 112),Z1178,Z1178⟩,⟨(R u121 Z2117 121),Z6804,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),(R Z7438 u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4226 u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1349,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1349,Z1349⟩,⟨Z2245,(R Z6940 u40 40),Z2245,Z2245⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7645,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z889 u50 50),(R Z4606 u120 120),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R Z1706 u113 113),(R Z5812 u120 120),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨(R u114 Z2605 114),Z7109,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u65 Z219 65),Z3675,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1076,(R Z5093 u91 91),Z1076,Z1076⟩,⟨(R (R Z1950 u40 40) u46 46),Z6713,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u53 Z2763 53),(R Z7266 u40 40),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z461 u14 14),Z3866,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5350 u32 32) u96 96),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2162 u46 46),(R Z6842 u40 40),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3000 57),(R Z7473 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4330 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1436,(R (R Z5590 u32 32) u96 96),Z1436,Z1436⟩,⟨Z2272,(R Z6976 u40 40),Z2272,Z2272⟩,⟨(R Z3234 u64 64),(R Z7687 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3505,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z938,(R Z4911 u15 15),Z938,Z938⟩,⟨(R Z1787 u39 39),(R Z6100 u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2659,(R Z7131 u40 40),Z2659,Z2659⟩⟩,⟨⟨(R Z302 u15 15),Z3735,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1116,(R Z5134 u120 120),Z1116,Z1116⟩,⟨(R u103 Z2005 103),Z6737,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2845 117),(R Z7347 u40 40),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z526,(R Z3915 u91 91),Z526,Z526⟩,⟨Z1289,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1289,Z1289⟩,⟨Z2191,Z6884,Z2191,Z2191⟩,⟨Z3052,(R Z7530 u64 64),Z3052,Z3052⟩⟩,⟨⟨Z733,(R (R Z4422 u32 32) u96 96),Z733,Z733⟩,⟨Z1479,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1479,Z1479⟩,⟨(R Z2318 u46 46),(R Z7021 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z7732 u64 64),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3577,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R (R (R Z4988 u15 15) u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1833 4),(R Z6400 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2700,Z7170,Z2700,Z2700⟩⟩,⟨⟨(R u4 Z339 4),Z3789,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1151,(R (R Z5237 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u103 Z2028 103),Z6777,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u57 Z2926 57),Z7409,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4140 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1322,(R Z5478 u91 91),Z1322,Z1322⟩,⟨Z2223,Z6906,Z2223,Z2223⟩,⟨Z3095,(R Z7587 u64 64),Z3095,Z3095⟩⟩,⟨⟨Z749,(R (R (R Z4442 u32 32) u96 96) u112 112),Z749,Z749⟩,⟨Z1531,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1531,Z1531⟩,⟨(R u110 (R u78 Z2394 78) 110),Z7048,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨Z3351,(R Z7796 u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R (R Z4468 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5704 u120 120),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7083,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩⟩,⟨⟨Z175,Z3637,Z175,Z175⟩,⟨(R u53 Z1038 53),(R (R Z5053 u15 15) u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z6561,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z7233,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5322 u91 91),Z1182,Z1182⟩,⟨(R u121 Z2125 121),Z6816,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2953 57),Z7448,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4263 u32 32) u96 96),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1365,(R (R Z5519 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2253,Z6947,Z2253,Z2253⟩,⟨(R Z3180 u64 64),(R Z7659 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3471,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u114 Z897 114),(R (R Z4658 u112 112) u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1735 u50 50),(R Z5834 u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7113,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨Z244,Z3710,Z244,Z244⟩,⟨Z1090,Z5114,Z1090,Z1090⟩,⟨(R u110 Z1955 110),Z6720,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u117 Z2787 117),(R (R Z7282 u40 40) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z466 u14 14),Z3875,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5359 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u110 Z2167 110),(R Z6855 u64 64),(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u57 Z3010 57),(R (R Z7478 u40 40) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R (R Z4354 u91 91) u120 120),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨(R Z1444 u91 91),(R (R Z5595 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2284,Z6984,Z2284,Z2284⟩,⟨Z3244,(R Z7696 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3538,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,(R (R Z4957 u15 15) u91 91),Z950,Z950⟩,⟨(R Z1791 u39 39),(R Z6168 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2665 u113 113),(R Z7139 u40 40),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z3741,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨Z1120,(R Z5189 u120 120),Z1120,Z1120⟩,⟨(R u103 Z2010 103),Z6746,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R (R Z2880 u40 40) u64 64),Z7368,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4069 u15 15) u32 32) u96 96),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1300,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1300,Z1300⟩,⟨Z2197,Z6890,Z2197,Z2197⟩,⟨(R Z3075 u64 64),(R Z7555 u40 40),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4430 u32 32) u96 96),Z737,Z737⟩,⟨Z1496,(R (R Z5623 u32 32) u96 96),Z1496,Z1496⟩,⟨(R u110 Z2325 110),(R Z7030 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z7753 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3583,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z5019 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z6453,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2721 53),(R Z7187 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3795,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1160,(R (R Z5242 u32 32) u96 96),Z1160,Z1160⟩,⟨(R (R Z2082 u112 112) u120 120),Z6781,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u121 Z2930 121),(R Z7417 u40 40),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4162 u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1329,(R Z5486 u91 91),Z1329,Z1329⟩,⟨Z2230,(R Z6911 u40 40),Z2230,Z2230⟩,⟨Z3099,(R Z7604 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z753,(R (R Z4450 u32 32) u96 96),Z753,Z753⟩,⟨Z1535,(R (R Z5646 u32 32) u96 96),Z1535,Z1535⟩,⟨Z2404,Z7056,Z2404,Z2404⟩,⟨Z3357,(R Z7816 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),Z4506,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5781,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),Z3644,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),Z5059,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1914 117),(R Z6600 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),(R Z7242 u40 40),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3841,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1195,(R (R Z5340 u32 32) u96 96),Z1195,Z1195⟩,⟨Z2136,(R Z6823 u40 40),Z2136,Z2136⟩,⟨(R u121 Z2975 121),Z7459,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4274,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1398,Z5563,Z1398,Z1398⟩,⟨Z2259,Z6959,Z2259,Z2259⟩,⟨(R u110 Z3196 110),(R Z7672 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3489,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u114 Z905 114),(R Z4668 u112 112),(R u114 Z905 114),(R u114 Z905 114)⟩,⟨Z1740,(R (R Z5849 u112 112) u120 120),Z1740,Z1740⟩,⟨Z2623,Z7118,Z2623,Z2623⟩⟩,⟨⟨(R Z254 u14 14),Z3719,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1103,(R (R Z5119 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u110 Z1964 110),Z6729,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u53 Z2807 53),Z7295,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3879,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1254 57),(R Z5390 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u110 Z2175 110),Z6867,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u57 Z3014 57),(R Z7487 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4370 u32 32) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1450,(R (R Z5609 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2292,Z6999,Z2292,Z2292⟩,⟨Z3256,(R Z7712 u40 40),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3547,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R Z967 u91 91),(R (R Z4975 u15 15) u120 120),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u103 Z1803 103),Z6253,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2673,(R Z7151 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u103 Z317 103),Z3759,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1126,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1126,Z1126⟩,⟨(R u103 Z2014 103),Z6753,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R (R Z2885 u40 40) u64 64),(R Z7383 u40 40),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4086 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1310,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1310,Z1310⟩,⟨Z2212,(R Z6895 u40 40),Z2212,Z2212⟩,⟨Z3085,Z7567,Z3085,Z3085⟩⟩,⟨⟨Z741,(R (R Z4434 u32 32) u96 96),Z741,Z741⟩,⟨Z1500,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1500,Z1500⟩,⟨(R u110 Z2380 110),Z7038,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3321,(R Z7762 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3591,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),(R (R Z5025 u15 15) u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z6493,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2726 53),Z7194,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3801,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1165,(R (R Z5246 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u57 Z2093 57),Z6786,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2935 121),Z7423,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4186,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1337,(R Z5500 u91 91),Z1337,Z1337⟩,⟨Z2236,(R Z6926 u40 40),Z2236,Z2236⟩,⟨Z3103,(R Z7626 u64 64),Z3103,Z3103⟩⟩,⟨⟨Z757,(R (R (R Z4456 u32 32) u96 96) u120 120),Z757,Z757⟩,⟨(R u78 Z1545 78),(R (R Z5650 u32 32) u96 96),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u103 Z2438 103),Z7068,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3375,(R Z7826 u64 64),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R Z7847 u64 64),(R u1 Z7 1)⟩,⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4461 u32 32) u96 96),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨Z1566,Z5675,Z1566,Z1566⟩,⟨Z2443,Z7073,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z168 68),Z3602,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),(R Z5035 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1871,(R Z6532 u64 64),Z1871,Z1871⟩,⟨(R u53 Z2732 53),(R Z7209 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3826,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1174,Z5290,Z1174,Z1174⟩,⟨(R u57 Z2102 57),(R Z6792 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2944 121),Z7432,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z599,(R (R Z4204 u32 32) u96 96),Z599,Z599⟩,⟨Z1344,(R (R Z5511 u32 32) u96 96),Z1344,Z1344⟩,⟨Z2241,Z6935,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7641,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3430,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,Z4584,Z885,Z885⟩,⟨(R u65 Z1694 65),Z5794,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u114 Z2600 114),(R Z7106 u64 64),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u65 Z213 65),Z3671,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),(R Z5088 u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1946 u40 40) u46 46),Z6677,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u53 Z2757 53),(R Z7256 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z440,Z3861,Z440,Z440⟩,⟨Z1211,(R (R Z5347 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2158 u46 46),(R Z6833 u40 40),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7467 u64 64),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1419 u32 32),(R Z5583 u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2268,Z6972,Z2268,Z2268⟩,⟨Z3211,Z7679,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3500,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z928,Z4724,Z928,Z928⟩,⟨(R u114 Z1755 114),Z6009,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2647,Z7126,Z2647,Z2647⟩⟩,⟨⟨(R u78 Z274 78),Z3729,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1113,(R (R Z5125 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u110 Z1970 110),Z6734,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u53 Z2821 53),Z7330,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z517,Z3884,Z517,Z517⟩,⟨(R u121 Z1280 121),(R (R Z5424 u91 91) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2181 110),(R (R Z6873 u40 40) u64 64),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u121 Z3036 121),(R Z7516 u40 40),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4406 u120 120),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1473,(R (R Z5615 u32 32) u96 96),Z1473,Z1473⟩,⟨Z2310,(R Z7015 u64 64),Z2310,Z2310⟩,⟨Z3261,(R (R Z7722 u40 40) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3572,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u4 Z976 4),(R (R (R (R Z4984 u15 15) u32 32) u96 96) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1822 4),Z6329,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u114 Z2694 114),(R (R Z7162 u40 40) u64 64),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z328,Z3784,Z328,Z328⟩,⟨Z1135,(R (R Z5222 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u103 Z2025 103),Z6764,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 Z2920 57),Z7398,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4116 u15 15),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1316,(R (R Z5474 u91 91) u112 112),Z1316,Z1316⟩,⟨Z2220,Z6901,Z2220,Z2220⟩,⟨Z3091,Z7576,Z3091,Z3091⟩⟩,⟨⟨Z746,(R (R Z4439 u32 32) u96 96),Z746,Z746⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R (R Z5634 u32 32) u96 96) u112 112) u120 120),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u110 Z2391 110),Z7045,(R u110 Z2391 110),(R u110 Z2391 110)⟩,⟨Z3337,(R Z7790 u64 64),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u78 Z786 78),(R (R Z4465 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1594,Z5684,Z1594,Z1594⟩,⟨(R u103 Z2447 103),Z7077,(R u103 Z2447 103),(R u103 Z2447 103)⟩⟩,⟨⟨(R u68 Z172 68),Z3632,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1023,(R Z5049 u15 15),Z1023,Z1023⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z6545 u40 40),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2739 117),Z7228,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3830,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1179,(R Z5303 u120 120),Z1179,Z1179⟩,⟨(R u121 Z2119 121),(R Z6805 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2949 57),Z7442,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4236,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1358,(R (R Z5516 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2247,Z6941,Z2247,Z2247⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7646 u40 40),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z890 u50 50),(R Z4608 u120 120),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨Z1712,(R Z5813 u120 120),Z1712,Z1712⟩,⟨(R u114 Z2606 114),Z7110,(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨Z225,Z3677,Z225,Z225⟩,⟨Z1082,(R Z5094 u91 91),Z1082,Z1082⟩,⟨Z1951,Z6714,Z1951,Z1951⟩,⟨(R u117 (R u114 Z2784 114) 117),Z7270,(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R Z462 u14 14),Z3868,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5351 u32 32) u96 96),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u110 Z2163 110),Z6846,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u57 Z3001 57),(R Z7474 u40 40),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4333 u91 91),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5591 u32 32) u96 96) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2276,Z6977,Z2276,Z2276⟩,⟨(R Z3235 u64 64),(R Z7691 u40 40),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3506,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z940,(R (R (R Z4924 u15 15) u32 32) u96 96),Z940,Z940⟩,⟨(R Z1788 u39 39),Z6112,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2660 u113 113),Z7132,(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3737,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1117,Z5136,Z1117,Z1117⟩,⟨(R u103 Z2007 103),Z6740,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 (R u103 Z2846 103) 117),Z7351,(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨Z532,Z3935,Z532,Z532⟩,⟨Z1291,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1291,Z1291⟩,⟨Z2193,Z6886,Z2193,Z2193⟩,⟨Z3072,(R Z7538 u64 64),Z3072,Z3072⟩⟩,⟨⟨Z734,(R (R Z4423 u32 32) u96 96),Z734,Z734⟩,⟨Z1485,(R (R Z5620 u32 32) u96 96),Z1485,Z1485⟩,⟨(R Z2319 u46 46),(R Z7022 u40 40),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3312 u96 96) u120 120),(R Z7740 u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3579,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R (R (R Z4989 u15 15) u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1834 4),Z6405,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u114 Z2706 114),(R Z7171 u64 64),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3792,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1155,(R (R Z5238 u32 32) u96 96),Z1155,Z1155⟩,⟨(R u103 Z2029 103),(R Z6778 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u57 Z2927 57),(R Z7410 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4142,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1325,(R Z5479 u91 91),Z1325,Z1325⟩,⟨Z2224,Z6907,Z2224,Z2224⟩,⟨Z3096,(R Z7596 u64 64),Z3096,Z3096⟩⟩,⟨⟨Z750,(R (R (R Z4443 u32 32) u96 96) u112 112),Z750,Z750⟩,⟨(R u78 Z1532 78),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R u110 Z2395 110) u112 112),Z7051,(R (R u110 Z2395 110) u112 112),(R (R u110 Z2395 110) u112 112)⟩,⟨Z3352,(R Z7802 u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3417,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4478,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5705,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7084,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3639,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),(R Z5054 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6565 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2744 117),Z7236,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3837,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1186,(R (R Z5323 u91 91) u120 120),Z1186,Z1186⟩,⟨(R u121 Z2126 121),Z6818,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2956 57),Z7451,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4264 u32 32) u96 96),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1367,(R (R Z5520 u32 32) u96 96),Z1367,Z1367⟩,⟨Z2254,(R Z6953 u40 40),Z2254,Z2254⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7661 u40 40),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3472,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u114 Z899 114),(R (R Z4660 u112 112) u120 120),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1736 u50 50),Z5835,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7115,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R Z249 u14 14),Z3712,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1093,(R (R Z5115 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u110 Z1959 110),Z6721,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u117 Z2788 117),Z7285,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z472 78),Z3876,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u57 Z1242 57),(R Z5378 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2169 110),(R Z6857 u40 40),(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u57 Z3011 57),Z7481,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4359 u91 91),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1445 u91 91) u96 96),(R (R Z5596 u32 32) u96 96),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R Z2289 u112 112),Z6990,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3245,Z7703,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3540,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z956,(R (R Z4963 u15 15) u91 91),Z956,Z956⟩,⟨(R u103 Z1797 103),Z6185,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2666,Z7143,Z2666,Z2666⟩⟩,⟨⟨Z310,Z3750,Z310,Z310⟩,⟨Z1123,Z5190,Z1123,Z1123⟩,⟨(R u103 Z2011 103),(R Z6747 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z2881 u64 64),(R Z7369 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4070 u15 15) u32 32) u96 96),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1302,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1302,Z1302⟩,⟨Z2198,Z6892,Z2198,Z2198⟩,⟨(R Z3077 u64 64),(R (R Z7556 u40 40) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z738,(R (R Z4431 u32 32) u96 96),Z738,Z738⟩,⟨Z1497,(R (R Z5624 u32 32) u96 96),Z1497,Z1497⟩,⟨(R u110 Z2328 110),(R Z7035 u64 64),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7754 u40 40),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3585,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R Z5020 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),(R Z6489 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z7189,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3797,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1161,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1161,Z1161⟩,⟨Z2083,Z6782,Z2083,Z2083⟩,⟨(R u121 Z2931 121),Z7420,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4174 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1330,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1330,Z1330⟩,⟨Z2233,Z6915,Z2233,Z2233⟩,⟨Z3100,(R Z7617 u64 64),Z3100,Z3100⟩⟩,⟨⟨Z754,(R (R Z4452 u32 32) u96 96),Z754,Z754⟩,⟨(R u78 Z1536 78),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2407,(R Z7062 u40 40),Z2407,Z2407⟩,⟨Z3359,(R Z7817 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3424,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),Z4554,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5788,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7095,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),Z3645,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),(R (R Z5060 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1917 117),(R Z6628 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R Z2752 u113 113) 117),Z7246,(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3854,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1198,(R (R Z5342 u32 32) u96 96),Z1198,Z1198⟩,⟨Z2140,Z6824,Z2140,Z2140⟩,⟨(R u121 Z2976 121),(R Z7460 u64 64),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z637,Z4275,Z637,Z637⟩,⟨Z1403,Z5564,Z1403,Z1403⟩,⟨Z2261,Z6961,Z2261,Z2261⟩,⟨(R u110 Z3198 110),(R Z7673 u40 40),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3491,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u114 Z908 114),Z4699,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u114 Z1744 114),(R Z5871 u120 120),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2634,Z7119,Z2634,Z2634⟩⟩,⟨⟨(R u78 Z256 78),Z3722,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1104,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1104,Z1104⟩,⟨(R u110 Z1965 110),(R Z6730 u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u53 Z2808 53),(R Z7301 u40 40),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z490,Z3880,Z490,Z490⟩,⟨(R u121 Z1268 121),(R (R Z5399 u112 112) u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2176,(R Z6868 u64 64),Z2176,Z2176⟩,⟨(R u57 Z3015 57),(R Z7488 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R (R Z4371 u32 32) u96 96),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1455,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1455,Z1455⟩,⟨(R Z2293 u112 112),(R Z7000 u64 64),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3257,(R Z7717 u64 64),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3548,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R Z968 u91 91),(R (R (R Z4979 u15 15) u32 32) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1805,(R Z6292 u64 64),Z1805,Z1805⟩,⟨Z2675,Z7153,Z2675,Z2675⟩⟩,⟨⟨Z321,Z3760,Z321,Z321⟩,⟨Z1127,(R Z5214 u91 91),Z1127,Z1127⟩,⟨(R u103 Z2018 103),Z6756,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u57 Z2914 57),(R Z7386 u40 40),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4094 u15 15) u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1311,(R Z5445 u91 91),Z1311,Z1311⟩,⟨Z2213,Z6896,Z2213,Z2213⟩,⟨Z3086,Z7568,Z3086,Z3086⟩⟩,⟨⟨Z742,(R (R Z4435 u32 32) u96 96),Z742,Z742⟩,⟨Z1505,(R (R Z5629 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u110 (R u78 Z2381 78) 110),Z7040,(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3323,(R Z7767 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3593,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R Z5028 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z6501,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2727 53),(R Z7196 u40 40),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3803,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1166,(R Z5281 u120 120),Z1166,Z1166⟩,⟨(R u57 Z2095 57),(R Z6787 u40 40),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2937 121),Z7426,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4196 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1338,(R (R Z5505 u91 91) u120 120),Z1338,Z1338⟩,⟨Z2237,(R Z6931 u64 64),Z2237,Z2237⟩,⟨Z3104,(R Z7631 u64 64),Z3104,Z3104⟩⟩,⟨⟨Z758,(R (R Z4457 u32 32) u96 96),Z758,Z758⟩,⟨(R u78 Z1546 78),(R (R Z5651 u32 32) u96 96),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2439,Z7069,Z2439,Z2439⟩,⟨Z3376,(R Z7832 u64 64),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z7848 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z783 u15 15) u32 32),(R (R Z4462 u32 32) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1568,Z5677,Z1568,Z1568⟩,⟨(R u103 Z2444 103),Z7074,(R u103 Z2444 103),(R u103 Z2444 103)⟩⟩,⟨⟨(R u68 Z169 68),Z3603,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),(R (R (R Z5038 u15 15) u112 112) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1879 53),Z6533,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2735 53),(R Z7214 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3827,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1176,(R (R Z5294 u112 112) u120 120),Z1176,Z1176⟩,⟨(R u121 Z2112 121),Z6798,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7433 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩,⟨⟨Z618,Z4206,Z618,Z618⟩,⟨Z1346,(R (R Z5512 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2242,Z6938,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3441,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z887 u50 50),Z4590,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u65 Z1700 65),(R (R Z5798 u112 112) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u114 Z2601 114),Z7107,(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u65 Z214 65),Z3672,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6685 u64 64),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u53 Z2761 53),(R Z7264 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z450,Z3862,Z450,Z450⟩,⟨(R Z1229 u96 96),(R (R (R Z5348 u32 32) u96 96) u120 120),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2159 u46 46),Z6837,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2982 121),(R Z7468 u40 40),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z681 78),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1420 u32 32),(R (R Z5588 u32 32) u96 96),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2270,Z6974,Z2270,Z2270⟩,⟨(R Z3232 u64 64),(R Z7681 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z932,Z4727,Z932,Z932⟩,⟨Z1760,(R Z6028 u64 64),Z1760,Z1760⟩,⟨Z2648,(R Z7127 u64 64),Z2648,Z2648⟩⟩,⟨⟨Z277,Z3732,Z277,Z277⟩,⟨Z1114,(R (R Z5126 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1973,Z6735,Z1973,Z1973⟩,⟨(R u117 Z2843 117),(R Z7337 u40 40),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z518 u15 15),Z3885,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1282 u91 91),(R Z5429 u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2186,(R Z6882 u64 64),Z2186,Z2186⟩,⟨(R u121 Z3037 121),Z7520,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4411,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1474,(R (R Z5616 u32 32) u96 96),Z1474,Z1474⟩,⟨Z2313,(R Z7016 u40 40),Z2313,Z2313⟩,⟨Z3263,(R Z7726 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3574,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4986 u15 15) u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1827 4),(R Z6348 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u114 Z2695 114),Z7165,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,⟨Z1137,(R Z5228 u112 112),Z1137,Z1137⟩,⟨(R u103 Z2026 103),Z6767,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 Z2921 57),Z7403,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4138 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1317,(R Z5476 u91 91),Z1317,Z1317⟩,⟨Z2221,Z6902,Z2221,Z2221⟩,⟨Z3092,(R Z7577 u64 64),Z3092,Z3092⟩⟩,⟨⟨Z747,(R (R Z4440 u32 32) u96 96),Z747,Z747⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R (R Z5635 u32 32) u96 96) u112 112),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u110 (R u78 Z2392 78) 110),Z7046,(R u110 (R u78 Z2392 78) 110),(R u110 (R u78 Z2392 78) 110)⟩,⟨Z3339,Z7794,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z4466 u32 32) u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1595,(R Z5691 u112 112),Z1595,Z1595⟩,⟨(R Z2450 u112 112),Z7080,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u68 Z173 68),Z3633,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R Z5050 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z6549,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z7230,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3831,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1180,Z5304,Z1180,Z1180⟩,⟨(R u121 Z2121 121),Z6806,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2950 57),(R Z7443 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4261 u32 32) u96 96),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1363,(R (R (R Z5517 u32 32) u96 96) u120 120),Z1363,Z1363⟩,⟨Z2248,Z6944,Z2248,Z2248⟩,⟨Z3158,Z7647,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3469,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z892,Z4611,Z892,Z892⟩,⟨Z1723,(R (R Z5819 u112 112) u120 120),Z1723,Z1723⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7111,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨Z228,Z3707,Z228,Z228⟩,⟨Z1087,(R Z5101 u91 91),Z1087,Z1087⟩,⟨(R u110 Z1952 110),Z6716,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7278 u40 40),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨Z464,Z3873,Z464,Z464⟩,⟨(R (R Z1234 u96 96) u120 120),Z5354,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2164,(R Z6847 u64 64),Z2164,Z2164⟩,⟨(R u57 Z3002 57),(R Z7476 u40 40),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R Z4334 u91 91),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1442 u91 91) u96 96),(R (R Z5593 u32 32) u96 96),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2278,Z6980,Z2278,Z2278⟩,⟨Z3237,Z7692,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3531,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z941,(R (R (R Z4939 u15 15) u32 32) u96 96),Z941,Z941⟩,⟨Z1789,Z6129,Z1789,Z1789⟩,⟨(R Z2661 u113 113),Z7135,(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R Z304 u39 39),Z3738,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1118,(R Z5153 u120 120),Z1118,Z1118⟩,⟨(R u103 Z2008 103),(R Z6742 u40 40),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2847 117),(R Z7352 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z540 u91 91),Z3963,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1294,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1294,Z1294⟩,⟨Z2194,Z6888,Z2194,Z2194⟩,⟨(R Z3073 u64 64),(R Z7540 u40 40),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z735,(R (R Z4424 u32 32) u96 96),Z735,Z735⟩,⟨Z1487,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1487,Z1487⟩,⟨(R Z2320 u46 46),(R Z7025 u40 40),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7742 u40 40),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3581,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4990 u15 15) u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),Z6409,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2707 114),(R Z7172 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3793,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1157,(R (R Z5239 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u103 Z2057 103),Z6779,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u57 Z2928 57),Z7415,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4154,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1326,(R (R Z5484 u91 91) u120 120),Z1326,Z1326⟩,⟨Z2225,Z6909,Z2225,Z2225⟩,⟨Z3097,Z7602,Z3097,Z3097⟩⟩,⟨⟨Z751,(R (R (R Z4444 u32 32) u96 96) u112 112),Z751,Z751⟩,⟨Z1533,(R (R Z5644 u32 32) u96 96),Z1533,Z1533⟩,⟨Z2401,(R Z7052 u64 64),Z2401,Z2401⟩,⟨Z3353,(R Z7803 u40 40),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3418,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4498 u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5759,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z7089 u40 40),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3641,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),(R Z5056 u15 15),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z6568 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u117 Z2745 117),(R Z7237 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3839,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1189,(R (R Z5327 u32 32) u96 96),Z1189,Z1189⟩,⟨(R u121 Z2128 121),Z6821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2973 121),(R Z7452 u64 64),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4266,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1394,(R Z5555 u120 120),Z1394,Z1394⟩,⟨Z2255,Z6957,Z2255,Z2255⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7666 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3473,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z901,(R Z4663 u112 112),Z901,Z901⟩,⟨(R Z1737 u50 50),Z5837,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7116,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R Z250 u14 14),Z3713,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1098,(R (R Z5117 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u110 Z1961 110),Z6723,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u117 Z2789 117),(R Z7286 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,⟨(R u57 Z1248 57),Z5382,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2173 110),(R Z6862 u64 64),(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u57 Z3012 57),(R Z7482 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4364 u91 91),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1446 u96 96),(R (R Z5597 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2290 u112 112),(R Z6991 u64 64),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3246,(R Z7704 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3543,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z964 u91 91),(R (R (R Z4966 u15 15) u32 32) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1799,Z6193,Z1799,Z1799⟩,⟨Z2671,(R Z7144 u64 64),Z2671,Z2671⟩⟩,⟨⟨Z315,Z3756,Z315,Z315⟩,⟨Z1124,(R (R Z5195 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u103 Z2012 103),Z6749,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7377 u40 40),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4071 u15 15) u32 32) u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1305,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1305,Z1305⟩,⟨Z2207,Z6893,Z2207,Z2207⟩,⟨Z3083,(R Z7560 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z739,(R (R Z4432 u32 32) u96 96),Z739,Z739⟩,⟨Z1498,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1498,Z1498⟩,⟨Z2347,(R Z7036 u64 64),Z2347,Z2347⟩,⟨Z3317,(R Z7757 u40 40),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3586,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R Z5021 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),(R Z6491 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2724 53),Z7190,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3799,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1163,(R (R Z5244 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u57 Z2086 57),Z6783,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),Z7421,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4178,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1335,(R (R Z5492 u91 91) u112 112),Z1335,Z1335⟩,⟨Z2234,(R Z6916 u64 64),Z2234,Z2234⟩,⟨Z3101,(R Z7621 u40 40),Z3101,Z3101⟩⟩,⟨⟨Z755,(R (R (R Z4453 u32 32) u96 96) u120 120),Z755,Z755⟩,⟨(R u78 Z1543 78),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2413,Z7066,Z2413,Z2413⟩,⟨Z3372,(R Z7821 u40 40),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5791,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7097,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z207 65),Z3647,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),Z5071,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,(R Z6652 u64 64),Z1924,Z1924⟩,⟨Z2753,(R Z7247 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z430 65),Z3858,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1203 u32 32),(R (R Z5343 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2151,Z6827,Z2151,Z2151⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7461,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z639,(R Z4298 u120 120),Z639,Z639⟩,⟨Z1404,(R (R Z5568 u112 112) u120 120),Z1404,Z1404⟩,⟨Z2264,Z6969,Z2264,Z2264⟩,⟨(R u110 Z3200 110),(R Z7675 u40 40),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3493,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z911,(R Z4714 u120 120),Z911,Z911⟩,⟨(R u114 Z1746 114),Z5872,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2635,Z7120,Z2635,Z2635⟩⟩,⟨⟨(R u78 Z262 78),Z3725,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1105,(R (R Z5122 u32 32) u96 96),Z1105,Z1105⟩,⟨Z1966,Z6731,Z1966,Z1966⟩,⟨(R u53 Z2810 53),Z7305,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z493,Z3881,Z493,Z493⟩,⟨(R u121 Z1270 121),(R Z5414 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,(R Z6869 u40 40),Z2177,Z2177⟩,⟨(R u121 Z3026 121),Z7501,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R (R Z4372 u32 32) u96 96),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨Z1469,(R (R Z5612 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2294 u112 112),(R Z7003 u40 40),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3258,(R Z7718 u40 40),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3550,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z969 u91 91),(R (R (R Z4981 u15 15) u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u103 Z1808 103),Z6301,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2683,(R Z7157 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u103 Z322 103),Z3761,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1128,(R (R Z5215 u91 91) u112 112),Z1128,Z1128⟩,⟨(R u103 Z2021 103),(R Z6758 u40 40),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2916 57),(R (R Z7387 u40 40) u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4102 u15 15),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1312,(R (R Z5447 u91 91) u112 112),Z1312,Z1312⟩,⟨Z2216,Z6898,Z2216,Z2216⟩,⟨Z3087,(R Z7572 u40 40),Z3087,Z3087⟩⟩,⟨⟨Z743,(R (R Z4436 u32 32) u96 96),Z743,Z743⟩,⟨Z1507,(R (R Z5630 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u110 Z2382 110),Z7041,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3325,(R Z7768 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3594,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),(R (R Z5029 u15 15) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z6513,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z7197,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3805,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1167,Z5283,Z1167,Z1167⟩,⟨(R u57 Z2097 57),Z6788,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2938 121),Z7427,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4201 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1339,(R Z5507 u91 91),Z1339,Z1339⟩,⟨Z2238,Z6932,Z2238,Z2238⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7632 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4458 u32 32) u96 96),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R Z1548 u96 96),(R (R Z5652 u32 32) u96 96),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2440,Z7070,Z2440,Z2440⟩,⟨Z3378,(R (R Z7836 u40 40) u64 64),Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z4463 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1571,Z5678,Z1571,Z1571⟩,⟨(R u103 Z2445 103),Z7075,(R u103 Z2445 103),(R u103 Z2445 103)⟩⟩,⟨⟨(R u68 Z170 68),Z3613,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),(R (R Z5040 u15 15) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),Z6537,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2736 53),Z7225,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z384,Z3828,Z384,Z384⟩,⟨Z1177,(R Z5296 u112 112),Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z6800 u40 40),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2946,Z7436,Z2946,Z2946⟩⟩,⟨⟨Z619,Z4220,Z619,Z619⟩,⟨Z1347,(R (R Z5513 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2243,Z6939,Z2243,Z2243⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7644,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3443,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z888 u50 50),(R Z4594 u112 112),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u65 Z1703 65),(R Z5800 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u114 Z2602 114),Z7108,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u65 Z218 65),Z3674,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1070,(R Z5090 u91 91),Z1070,Z1070⟩,⟨(R Z1949 u46 46),(R Z6708 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2762 53),Z7265,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z456,Z3863,Z456,Z456⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z5349 u32 32) u96 96),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R Z2161 u46 46),(R Z6838 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2999,Z7472,Z2999,Z2999⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),(R Z4322 u91 91),(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1435,(R (R Z5589 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2271,Z6975,Z2271,Z2271⟩,⟨(R Z3233 u64 64),(R Z7686 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3503,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z935,(R (R (R Z4908 u15 15) u32 32) u96 96),Z935,Z935⟩,⟨Z1765,Z6061,Z1765,Z1765⟩,⟨Z2649,Z7128,Z2649,Z2649⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨Z1115,(R Z5131 u112 112),Z1115,Z1115⟩,⟨(R u103 Z2004 103),Z6736,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7342 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,⟨Z1288,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1288,Z1288⟩,⟨Z2189,(R Z6883 u64 64),Z2189,Z2189⟩,⟨(R u121 Z3039 121),(R Z7525 u40 40),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z732,(R (R Z4421 u32 32) u96 96),Z732,Z732⟩,⟨Z1475,(R (R Z5617 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2316 u46 46),Z7020,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3291,(R Z7731 u64 64),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3575,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R (R (R (R Z4987 u15 15) u32 32) u96 96) u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1828 4),Z6361,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u114 Z2696 114),(R Z7166 u64 64),(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3787,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1146,(R (R Z5235 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u103 Z2027 103),(R Z6773 u40 40),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u57 Z2922 57),(R Z7405 u40 40),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4139 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1319,(R (R Z5477 u91 91) u120 120),Z1319,Z1319⟩,⟨Z2222,Z6905,Z2222,Z2222⟩,⟨Z3094,Z7586,Z3094,Z3094⟩⟩,⟨⟨Z748,(R (R (R Z4441 u32 32) u96 96) u112 112),Z748,Z748⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R (R Z5636 u32 32) u96 96) u112 112),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R u110 (R u78 Z2393 78) 110),(R Z7047 u40 40),(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨Z3341,(R Z7795 u64 64),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3413,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,(R (R Z4467 u32 32) u96 96),Z811,Z811⟩,⟨Z1599,Z5701,Z1599,Z1599⟩,⟨Z2461,(R Z7081 u64 64),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z174 68),Z3635,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),(R (R Z5052 u15 15) u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1905 117),Z6557,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2741 117),(R Z7232 u40 40),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1181,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨(R u121 Z2123 121),Z6810,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2952 57),(R Z7447 u40 40),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z627 78),(R (R Z4262 u32 32) u96 96),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1364,(R (R Z5518 u32 32) u96 96),Z1364,Z1364⟩,⟨Z2249,(R Z6945 u64 64),Z2249,Z2249⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7651 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3470,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,(R Z4622 u112 112),Z895,Z895⟩,⟨Z1734,(R Z5821 u112 112),Z1734,Z1734⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7112 u40 40),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨Z232,Z3708,Z232,Z232⟩,⟨Z1088,(R (R Z5102 u32 32) u96 96),Z1088,Z1088⟩,⟨Z1954,Z6719,Z1954,Z1954⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7281 u40 40),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z465 u14 14),Z3874,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1235,(R Z5356 u112 112),Z1235,Z1235⟩,⟨Z2166,(R Z6850 u40 40),Z2166,Z2166⟩,⟨(R u57 Z3003 57),(R Z7477 u40 40),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R (R Z4342 u91 91) u112 112),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R (R Z1443 u91 91) u96 96),(R (R (R Z5594 u32 32) u96 96) u120 120),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2282,(R Z6981 u64 64),Z2282,Z2282⟩,⟨Z3243,Z7695,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3536,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z947,(R (R (R (R Z4953 u15 15) u32 32) u91 91) u96 96),Z947,Z947⟩,⟨(R Z1790 u39 39),Z6164,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2663 u113 113),(R Z7136 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z3739,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨Z1119,Z5155,Z1119,Z1119⟩,⟨(R u103 Z2009 103),Z6743,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7361 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z541,(R Z4049 u15 15),Z541,Z541⟩,⟨Z1299,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1299,Z1299⟩,⟨Z2196,Z6889,Z2196,Z2196⟩,⟨(R Z3074 u64 64),(R Z7551 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z736,(R (R Z4429 u32 32) u96 96),Z736,Z736⟩,⟨Z1495,(R (R Z5622 u32 32) u96 96),Z1495,Z1495⟩,⟨(R u110 Z2322 110),(R (R Z7026 u40 40) u64 64),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7747 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3582,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R (R Z5017 u15 15) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),(R Z6448 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2717 u120 120),(R Z7182 u40 40),(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),Z3794,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1158,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1158,Z1158⟩,⟨(R u103 Z2060 103),Z6780,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u57 Z2929 57),Z7416,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4158,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1328,(R Z5485 u91 91),Z1328,Z1328⟩,⟨Z2228,Z6910,Z2228,Z2228⟩,⟨Z3098,Z7603,Z3098,Z3098⟩⟩,⟨⟨Z752,(R (R Z4449 u32 32) u96 96),Z752,Z752⟩,⟨(R u78 Z1534 78),(R (R Z5645 u32 32) u96 96),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2402,Z7053,Z2402,Z2402⟩,⟨Z3355,(R (R Z7807 u40 40) u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3420,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),Z4502,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1603 u96 96),(R Z5772 u112 112),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z7093,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3642,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),(R Z5058 u91 91),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6597 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2749 117),Z7240,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3840,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1192,(R Z5336 u120 120),Z1192,Z1192⟩,⟨Z2131,Z6822,Z2131,Z2131⟩,⟨(R u121 (R u114 Z2974 114) 121),(R Z7455 u40 40),(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4268,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1396,Z5557,Z1396,Z1396⟩,⟨Z2256,(R Z6958 u64 64),Z2256,Z2256⟩,⟨(R Z3183 u46 46),(R Z7667 u40 40),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨(R u114 Z903 114),(R Z4666 u112 112),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R Z1738 u50 50),(R (R Z5848 u112 112) u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨Z2613,(R Z7117 u64 64),Z2613,Z2613⟩⟩,⟨⟨Z251,Z3718,Z251,Z251⟩,⟨Z1100,(R (R Z5118 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1963,(R Z6725 u40 40),Z1963,Z1963⟩,⟨Z2806,(R Z7292 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z478 78),Z3878,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1250 57),(R Z5386 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u110 Z2174 110),(R Z6863 u40 40),(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u57 Z3013 57),Z7486,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4369 u32 32) u96 96),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨Z1447,(R (R Z5608 u32 32) u96 96),Z1447,Z1447⟩,⟨(R Z2291 u112 112),(R Z6995 u40 40),(R Z2291 u112 112),(R Z2291 u112 112)⟩,⟨Z3247,(R Z7706 u40 40),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3546,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z966,(R Z4970 u15 15),Z966,Z966⟩,⟨(R u103 Z1802 103),(R Z6232 u64 64),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2672,(R Z7146 u40 40),Z2672,Z2672⟩⟩,⟨⟨(R u103 Z316 103),Z3758,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1125,(R Z5204 u120 120),Z1125,Z1125⟩,⟨(R u103 Z2013 103),Z6752,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7382 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨Z546,(R (R (R Z4072 u15 15) u32 32) u96 96),Z546,Z546⟩,⟨Z1309,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1309,Z1309⟩,⟨Z2210,Z6894,Z2210,Z2210⟩,⟨Z3084,(R Z7566 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z740,(R (R Z4433 u32 32) u96 96),Z740,Z740⟩,⟨Z1499,(R (R Z5627 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u110 Z2379 110),Z7037,(R u110 Z2379 110),(R u110 Z2379 110)⟩,⟨Z3319,(R (R Z7758 u40 40) u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3589,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),(R (R Z5022 u15 15) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),(R Z6492 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2725 53),Z7191,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3800,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1164,(R (R Z5245 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u57 Z2089 57),Z6785,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2934 121),(R Z7422 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4182,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1336,(R (R Z5493 u91 91) u112 112),Z1336,Z1336⟩,⟨Z2235,Z6917,Z2235,Z2235⟩,⟨Z3102,(R (R Z7622 u40 40) u64 64),Z3102,Z3102⟩⟩,⟨⟨Z756,(R (R (R Z4454 u32 32) u96 96) u120 120),Z756,Z756⟩,⟨Z1544,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1544,Z1544⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z7067 u64 64),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3373,(R (R Z7822 u40 40) u64 64),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3427,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z859 u113 113),(R Z4574 u120 120),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u65 Z1689 65),(R Z5792 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 Z2598 114),(R Z7101 u40 40),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u65 Z208 65),Z3649,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),Z5072,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1931,(R (R Z6669 u40 40) u64 64),Z1931,Z1931⟩,⟨(R u53 Z2755 53),(R Z7251 u40 40),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3859,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u32 32),(R (R Z5344 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2152,(R Z6828 u64 64),Z2152,Z2152⟩,⟨(R u121 Z2979 121),(R Z7462 u40 40),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z641,Z4302,Z641,Z641⟩,⟨Z1409,(R Z5570 u112 112),Z1409,Z1409⟩,⟨Z2266,(R Z6970 u64 64),Z2266,Z2266⟩,⟨(R u110 Z3204 110),(R Z7676 u40 40),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3495,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z917,(R Z4718 u120 120),Z917,Z917⟩,⟨(R u114 Z1750 114),Z5914,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨Z2639,(R Z7122 u40 40),Z2639,Z2639⟩⟩,⟨⟨(R u78 Z263 78),Z3726,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1107,(R (R (R Z5123 u32 32) u96 96) u120 120),Z1107,Z1107⟩,⟨(R u110 Z1967 110),Z6732,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u53 Z2817 53),(R Z7306 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z514 u15 15),Z3882,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1271 121),Z5417,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2178,(R Z6871 u40 40),Z2178,Z2178⟩,⟨(R u121 Z3027 121),Z7510,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4394 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨Z1471,(R (R (R Z5613 u32 32) u96 96) u120 120),Z1471,Z1471⟩,⟨Z2295,Z7007,Z2295,Z2295⟩,⟨Z3259,(R Z7720 u40 40),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3564,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z970,(R (R (R Z4982 u15 15) u32 32) u96 96),Z970,Z970⟩,⟨Z1815,Z6305,Z1815,Z1815⟩,⟨Z2684,(R Z7158 u40 40),Z2684,Z2684⟩⟩,⟨⟨(R u103 Z323 103),Z3762,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1129,(R (R Z5218 u91 91) u120 120),Z1129,Z1129⟩,⟨(R u103 Z2023 103),Z6762,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u57 Z2917 57),(R Z7396 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4108 u15 15) u120 120),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1313,(R Z5452 u91 91),Z1313,Z1313⟩,⟨Z2217,Z6899,Z2217,Z2217⟩,⟨Z3088,Z7573,Z3088,Z3088⟩⟩,⟨⟨Z744,(R (R Z4437 u32 32) u96 96),Z744,Z744⟩,⟨Z1509,(R (R Z5631 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u110 (R u78 Z2383 78) 110),Z7042,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨Z3327,(R (R Z7786 u40 40) u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3596,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),(R (R Z5032 u15 15) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z6528,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z7200,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3806,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1169,(R Z5288 u120 120),Z1169,Z1169⟩,⟨(R u57 Z2099 57),Z6790,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2940 121),(R Z7428 u40 40),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4202 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1340,(R Z5508 u91 91),Z1340,Z1340⟩,⟨Z2239,Z6933,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7635,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4459 u32 32) u96 96),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1553,(R Z5665 u112 112),Z1553,Z1553⟩,⟨(R u103 Z2441 103),Z7071,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3380,(R (R Z7841 u40 40) u64 64),Z3380,Z3380⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38795 ok38795)
