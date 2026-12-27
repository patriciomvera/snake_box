import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33596 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3293455) (lf 155659) (lf 155659)) (node (lf 3959775243) (lf 138553901154406) (lf 3959775243) (lf 3959775243)) (node (lf 14698520779) (lf 1022413882771505178) (lf 14698520779) (lf 14698520779)) (node (lf 8781695141208057757862) (lf 114359276273686) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214731791) (lf 3195205) (lf 2214731791) (lf 2214731791)) (node (lf 62125695688749) (lf 100067638165556) (lf 62125695688749) (lf 62125695688749)) (node (lf 1080987069898653896) (lf 124809065988152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1941613) (lf 96768029491236) (lf 1941613) (lf 1941613))) (node (node (lf 3825410069) (lf 3539315) (lf 3825410069) (lf 3825410069)) (node (lf 105015642742935) (lf 9298140900131284402234) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454570648) (lf 720652909951582220) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 974931) (lf 12751192120) (lf 974931) (lf 974931))) (node (node (lf 55528357437477) (lf 139650057355316) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 9298194964217533874272) (lf 4765294659) (lf 4765294659)) (node (lf 139652943790294) (lf 6051252713483388846100) (lf 139652943790294) (lf 139652943790294)) (lf 136905708437736))) (node (node (node (lf 598033) (lf 3195163) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 9297969755648862617644) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827885064449117683724) (lf 1022431475360464928) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404901) (lf 118757591285786) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879587985) (lf 3211601) (lf 11879587985) (lf 11879587985)) (node (lf 16174686353) (lf 126455917625396) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 15235268670) (lf 1761367) (lf 1761367)) (node (lf 15906676941) (lf 120957285662756) (lf 15906676941) (lf 15906676941))) (node (node (lf 1270046982567772170) (lf 3359103) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94300641405253634983526424) (lf 8486529206778466173004) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 104576584825607806998102042) (lf 9395732492) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1859795) (lf 12751192124) (lf 1859795) (lf 1859795))) (node (node (lf 1026919682631049378) (lf 119859250413626) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713432342723) (lf 1022439170599796748) (lf 112713432342723) (lf 112713432342723)) (node (lf 123710025212113) (lf 855765297222058004) (lf 123710025212113) (lf 123710025212113)) (lf 68727329235005))) (node (node (node (lf 9597722763) (lf 3440941) (lf 9597722763) (lf 9597722763)) (node (lf 1062946280693907596) (lf 126455380754476) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132676) (lf 1022435873675477028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063144) (lf 96767761055776) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 12013756563) (lf 3318163) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 102266795671606) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1022435876628267088) (lf 135804250415255) (lf 135804250415255)) (node (lf 909359) (lf 107763280150566) (lf 909359) (lf 909359))) (node (node (lf 10805747853) (lf 125355869110316) (lf 10805747853) (lf 10805747853)) (node (lf 1126002723126591642) (lf 136354072559706) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1567320846489067610) (lf 84671925010446) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16443547829) (lf 118760007204926) (lf 16443547829) (lf 16443547829))) (node (node (lf 127005875298467) (lf 139651667968076) (lf 127005875298467) (lf 127005875298467)) (node (lf 126457260597442) (lf 16845488142) (lf 126457260597442) (lf 126457260597442)) (node (lf 843875) (lf 114359142055956) (lf 843875) (lf 843875)) (lf 115457101795695841518534718))) (node (node (node (lf 11610988683) (lf 3227961) (lf 11610988683) (lf 11610988683)) (node (lf 105015240155303) (lf 9371756733043346669614) (lf 105015240155303) (lf 105015240155303)) (node (lf 7583965261) (lf 11141079078) (lf 7583965261) (lf 7583965261)) (node (lf 109412288176133264657432618) (lf 107762877497376) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777044238889312274) (lf 3309929) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1098977826827436180) (lf 9298276005921082507318) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526426882073) (lf 16846143582) (lf 66526426882073) (lf 66526426882073)) (node (lf 132507191877809) (lf 114361021104176) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1319065) (lf 131953073193006) (lf 1319065) (lf 1319065)) (node (lf 12819292335) (lf 138555109113976) (lf 12819292335) (lf 12819292335)) (node (lf 6510338135) (lf 999877188910546958) (lf 6510338135) (lf 6510338135)) (node (lf 16712130743) (lf 122059079008326) (lf 16712130743) (lf 16712130743))) (node (node (lf 7046832169) (lf 123159932829786) (lf 7046832169) (lf 7046832169)) (node (lf 14027399367) (lf 1022407285433204758) (lf 14027399367) (lf 14027399367)) (node (lf 9003074085041039229124) (lf 96767089967126) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 3227925) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 138555109113976) (lf 11611234443) (lf 11611234443)) (node (lf 981896882577490058) (lf 1130525562596212762) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 62129454243941) (lf 122055857782806) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288473613) (lf 3162439) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 8264979113515059462196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1080987069898621072) (lf 811064) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584194605) (lf 1044925280483213348) (lf 7584194605) (lf 7584194605))) (node (node (lf 5973155865) (lf 3424633) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974220161190) (lf 9372080998813587701818) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 8191093036038052151308) (lf 1794139) (lf 1794139)) (node (lf 111830139851395718072385586) (lf 13288128568) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10773348927599102173218) (lf 117659958689846) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13356277955) (lf 1022401787203895308) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051105) (lf 7674566191972782178324) (lf 53332690051105) (lf 53332690051105)) (lf 136905574121688))) (node (node (node (lf 1253521) (lf 3211553) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651620) (lf 102266124582956) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121510062301387) (lf 1130525562998865952) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803303) (lf 738678303577374752) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 3178841) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 8412697181293080428596) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 1022438074846249028) (lf 48934106488855) (lf 48934106488855)) (node (lf 15906480301) (lf 8560081975002093977638) (lf 15906480301) (lf 15906480301))) (node (node (lf 12550627475) (lf 3473791) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399003) (lf 8855473095452583051340) (lf 34638710399003) (lf 34638710399003)) (node (lf 122610245001371) (lf 8560181039900245147660) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007157) (lf 13288128572) (lf 2007157) (lf 2007157))) (node (node (lf 56628540153895) (lf 131953878499386) (lf 56628540153895) (lf 56628540153895)) (node (lf 112163609419970) (lf 16845471756) (lf 112163609419970) (lf 112163609419970)) (node (lf 123710025113761) (lf 1044916484390191124) (lf 123710025113761) (lf 123710025113761)) (lf 14020088513050138345532))) (node (node (node (lf 10403045515) (lf 3408175) (lf 10403045515) (lf 10403045515)) (node (lf 26941189349391) (lf 139649520484396) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854107422429315212) (lf 15235055652) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052578913616040) (lf 936836688792453152) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1243022086067363858) (lf 3490145) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 33538930286629) (lf 9371783759039157452854) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976533143) (lf 1044959922079203408) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114718439) (lf 118758396592166) (lf 17114718439) (lf 17114718439))) (node (node (lf 87971266199692) (lf 138550008840236) (lf 87971266199692) (lf 87971266199692)) (node (lf 68723570860077) (lf 131956428636256) (lf 68723570860077) (lf 68723570860077)) (node (lf 139103053766861) (lf 720654009731645454) (lf 139103053766861) (lf 139103053766861)) (node (lf 8121147495) (lf 7674737355146901635140) (lf 8121147495) (lf 8121147495))) (node (node (lf 1035927981128999074) (lf 1867876) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1646665) (lf 1022413882368851988) (lf 1646665) (lf 1646665)) (node (lf 1892579) (lf 84672461881366) (lf 1892579) (lf 1892579)) (lf 1148555360443678910))) (node (node (node (lf 13758505101) (lf 3391803) (lf 13758505101) (lf 13758505101)) (node (lf 131404458762415) (lf 112161863598126) (lf 131404458762415) (lf 131404458762415)) (node (lf 62128917192781) (lf 1022425978875985968) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941707) (lf 8191291205416773091360) (lf 1941707) (lf 1941707))) (node (node (lf 118209782145171) (lf 3457387) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772796967) (lf 8412634134196832010298) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900403601495359512) (lf 639588116927201292) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 132506789224625) (lf 122057602613296) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1843361) (lf 100067638165556) (lf 1843361) (lf 1843361)) (node (lf 140200551866551) (lf 9371927891819419615318) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451415) (lf 108861181181966) (lf 69825364451415) (lf 69825364451415)) (node (lf 16577781975) (lf 120960238452816) (lf 16577781975) (lf 16577781975))) (node (node (lf 15637749927) (lf 136354072559706) (lf 15637749927) (lf 15637749927)) (node (lf 14564270277) (lf 1022425977131155478) (lf 14564270277) (lf 14564270277)) (node (lf 9003074083391570215076) (lf 972859988790149142) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260681)))) (node (node (node (node (lf 1335435) (lf 3162391) (lf 1335435) (lf 1335435)) (node (lf 12550758563) (lf 95669054717996) (lf 12550758563) (lf 12550758563)) (node (lf 51132458688581) (lf 1022407286104293408) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642341) (lf 91269800181786) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5436219409) (lf 3375437) (lf 5436219409) (lf 5436219409)) (node (lf 11879702697) (lf 112162266251316) (lf 11879702697) (lf 11879702697)) (node (lf 6107586627) (lf 124807723647036) (lf 6107586627) (lf 6107586627)) (node (lf 8389501005) (lf 990882084149493796) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877015) (lf 3219847) (lf 14563877015) (lf 14563877015)) (node (lf 9076653868811560468630) (lf 125358016593996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 792710504258076684) (lf 51133398278219) (lf 51133398278219)) (node (lf 2007251) (lf 14496235576) (lf 2007251) (lf 2007251))) (node (node (lf 125906229436579) (lf 126456051843126) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 1022413881831981068) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800657) (lf 738671706507608084) (lf 53332555800657) (lf 53332555800657)) (lf 1007707))) (node (node (node (lf 1646745) (lf 3227941) (lf 1646745) (lf 1646745)) (node (lf 95119232770189) (lf 9371783753541599313964) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 10738425888) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 747685502832132128) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5570256915) (lf 3293529) (lf 5570256915) (lf 5570256915)) (node (lf 12282405043) (lf 8486529193584326639668) (lf 12282405043) (lf 12282405043)) (node (lf 122610110882003) (lf 1022431477910601798) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523751535) (lf 11140530214) (lf 8523751535) (lf 8523751535))) (node (node (lf 14698373275) (lf 98967589650476) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 125358687682646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224362949183415074970) (lf 118756651761676) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 8389566565) (lf 14496235580) (lf 8389566565) (lf 8389566565))) (node (node (lf 10847144907794660253730) (lf 1671244) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 125358017413317) (lf 1022407284896333838) (lf 125358017413317) (lf 125358017413317)) (node (lf 123709622460577) (lf 972858889278554132) (lf 123709622460577) (lf 123709622460577)) (lf 139105000128732))) (node (node (node (lf 13624369291) (lf 3244337) (lf 13624369291) (lf 13624369291)) (node (lf 25841409253391) (lf 8855464070661142249516) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436399631) (lf 1022424878693253158) (lf 5436399631) (lf 5436399631)) (node (lf 892971) (lf 10737877024) (lf 892971) (lf 892971))) (node (node (lf 10268876947) (lf 3424613) (lf 10268876947) (lf 10268876947)) (node (lf 93091568025198314593337380) (lf 119858981978166) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076798002144061571222) (lf 1022439175700070488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1974385) (lf 1044931877552980016) (lf 1974385) (lf 1974385))) (node (node (lf 120957017686156) (lf 102266258800686) (lf 120957017686156) (lf 120957017686156)) (node (lf 1564735) (lf 131956697071716) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 87970459942926) (lf 15101305037) (lf 15101305037)) (node (lf 8523800663) (lf 120959433146436) (lf 8523800663) (lf 8523800663))) (node (node (lf 2751782949) (lf 2064508) (lf 2751782949) (lf 2751782949)) (node (lf 7047028807) (lf 1022431474555158548) (lf 7047028807) (lf 7047028807)) (node (lf 57731139018789) (lf 7969714098252183502870) (lf 57731139018789) (lf 57731139018789)) (lf 3162371))) (node (node (node (lf 3154255887) (lf 3522875) (lf 3154255887) (lf 3154255887)) (node (lf 131404458745999) (lf 119858445107246) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553901350691461164236816) (lf 1130525564072607792) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958091) (lf 120957017227296) (lf 1958091) (lf 1958091))) (node (node (lf 117659959230615) (lf 3408241) (lf 117659959230615) (lf 117659959230615)) (node (lf 31339772698647) (lf 123157785346106) (lf 31339772698647) (lf 31339772698647)) (node (lf 136904298930391) (lf 7969633027961332547596) (lf 136904298930391) (lf 136904298930391)) (node (lf 1085498367919390896) (lf 114354578489400) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (node (lf 12819243169) (lf 9372081014206750490710) (lf 12819243169) (lf 12819243169)) (node (lf 140202833862875) (lf 120955809267726) (lf 140202833862875) (lf 140202833862875)) (node (lf 66527500640313) (lf 122060286967896) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1044931881915957412) (lf 126458870415456) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15638143177) (lf 1022439171270885398) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798886) (lf 990874387568099350) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195149)))) (node (node (node (node (lf 1597603) (lf 3293463) (lf 1597603) (lf 1597603)) (node (lf 33538124898341) (lf 98967589650476) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 124805307662368) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 999883785980313626) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14026940559) (lf 3359055) (lf 14026940559) (lf 14026940559)) (node (lf 11879686289) (lf 117659824472116) (lf 11879686289) (lf 11879686289)) (node (lf 14430134419) (lf 124809334456380) (lf 14430134419) (lf 14430134419)) (node (lf 16980517101) (lf 108862657576996) (lf 16980517101) (lf 16980517101))) (node (node (lf 972865490711134356) (lf 3441021) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 66524279119913) (lf 139651667968076) (lf 66524279119913) (lf 66524279119913)) (node (lf 50033349713947) (lf 9395699724) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023635) (lf 15570108472) (lf 2023635) (lf 2023635))) (node (node (lf 125906229502117) (lf 139650191573046) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459208065542299714) (lf 1022425976460066828) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 12986944728738600517712) (lf 90169885884436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 2056411))) (node (node (node (lf 1006739467) (lf 3227943) (lf 1006739467) (lf 1006739467)) (node (lf 130303739076749) (lf 117659287601196) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 124805576097828) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899561) (lf 8191102054232423186464) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161191059) (lf 3440987) (lf 14161191059) (lf 14161191059)) (node (lf 12550856883) (lf 8855473082258443518004) (lf 12550856883) (lf 12550856883)) (node (lf 135804653084887) (lf 1130525565549002822) (lf 135804653084887) (lf 135804653084887)) (node (lf 909415) (lf 7674701309857208188966) (lf 909415) (lf 909415))) (node (node (lf 14832378011) (lf 1409068) (lf 14832378011) (lf 14832378011)) (node (lf 105015911211163) (lf 123159932829786) (lf 105015911211163) (lf 105015911211163)) (node (lf 68725987057755) (lf 5903624714399380570126) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114405) (lf 15570108476) (lf 16712114405) (lf 16712114405))) (node (node (lf 127005338443943) (lf 125358016593996) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504451858498) (lf 1022431474152505358) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1013431976714698912) (lf 7969849205141493235732) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 14093884496544902529118))) (node (node (node (lf 1206988890464952330) (lf 3424567) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 91277957943849737030778894) (lf 6862999539014284247086) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12322920488879407054862) (lf 1130525563401519142) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 909355) (lf 7674728328156437577760) (lf 909355) (lf 909355))) (node (node (lf 1237015) (lf 3408231) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 9150548930943806783542) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777753) (lf 1044959922884509788) (lf 1777753) (lf 1777753)) (node (lf 111225344864161882050265136) (lf 11811651632) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 158336117121048) (lf 119858445107246) (lf 158336117121048) (lf 158336117121048)) (node (lf 69823216672815) (lf 136354877866086) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 7674638246268285353998) (lf 1826911) (lf 1826911)) (node (lf 7986667575) (lf 8117540278809540624454) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288670245) (lf 131955757547606) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 1044959918052671508) (lf 5973352521) (lf 5973352521)) (node (lf 130307766132901) (lf 738672806287671318) (lf 130307766132901) (lf 130307766132901)) (lf 3293443))) (node (node (node (lf 95667176464522) (lf 3309885) (lf 95667176464522) (lf 95667176464522)) (node (lf 8781505959783715651726) (lf 131953073193006) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709085556881) (lf 15234203704) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056395) (lf 91270471270436) (lf 2056395) (lf 2056395))) (node (node (lf 2214797335) (lf 3359091) (lf 2214797335) (lf 2214797335)) (node (lf 93696104730988573316399126) (lf 138550948364346) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930377) (lf 81373255860236) (lf 136904298930377) (lf 136904298930377)) (node (lf 958563) (lf 127550328635448) (lf 958563) (lf 958563))) (node (node (lf 11476983971) (lf 126455917625396) (lf 11476983971) (lf 11476983971)) (node (lf 12752126112) (lf 9372081016405773746266) (lf 12752126112) (lf 12752126112)) (node (lf 123160269373654) (lf 675621311724306452) (lf 123160269373654) (lf 123160269373654)) (node (lf 13872496543862660726840) (lf 127558247841886) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3154468899) (lf 136354743648356) (lf 3154468899) (lf 3154468899)) (node (lf 745547) (lf 15234940950) (lf 745547) (lf 745547)) (node (lf 128108608413863) (lf 104463671476246) (lf 128108608413863) (lf 128108608413863)) (lf 3326221))))) (node (node (node (node (node (lf 286731) (lf 3326223) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 136355548954736) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 124804905009178) (lf 13758980235) (lf 13758980235)) (node (lf 9076843046387410583718) (lf 118757322850326) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 3288473615) (lf 3227973) (lf 3288473615) (lf 3288473615)) (node (lf 62125695688721) (lf 8486322028001467220020) (lf 62125695688721) (lf 62125695688721)) (node (lf 1008921229187940496) (lf 124809334456376) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584194661) (lf 90163980468260) (lf 7584194661) (lf 7584194661))) (node (node (lf 5972893717) (lf 3252619) (lf 5972893717) (lf 5972893717)) (node (lf 135802505322663) (lf 9298167921729048674362) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117012018962432152) (lf 7674566187574735667212) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 974899) (lf 13153894456) (lf 974899) (lf 974899))) (node (node (lf 55528894341157) (lf 102266795671606) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 1022395190134030348) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 720657307998093332) (lf 1843297) (lf 1843297)) (lf 136905708437720))) (node (node (node (lf 598041) (lf 3244315) (lf 598041) (lf 598041)) (node (lf 33538124849165) (lf 9371756731943835041836) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114947084) (lf 1022435873407041568) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835916005) (lf 120956614574106) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14027071633) (lf 3260753) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 131953475846196) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 48934106587207) (lf 16845881406) (lf 48934106587207) (lf 48934106587207)) (node (lf 15906676909) (lf 122056797306916) (lf 15906676909) (lf 15906676909))) (node (node (lf 1270064574753816586) (lf 3383707) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11511308765289750265880) (lf 8855464088253328293964) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 122610379350219) (lf 104463000387596) (lf 122610379350219) (lf 122610379350219)) (node (lf 1859763) (lf 999906875724562492) (lf 1859763) (lf 1859763))) (node (node (lf 1026919682631073957) (lf 123157785346106) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 125907571876035) (lf 1130525561656688652) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212065) (lf 936830091722686484) (lf 123710025212065) (lf 123710025212065)) (lf 14020088513050675347548))) (node (node (node (lf 10403029131) (lf 3457325) (lf 10403029131) (lf 10403029131)) (node (lf 1062944631225090188) (lf 131952938975276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 1022438072698765348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8855486620552901755048) (lf 87964957212704) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14161240211) (lf 3375457) (lf 14161240211) (lf 14161240211)) (node (lf 6863008549520194945170) (lf 8043618185729653817398) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631495) (lf 1022438075651555408) (lf 122609976631495) (lf 122609976631495)) (node (lf 16175194343) (lf 8191291208715307974694) (lf 16175194343) (lf 16175194343))) (node (node (lf 14832378005) (lf 126455380754476) (lf 14832378005) (lf 14832378005)) (node (lf 9224227823600260169882) (lf 138553095848026) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890977997) (lf 6125039686479826386958) (lf 123709890977997) (lf 123709890977997)) (node (lf 1135043461982748852) (lf 120959030493246) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 127005875364007) (lf 1753174) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 1022399588717477908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 811075) (lf 120956211920916) (lf 811075) (lf 811075)) (lf 140204310257855))) (node (node (node (lf 13758472331) (lf 3277113) (lf 13758472331) (lf 13758472331)) (node (lf 97318524477583) (lf 9297978763947629002798) (lf 97318524477583) (lf 97318524477583)) (node (lf 7584096337) (lf 16845684774) (lf 7584096337) (lf 7584096337)) (node (lf 1958125) (lf 7674737335355692335136) (lf 1958125) (lf 1958125))) (node (node (lf 1252047979033067543) (lf 3359083) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1098977826827436180) (lf 9372062982216054931510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769417) (lf 15571116136) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507057856721) (lf 118759067680816) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15100813465) (lf 136351119769646) (lf 15100813465) (lf 15100813465)) (node (lf 17114325175) (lf 139654889193596) (lf 17114325175) (lf 17114325175)) (node (lf 69825498701911) (lf 9529950222) (lf 69825498701911) (lf 69825498701911)) (node (lf 17114783975) (lf 127556637229126) (lf 17114783975) (lf 17114783975))) (node (node (lf 7046897705) (lf 125358956118106) (lf 7046897705) (lf 7046897705)) (node (lf 14564270279) (lf 1022413882503069718) (lf 14564270279) (lf 14564270279)) (node (lf 9003074085041039229092) (lf 82467399073814) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178761)))) (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 11745452195) (lf 139654620758136) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 1044959918455324698) (lf 1679437) (lf 1679437)) (node (lf 66527500755045) (lf 127553416003606) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957261) (lf 3211591) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 8412553066105004310580) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855446076609772716176) (lf 1859640) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389501029) (lf 11006312484) (lf 8389501029) (lf 8389501029))) (node (node (lf 84628054252200188107210772) (lf 3449251) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1107989974220161174) (lf 117661435084876) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 52233044189267) (lf 90169349013516) (lf 52233044189267) (lf 52233044189267)) (node (lf 2023669) (lf 999913472794427448) (lf 2023669) (lf 2023669))) (node (node (lf 10773348927599370633253) (lf 119858981978166) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 13624713411) (lf 1022405085738827788) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 7969714097152671875092) (lf 53332690018385) (lf 53332690018385)) (lf 2056315))) (node (node (node (lf 1384593) (lf 3244321) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 8264979109117012951084) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1044959918857977888) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 738678303845810208) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1812111379) (lf 3211609) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 8855419039062914973748) (lf 3959873587) (lf 3959873587)) (node (lf 52232641372183) (lf 1044959921273897028) (lf 52232641372183) (lf 52232641372183)) (node (lf 9298240007367613317292) (lf 96768163708966) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14698111123) (lf 3506559) (lf 14698111123) (lf 14698111123)) (node (lf 33539064422427) (lf 9150621000632472748108) (lf 33539064422427) (lf 33539064422427)) (node (lf 9224371956933029675210) (lf 108861046964236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389599349) (lf 999913472794427452) (lf 8389599349) (lf 8389599349))) (node (node (lf 30239724199971) (lf 136351925076026) (lf 30239724199971) (lf 30239724199971)) (node (lf 1026932878649893058) (lf 1022398488803180558) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709890961617) (lf 9932570644) (lf 123709890961617) (lf 123709890961617)) (lf 114852565098911132447113276))) (node (node (node (lf 11476787339) (lf 3440943) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 8412697176895033917484) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 11006861348) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909421) (lf 972865486348288032) (lf 909421) (lf 909421))) (node (node (lf 151734215417874) (lf 3514795) (lf 151734215417874) (lf 151734215417874)) (node (lf 33538930286613) (lf 112162400469046) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804653068439) (lf 15235416144) (lf 135804653068439) (lf 135804653068439)) (node (lf 16040911023) (lf 8191345251910836518950) (lf 16040911023) (lf 16040911023))) (node (node (lf 120957017735316) (lf 139649520484396) (lf 120957017735316) (lf 120957017735316)) (node (lf 68723570810925) (lf 136354475212896) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853197) (lf 7674566188674247294990) (lf 14832853197) (lf 14832853197)) (node (lf 8121147479) (lf 8560181070686570725444) (lf 8121147479) (lf 8121147479))) (node (node (lf 1035927981531660455) (lf 1884262) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 4899528773) (lf 124804502323220) (lf 4899528773) (lf 4899528773)) (node (lf 1859779) (lf 720658407509721110) (lf 1859779) (lf 1859779)) (lf 1148555360443547838))) (node (node (node (lf 13758734477) (lf 3440955) (lf 13758734477) (lf 13758734477)) (node (lf 131403519221903) (lf 8412634127599762243630) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418129) (lf 1022431476434206768) (lf 62127843418129) (lf 62127843418129)) (node (lf 1941675) (lf 8560226086891635212320) (lf 1941675) (lf 1941675))) (node (node (lf 100065759912082) (lf 3539307) (lf 100065759912082) (lf 100065759912082)) (node (lf 34638441930791) (lf 8855355991966666555450) (lf 34638441930791) (lf 34638441930791)) (node (lf 103972048137830297584074776) (lf 7231763265011608305676) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1085498367919587536) (lf 127555160834096) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15100813465) (lf 102266661453876) (lf 15100813465) (lf 15100813465)) (node (lf 140200551866543) (lf 9298167937122211463254) (lf 140200551866543) (lf 140200551866543)) (node (lf 8523604059) (lf 8117504219226196017166) (lf 8523604059) (lf 8523604059)) (node (lf 16577781943) (lf 122059750096976) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879653541) (lf 138553095848026) (lf 11879653541) (lf 11879653541)) (node (lf 15638012101) (lf 1022431474689376278) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 999881586957025302) (lf 1892455) (lf 1892455)) (lf 3293449)))) (node (node (node (node (lf 1597579) (lf 3211543) (lf 1597579) (lf 1597579)) (node (lf 12550758539) (lf 6715425585324827770924) (lf 12550758539) (lf 12550758539)) (node (lf 42336231399437) (lf 1022408385615937568) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 96767358402586) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9731956877) (lf 3391821) (lf 9731956877) (lf 9731956877)) (node (lf 11879702673) (lf 8265060178308352278580) (lf 11879702673) (lf 11879702673)) (node (lf 6107586579) (lf 124807857881148) (lf 6107586579) (lf 6107586579)) (node (lf 8389500973) (lf 999889283538452516) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805780629) (lf 3375485) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136309) (lf 126457528238156) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278171) (lf 8191147079233580695564) (lf 51133398278171) (lf 51133398278171)) (node (lf 2007219) (lf 999920069864292408) (lf 2007219) (lf 2007219))) (node (node (lf 99517413531813) (lf 131953610063926) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161633475) (lf 124803965452300) (lf 14161633475) (lf 14161633475)) (node (lf 53332555800609) (lf 7010501419716539875348) (lf 53332555800609) (lf 53332555800609)) (lf 1007675))) (node (node (node (lf 1646761) (lf 3260709) (lf 1646761) (lf 1646761)) (node (lf 97318390243469) (lf 112161729380396) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 16845635616) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 7231871362397781671968) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10134659219) (lf 3342681) (lf 10134659219) (lf 10134659219)) (node (lf 12550840499) (lf 8855464075059188760628) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 1022435875957178438) (lf 119311441748167) (lf 119311441748167)) (node (lf 925807) (lf 972868784883204134) (lf 925807) (lf 925807))) (node (node (lf 981886983751221386) (lf 100067101294636) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 94905178124557991190806554) (lf 131955757547606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9224371956382669815962) (lf 120955675049996) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389566517) (lf 14764703804) (lf 8389566517) (lf 8389566517))) (node (node (lf 10847144912192706764834) (lf 117661435084876) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 1013431976714764496) (lf 990873288056471572) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139105000063196))) (node (node (node (lf 7453250302387237781643) (lf 3260721) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34637770743823) (lf 8855473077860397006892) (lf 34637770743823) (lf 34637770743823)) (node (lf 6376005647) (lf 1022431475763118118) (lf 6376005647) (lf 6376005647)) (node (lf 909411) (lf 891800691847692320) (lf 909411) (lf 909411))) (node (node (lf 12147925139) (lf 3457381) (lf 12147925139) (lf 12147925139)) (node (lf 93091568007182266614972436) (lf 131953610063926) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9076770979996205891734) (lf 1044959922616074328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 62129454063665) (lf 11811618864) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1318945) (lf 112161863598126) (lf 1318945) (lf 1318945)) (node (lf 34638576148527) (lf 136354743648356) (lf 34638576148527) (lf 34638576148527)) (node (lf 16980386013) (lf 90169483231246) (lf 16980386013) (lf 16980386013)) (node (lf 8523800631) (lf 8117504250012521594950) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288670247) (lf 2080894) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 1022435872601735188) (lf 5436416069) (lf 5436416069)) (node (lf 107598678076773038304280644) (lf 8191075027137100775446) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195139))) (node (node (node (lf 1215997189231337482) (lf 3195197) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 7010555477762724118670) (lf 123156980039726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 123709085556937) (lf 1044959919931719728) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958059) (lf 122056528871456) (lf 1958059) (lf 1958059))) (node (node (lf 117659959222418) (lf 3441009) (lf 117659959222418) (lf 117659959222418)) (node (lf 34638307581975) (lf 125356808634426) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622509721) (lf 8117206980551277395980) (lf 123709622509721) (lf 123709622509721)) (node (lf 1085498367650955440) (lf 118753161871416) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 11208532131) (lf 119858847760436) (lf 11208532131) (lf 11208532131)) (node (lf 12752126112) (lf 8412724223781565628506) (lf 12752126112) (lf 12752126112)) (node (lf 140202833862871) (lf 122055320911886) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872496543863466164312) (lf 127557845188696) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1400875) (lf 136354475212896) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1130525562327777302) (lf 1663051) (lf 1663051)) (node (lf 108203214782563297027211302) (lf 10066821142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244301)))) (node (node (node (node (lf 106663500726410) (lf 3326231) (lf 106663500726410) (lf 106663500726410)) (node (lf 33538124898317) (lf 8264952087519248678956) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132727140365) (lf 1022421579755667488) (lf 51132727140365) (lf 51132727140365)) (node (lf 66528037642281) (lf 10335256602) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10805715085) (lf 3440975) (lf 10805715085) (lf 10805715085)) (node (lf 16174686381) (lf 119858847760436) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 127558583386172) (lf 14698569923) (lf 14698569923)) (node (lf 16175177933) (lf 8191291207615796346916) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269787) (lf 3473789) (lf 1269787) (lf 1269787)) (node (lf 66524279119897) (lf 8486466156383682871372) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357961290) (lf 855760899175579660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023603) (lf 882809985133166652) (lf 2023603) (lf 2023603))) (node (node (lf 810742502202319010) (lf 112162668904506) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 11953940561512800755778) (lf 1022431474018287628) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 12986944728738600517664) (lf 91269397528596) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 2056379))) (node (node (node (lf 1812045835) (lf 3260711) (lf 1812045835) (lf 1812045835)) (node (lf 792728653582860428) (lf 119858310889516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306155323533) (lf 1022424878559035428) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 8560036935707285307424) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 10403111059) (lf 3473755) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 9150620987438333214772) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881943) (lf 1044959921408114758) (lf 122610110881943) (lf 122610110881943)) (node (lf 7449927727) (lf 7969849215037097885734) (lf 7449927727) (lf 7449927727))) (node (node (lf 10403094669) (lf 117659287601196) (lf 10403094669) (lf 10403094669)) (node (lf 1126004372998078634) (lf 125358956118106) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718605901) (lf 81373390077966) (lf 68725718605901) (lf 68725718605901)) (node (lf 16712114357) (lf 107764890763326) (lf 16712114357) (lf 16712114357))) (node (node (lf 127005875314855) (lf 126457528238156) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023060679) (lf 1022435872199081998) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976446263456) (lf 104463537258516) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14093884496544902529086))) (node (node (node (lf 1207006482650996746) (lf 3473719) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 97318524510375) (lf 98967723868206) (lf 97318524510375) (lf 97318524510375)) (node (lf 1712209) (lf 1044959919260631078) (lf 1712209) (lf 1712209)) (node (lf 811083) (lf 7969876233336327274528) (lf 811083) (lf 811083))) (node (node (lf 47832446984211) (lf 3424615) (lf 47832446984211) (lf 47832446984211)) (node (lf 99517749035156) (lf 9298167919530025418806) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348809) (lf 15235514460) (lf 53332287348809) (lf 53332287348809)) (node (lf 13577312605488510795824) (lf 104465416306736) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 158336117121040) (lf 123156980039726) (lf 158336117121040) (lf 158336117121040)) (node (lf 12819325111) (lf 138553901154406) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034775) (lf 96766553096206) (lf 53332690034775) (lf 53332690034775)) (node (lf 17114800375) (lf 118760544075846) (lf 17114800375) (lf 17114800375))) (node (node (lf 3825541157) (lf 136353804124246) (lf 3825541157) (lf 3825541157)) (node (lf 7047094345) (lf 15234924564) (lf 7047094345) (lf 7047094345)) (node (lf 134705812644005) (lf 90170020102166) (lf 134705812644005) (lf 134705812644005)) (lf 3416479))) (node (node (node (lf 11678122127) (lf 3350935) (lf 11678122127) (lf 11678122127)) (node (lf 8781505959783715618958) (lf 136351119769646) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132505178579089) (lf 124807320944696) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 792723698129174564) (lf 2056363) (lf 2056363))) (node (node (lf 3825410071) (lf 3391859) (lf 3825410071) (lf 3825410071)) (node (lf 105015642841255) (lf 139650460008506) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 7969669056758351577100) (lf 136904298930329) (lf 136904298930329)) (node (lf 958547) (lf 491576) (lf 958547) (lf 958547))) (node (node (lf 12013854883) (lf 131953475846196) (lf 12013854883) (lf 12013854883)) (node (lf 12752126112) (lf 8486529217773582450784) (lf 12752126112) (lf 12752126112)) (node (lf 1144037465621479638) (lf 675621311992741908) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 136905775456473)) (node (node (lf 3959808043) (lf 138553766936676) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 10067337238) (lf 6107521091) (lf 6107521091)) (node (lf 131407143297191) (lf 107762206408726) (lf 131407143297191) (lf 131407143297191)) (lf 3162383))))) (node (node (node (node (node (lf 548875) (lf 3178773) (lf 548875) (lf 548875)) (node (lf 11611234467) (lf 138554572243056) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 1022431474957811738) (lf 14698504387) (lf 14698504387)) (node (lf 9076870067985174806694) (lf 8191345243114743496726) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957263) (lf 3260741) (lf 5435957263) (lf 5435957263)) (node (lf 62125695672361) (lf 9371765743541136310324) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080978823225868432) (lf 138003608223800) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8389533805) (lf 855774093315080228) (lf 8389533805) (lf 8389533805))) (node (node (lf 3825475609) (lf 3375481) (lf 3825475609) (lf 3825475609)) (node (lf 135802505322647) (lf 8855464078357723643962) (lf 135802505322647) (lf 135802505322647)) (node (lf 9150593986187843141784) (lf 8191075021639542636556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 811091) (lf 972886377069330488) (lf 811091) (lf 811091))) (node (node (lf 10773132750418941878306) (lf 112162400469046) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 5570601027) (lf 1022398488668962828) (lf 5570601027) (lf 5570601027)) (node (lf 53332690051161) (lf 720657308266528788) (lf 53332690051161) (lf 53332690051161)) (lf 1121531563521933528))) (node (node (node (lf 598057) (lf 3277083) (lf 598057) (lf 598057)) (node (lf 59927477723173) (lf 100067101294636) (lf 59927477723173) (lf 59927477723173)) (node (lf 100344827939109294114897932) (lf 1022438072430329888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608659657) (lf 122056126218266) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 14027202705) (lf 3342673) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 136351522422836) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 1022425980218163268) (lf 52232775721031) (lf 52232775721031)) (node (lf 16980484301) (lf 127554355527716) (lf 16980484301) (lf 16980484301))) (node (node (lf 1270064576834265106) (lf 3408255) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 11511308765289616048152) (lf 9150611993433217990732) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122610379350171) (lf 107761535320076) (lf 122610379350171) (lf 122610379350171)) (node (lf 1728691) (lf 13153894460) (lf 1728691) (lf 1728691))) (node (node (lf 1368103) (lf 125356808634426) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1044959917515800588) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179345) (lf 972858889278521364) (lf 123710025179345) (lf 123710025179345)) (lf 14020088513050675347516))) (node (node (node (lf 11476770955) (lf 3522861) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693858444) (lf 136350985551916) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 1044959919126413348) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150634525732254580904) (lf 882793492458700832) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7748434236364146507923) (lf 3408225) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9150422830154240180278) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 1022439175163199568) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114734831) (lf 114360350015526) (lf 17114734831) (lf 17114734831))) (node (node (lf 14832377997) (lf 131952938975276) (lf 14832377997) (lf 14832377997)) (node (lf 33539064504365) (lf 125359358771296) (lf 33539064504365) (lf 33539064504365)) (node (lf 139103322218715) (lf 6493974567954688507918) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023543) (lf 122058542137406) (lf 2023543) (lf 2023543))) (node (node (lf 819750800968704162) (lf 1785946) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 126458200129735) (lf 1022405086275698708) (lf 126458200129735) (lf 126458200129735)) (node (lf 811043) (lf 122055723565076) (lf 811043) (lf 811043)) (lf 140203773386943))) (node (node (node (lf 112711552835723) (lf 3309881) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403519221927) (lf 9371765740242601426990) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 124806381371440) (lf 7583965201) (lf 7583965201)) (node (lf 1941731) (lf 8560181050895361425440) (lf 1941731) (lf 1941731))) (node (node (lf 118207768879251) (lf 3391851) (lf 118207768879251) (lf 118207768879251)) (node (lf 134152566636692) (lf 9372080996614564446262) (lf 134152566636692) (lf 134152566636692)) (node (lf 66526963769369) (lf 5903597691702104670220) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507057856689) (lf 8191345257408394657840) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1319057) (lf 138550143057966) (lf 1319057) (lf 1319057)) (node (lf 17114325167) (lf 8265123247394833252438) (lf 17114325167) (lf 17114325167)) (node (lf 8523620447) (lf 104463134605326) (lf 8523620447) (lf 8523620447)) (node (lf 17114783959) (lf 118761215164496) (lf 17114783959) (lf 17114783959))) (node (node (lf 11342766245) (lf 126458467762266) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 124804636540950) (lf 15638012103) (lf 15638012103)) (node (lf 8707908163813707907236) (lf 891795194289520662) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211529)))) (node (node (node (node (lf 1161964990027153418) (lf 3293461) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 12550791339) (lf 139654889193596) (lf 12550791339) (lf 12550791339)) (node (lf 51132727140427) (lf 15234973722) (lf 51132727140427) (lf 51132727140427)) (node (lf 66528037642343) (lf 87971265249306) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 3260743) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 8855274923874838855732) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1007672) (lf 1728595) (lf 1728595)) (node (lf 7315693645) (lf 855774093315112996) (lf 7315693645) (lf 7315693645))) (node (node (lf 10268893333) (lf 3473785) (lf 10268893333) (lf 10268893333)) (node (lf 1107986125593821334) (lf 119860458373196) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52233044189259) (lf 7969741114352389636108) (lf 52233044189259) (lf 52233044189259)) (node (lf 2056437) (lf 13959299128) (lf 2056437) (lf 2056437))) (node (node (lf 99517413499043) (lf 123157516910646) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161584323) (lf 1022407284762116108) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 8191075026037589147668) (lf 53332690018337) (lf 53332690018337)) (lf 1024123))) (node (node (node (lf 1646737) (lf 3277089) (lf 1646737) (lf 1646737)) (node (lf 97318390292645) (lf 8855274919476792344620) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 10738229280) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404841) (lf 8191093047033168429088) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3422724115) (lf 3227993) (lf 3422724115) (lf 3422724115)) (node (lf 3691405347) (lf 8855446060660679245876) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151174) (lf 15235317828) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1957999) (lf 936839987327336486) (lf 1957999) (lf 1957999))) (node (node (lf 12550627467) (lf 3539327) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665770) (lf 119861129461846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675162) (lf 114358605185036) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8121131109) (lf 13959299132) (lf 8121131109) (lf 8121131109))) (node (node (lf 56628540203047) (lf 138550948364346) (lf 56628540203047) (lf 56628540203047)) (node (lf 125357748953282) (lf 1022399588314824718) (lf 125357748953282) (lf 125357748953282)) (node (lf 123709890961569) (lf 855765297222090772) (lf 123709890961569) (lf 123709890961569)) (lf 1139548161054703836))) (node (node (node (lf 13624270987) (lf 3457327) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 8855419034664868462636) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436432399) (lf 1022413883576811558) (lf 5436432399) (lf 5436432399)) (node (lf 893027) (lf 999887084515164192) (lf 893027) (lf 893027))) (node (node (lf 1243022086067363858) (lf 3375461) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 31339638464533) (lf 8412634131997808754742) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571270) (lf 16846028880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114718383) (lf 122056931524646) (lf 17114718383) (lf 17114718383))) (node (node (lf 120957017735308) (lf 98967723868206) (lf 120957017735308) (lf 120957017735308)) (node (lf 1423171021246464044) (lf 138553498501216) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 16980353243) (lf 7969714093854136991758) (lf 16980353243) (lf 16980353243)) (node (lf 8121147447) (lf 8560226106682844512324) (lf 8121147447) (lf 8121147447))) (node (node (lf 1035927981531652258) (lf 1966192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436416071) (lf 124804502355988) (lf 5436416071) (lf 5436416071)) (node (lf 1859747) (lf 7231844335302459260950) (lf 1859747) (lf 1859747)) (lf 1148555359906676926))) (node (node (node (lf 918828891648401546) (lf 3473723) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015105904783) (lf 8855355985369596788782) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192777) (lf 1022435874480783408) (lf 62128917192777) (lf 62128917192777)) (node (lf 1958115) (lf 114359947362336) (lf 1958115) (lf 1958115))) (node (node (lf 117657945956498) (lf 3285391) (lf 117657945956498) (lf 117657945956498)) (node (lf 34638441930775) (lf 117660227125306) (lf 34638441930775) (lf 34638441930775)) (node (lf 12691900407449987383320) (lf 7305550241306580729868) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 1085498367919587504) (lf 104457765879864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15100813457) (lf 112162266251316) (lf 15100813457) (lf 15100813457)) (node (lf 140200551833775) (lf 9371954913417183887446) (lf 140200551833775) (lf 140200551833775)) (node (lf 8523604055) (lf 114358739402766) (lf 8523604055) (lf 8523604055)) (node (lf 16577650871) (lf 127557308317776) (lf 16577650871) (lf 16577650871))) (node (node (lf 15637749925) (lf 139652607492186) (lf 15637749925) (lf 15637749925)) (node (lf 14564335817) (lf 1022435872735952918) (lf 14564335817) (lf 14564335817)) (node (lf 57731273252903) (lf 10066788374) (lf 57731273252903) (lf 57731273252903)) (lf 3326217)))) (node (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 6862972516324592599178) (lf 6862999537914772619308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458688525) (lf 1022413883174158368) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454227497) (lf 10335223834) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 10805715087) (lf 3457357) (lf 10805715087) (lf 10805715087)) (node (lf 16174686383) (lf 8412634130898297126964) (lf 16174686383) (lf 16174686383)) (node (lf 14698602707) (lf 124808529051708) (lf 14698602707) (lf 14698602707)) (node (lf 7315497005) (lf 11006345252) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877013) (lf 3391869) (lf 14563877013) (lf 14563877013)) (node (lf 66524279136297) (lf 131955086458956) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398212635) (lf 96766418878476) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056439) (lf 14764703800) (lf 2056439) (lf 2056439))) (node (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (node (lf 8338874188302428700867) (lf 124803965485068) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332555735073) (lf 7674584206371291693076) (lf 53332555735073) (lf 53332555735073)) (lf 2072827))) (node (node (node (lf 109962438312080) (lf 3309861) (lf 109962438312080) (lf 109962438312080)) (node (lf 130304007577765) (lf 8043699245025388494892) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 1022408385884373028) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 7674593220167616217120) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10403094675) (lf 3359067) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 9150611980239078457396) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 1022438074980466758) (lf 119311441748119) (lf 119311441748119)) (node (lf 7584210991) (lf 999890383050080294) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805797013) (lf 102266124582956) (lf 10805797013) (lf 10805797013)) (node (lf 105015911276715) (lf 136353804124246) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 122055186694156) (lf 1810525) (lf 1810525)) (node (lf 7852564533) (lf 1044957166320730172) (lf 7852564533) (lf 7852564533))) (node (node (lf 10847144912193109426215) (lf 119860458373196) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 56630687899719) (lf 124804099702798) (lf 56630687899719) (lf 56630687899719)) (node (lf 8302034753247350751392) (lf 999880487445430292) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054703836))) (node (node (node (lf 1155085) (lf 3309873) (lf 1155085) (lf 1155085)) (node (lf 34637770711055) (lf 9298276000423524368428) (lf 34637770711055) (lf 34637770711055)) (node (lf 6375923727) (lf 1022435873809694758) (lf 6375923727) (lf 6375923727)) (node (lf 1007727) (lf 10737909792) (lf 1007727) (lf 1007727))) (node (node (lf 12147957909) (lf 3539301) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 136351656640566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061472918) (lf 15235481688) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13577312605488510992464) (lf 990888681219260464) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 158331889188880) (lf 1425454) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705591) (lf 138553766936676) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980353229) (lf 91268994875406) (lf 16980353229) (lf 16980353229)) (node (lf 7986798679) (lf 8560226107782356140102) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825541159) (lf 119861129461846) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 1022438071625023508) (lf 5973286981) (lf 5973286981)) (node (lf 107598678076773038304280612) (lf 87970996813846) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227907))) (node (node (node (lf 95667176464522) (lf 3244349) (lf 95667176464522) (lf 95667176464522)) (node (lf 8781505959783715651750) (lf 125356003328046) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579145) (lf 15235153968) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859787) (lf 127554087092256) (lf 1859787) (lf 1859787))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 131953878499386) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043081) (lf 78074720927756) (lf 136903762043081) (lf 136903762043081)) (node (lf 1085497268139327664) (lf 120952453562424) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11476967587) (lf 123157382692916) (lf 11476967587) (lf 11476967587)) (node (lf 1556656) (lf 9298167939321234718810) (lf 1556656) (lf 1556656)) (node (lf 140202699612375) (lf 127552879132686) (lf 140202699612375) (lf 140202699612375)) (node (lf 13872496543863466164280) (lf 122060555403356) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3154485291) (lf 138553498501216) (lf 3154485291) (lf 3154485291)) (node (lf 630859) (lf 1044959918186889238) (lf 630859) (lf 630859)) (node (lf 131407277777095) (lf 7674701301061115166742) (lf 131407277777095) (lf 131407277777095)) (lf 3260685)))) (node (node (node (node (lf 204817) (lf 3375385) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 8412526040109193527340) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 1022424878290599968) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807456308923179341512744) (lf 104463939911706) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11879456909) (lf 3457359) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 123157382692916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 1859644) (lf 14698569875) (lf 14698569875)) (node (lf 16175177901) (lf 114360215797796) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738707987) (lf 3506557) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 8855401037858544992332) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357961242) (lf 990868890009960460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056403) (lf 936853181466918972) (lf 2056403) (lf 2056403))) (node (node (lf 1026915284316102818) (lf 1523770) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1459221259681833026) (lf 1022435872064864268) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 12986944728738600452128) (lf 96766955749396) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 2072701))) (node (node (node (lf 1812062219) (lf 3309863) (lf 1812062219) (lf 1812062219)) (node (lf 1062946280693907620) (lf 123156845821996) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121509793800333) (lf 1022425978070679588) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 91270202834976) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 12013723795) (lf 3490139) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 9150666023434607001652) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415303) (lf 15235334214) (lf 135804250415303) (lf 135804250415303)) (node (lf 1040495) (lf 104464745218086) (lf 1040495) (lf 1040495))) (node (node (lf 14832328853) (lf 119858310889516) (lf 14832328853) (lf 14832328853)) (node (lf 1126004372998078618) (lf 126458467762266) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057741) (lf 5903633721598635327502) (lf 68725987057741) (lf 68725987057741)) (node (lf 16980549861) (lf 108864402407486) (lf 16980549861) (lf 16980549861))) (node (node (lf 100617059360931) (lf 136353133035596) (lf 100617059360931) (lf 100617059360931)) (node (lf 127008023044291) (lf 1022438071222370318) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013430876934635680) (lf 107762072190996) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 14093884496544902398014))) (node (node (node (lf 9887797121270329483274) (lf 3178809) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015240155307) (lf 8264952088618760306734) (lf 105015240155307) (lf 105015240155307)) (node (lf 5436448841) (lf 11140882470) (lf 5436448841) (lf 5436448841)) (node (lf 811051) (lf 8191237162221244547104) (lf 811051) (lf 811051))) (node (node (lf 1252030384833749010) (lf 3457383) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 134152566751396) (lf 9150611981338590085174) (lf 134152566751396) (lf 134152566751396)) (node (lf 66526963769431) (lf 16846127196) (lf 66526963769431) (lf 66526963769431)) (node (lf 132507192074449) (lf 107763951239216) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1297089471455625232) (lf 125356003328046) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819325103) (lf 136355548954736) (lf 12819325103) (lf 12819325103)) (node (lf 6510338139) (lf 9529917454) (lf 6510338139) (lf 6510338139)) (node (lf 16712130791) (lf 8191345269503022563398) (lf 16712130791) (lf 16712130791))) (node (node (lf 7046766629) (lf 138552827412566) (lf 7046766629) (lf 7046766629)) (node (lf 7047159881) (lf 16845537300) (lf 7047159881) (lf 7047159881)) (node (lf 128108474179749) (lf 7674593214670058078230) (lf 128108474179749) (lf 128108474179749)) (lf 3514795))) (node (node (node (lf 1187857) (lf 3547567) (lf 1187857) (lf 1187857)) (node (lf 8781505959233624260750) (lf 138550143057966) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 132506252353737) (lf 124807723647032) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 8191147092427720228900) (lf 1663147) (lf 1663147))) (node (node (lf 5972893719) (lf 3424627) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841239) (lf 8412697184591615311930) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454570696) (lf 82472767504396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 958515) (lf 936853181466918968) (lf 958515) (lf 958515))) (node (node (lf 8338730055520019054755) (lf 136351522422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441952) (lf 8855464099248444571744) (lf 1441952) (lf 1441952)) (node (lf 139653010940122) (lf 82473304375316) (lf 139653010940122) (lf 139653010940122)) (lf 136905641238745)) (node (node (lf 3154468875) (lf 139653278580836) (lf 3154468875) (lf 3154468875)) (node (lf 6107521035) (lf 16845553686) (lf 6107521035) (lf 6107521035)) (node (lf 9076870068535266394310) (lf 108861718052886) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211535))))) (node (node (node (node (node (lf 286739) (lf 3195157) (lf 286739) (lf 286739)) (node (lf 12550774955) (lf 139654083887216) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 1022435873004388378) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 120956346138646) (lf 1908841) (lf 1908841))) (node (node (lf 2214731789) (lf 3342661) (lf 2214731789) (lf 2214731789)) (node (lf 11215841098488869093392) (lf 102266661453876) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1080987069898653840) (lf 127558583386168) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584194637) (lf 936838887815708708) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972959257) (lf 3408249) (lf 5972959257) (lf 5972959257)) (node (lf 855784546461073558) (lf 9298276008120105762874) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1117015867454455960) (lf 87970325725196) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 811059) (lf 999907975236206648) (lf 811059) (lf 811059))) (node (node (lf 10773348923201055662114) (lf 1490998) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 5570650179) (lf 1022399588180606988) (lf 5570650179) (lf 5570650179)) (node (lf 53332690051153) (lf 7305631310497920057364) (lf 53332690051153) (lf 53332690051153)) (lf 136905708339416))) (node (node (node (lf 1188989886728962064) (lf 3178785) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 59927477723149) (lf 8043600165833586163756) (lf 59927477723149) (lf 59927477723149)) (node (lf 114912724082885) (lf 1022439171941974048) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608659625) (lf 127553684439066) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 138550545711156) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 1022431477776384068) (lf 52232775720983) (lf 52232775720983)) (node (lf 16980484269) (lf 792724797640802342) (lf 16980484269) (lf 16980484269))) (node (node (lf 1270064576834265098) (lf 3441023) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 1531963) (lf 9298185946023162839116) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 7969885229540465754124) (lf 122610245066907) (lf 122610245066907)) (node (lf 9224480056518695862450) (lf 936857579513495612) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907840344261) (lf 15234859020) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179297) (lf 999880487445397524) (lf 123710025179297) (lf 123710025179297)) (lf 14020088513050675216444))) (node (node (node (lf 13624254603) (lf 3359023) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 138550008840236) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 11006664740) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579047833768) (lf 891800691847659552) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1220629) (lf 3473761) (lf 1220629) (lf 1220629)) (node (lf 33538930286643) (lf 9297996782744185028662) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 1130525566220091472) (lf 118211661586583) (lf 118211661586583)) (node (lf 16175194287) (lf 8560262118987189125158) (lf 16175194287) (lf 16175194287))) (node (node (lf 14832279693) (lf 136350985551916) (lf 14832279693) (lf 14832279693)) (node (lf 68723570860085) (lf 126458870415456) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305051) (lf 720654009463209998) (lf 15101305051) (lf 15101305051)) (node (lf 8523817079) (lf 127556100358206) (lf 8523817079) (lf 8523817079))) (node (node (lf 1035923583082487970) (lf 1835104) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 126458200121538) (lf 1022407285298987028) (lf 126458200121538) (lf 126458200121538)) (node (lf 1876195) (lf 127553281785876) (lf 1876195) (lf 1876195)) (lf 1148555360443678942))) (node (node (node (lf 11611021453) (lf 3359035) (lf 11611021453) (lf 11611021453)) (node (lf 105015240155279) (lf 102266258800686) (lf 105015240155279) (lf 105015240155279)) (node (lf 62127843418185) (lf 124806381404208) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056429) (lf 108862389141536) (lf 2056429) (lf 2056429))) (node (node (lf 118209782161559) (lf 3441003) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 112162668904506) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438467608) (lf 6124958620587021942796) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 132507057660081) (lf 120958090969136) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15100813457) (lf 139649654702126) (lf 15100813457) (lf 15100813457)) (node (lf 105015911309487) (lf 9298140915524447191126) (lf 105015911309487) (lf 105015911309487)) (node (lf 6376087639) (lf 8117459183229922230286) (lf 6376087639) (lf 6376087639)) (node (lf 17114783927) (lf 8191345275000580702288) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879653543) (lf 131956025983066) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 124804636573718) (lf 14027399365) (lf 14027399365)) (node (lf 9003056068993060733092) (lf 936831191234314262) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227913)))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 6641611587432091074604) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 16845586458) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500755017) (lf 90170288537626) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 3342663) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 9371783757939645825076) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107619411) (lf 2056248) (lf 6107619411) (lf 6107619411)) (node (lf 7315693613) (lf 936838887815741476) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805780631) (lf 3187075) (lf 10805780631) (lf 10805780631)) (node (lf 1107989974220062870) (lf 123158993305676) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52233044189211) (lf 91268860657676) (lf 52233044189211) (lf 52233044189211)) (node (lf 2007267) (lf 999917870841004088) (lf 2007267) (lf 2007267))) (node (node (lf 125905692565667) (lf 125356540198966) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 1022408384273760268) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 87970862596116) (lf 53332689952801) (lf 53332689952801)) (lf 1040507))) (node (node (node (lf 1384601) (lf 3195173) (lf 1384601) (lf 1384601)) (node (lf 97318390292621) (lf 9150422824656682041388) (lf 97318390292621) (lf 97318390292621)) (node (lf 112713566560397) (lf 15235022880) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915945) (lf 90170691190816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812127763) (lf 3277145) (lf 1812127763) (lf 1812127763)) (node (lf 3691405331) (lf 9298167918430513791028) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151126) (lf 16845930564) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7584211047) (lf 1044926379994841126) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698111115) (lf 95669054717996) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029609626) (lf 8560262104693537964044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8121131061) (lf 990910671452045372) (lf 8121131061) (lf 8121131061))) (node (node (lf 10846928735012546469922) (lf 139650460008506) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 125358017388738) (lf 1022405085873045518) (lf 125358017388738) (lf 125358017388738)) (node (lf 123709890896033) (lf 936830091722719252) (lf 123709890896033) (lf 123709890896033)) (lf 139105000128748))) (node (node (node (lf 11476885643) (lf 3522863) (lf 11476885643) (lf 11476885643)) (node (lf 34637904994319) (lf 9298167914032467279916) (lf 34637904994319) (lf 34637904994319)) (node (lf 6376005703) (lf 124805710282790) (lf 6376005703) (lf 6376005703)) (node (lf 893003) (lf 1044923081459957792) (lf 893003) (lf 893003))) (node (node (lf 151736094490645) (lf 3391845) (lf 151736094490645) (lf 151736094490645)) (node (lf 33538661720085) (lf 8855355989767643299894) (lf 33538661720085) (lf 33538661720085)) (node (lf 8191327264458147414166) (lf 1022438076188426328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144046262788341934) (lf 127554489745446) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 120956615032972) (lf 100067235512366) (lf 120956615032972) (lf 120956615032972)) (node (lf 1423205656064065580) (lf 126459138850916) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 139103322218701) (lf 8191075022739054264334) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523800679) (lf 114362363281476) (lf 8523800679) (lf 8523800679))) (node (node (lf 1384489) (lf 2031736) (lf 1384489) (lf 1384489)) (node (lf 5973286983) (lf 1022425976996937748) (lf 5973286983) (lf 5973286983)) (node (lf 1876069) (lf 7674566193072293806102) (lf 1876069) (lf 1876069)) (lf 9408965512754617893054))) (node (node (node (lf 1171471) (lf 3506491) (lf 1171471) (lf 1171471)) (node (lf 105015105872015) (lf 117659421818926) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 1022438073504071728) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056431) (lf 118757993938976) (lf 2056431) (lf 2056431))) (node (node (lf 963870386017198226) (lf 3375473) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 65425170178103) (lf 119859250413626) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709622509769) (lf 7674485122781442850828) (lf 123709622509769) (lf 123709622509769)) (node (lf 8892402629997261095088) (lf 108856349261880) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1335331) (lf 1474612) (lf 1335331) (lf 1335331)) (node (lf 1144019321196298414) (lf 8855473100950141190230) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 123710025195735) (lf 8191345238716696985614) (lf 123710025195735) (lf 123710025195735)) (node (lf 2039929) (lf 120960775323736) (lf 2039929) (lf 2039929))) (node (node (lf 15637815465) (lf 125359358771296) (lf 15637815465) (lf 15637815465)) (node (lf 15638077641) (lf 1022438071759241238) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798918) (lf 972859988790181910) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178765)))) (node (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 124805307629600) (lf 51132727140421) (lf 51132727140421)) (node (lf 66527500738633) (lf 990876586591354906) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11879456911) (lf 3490125) (lf 11879456911) (lf 11879456911)) (node (lf 11879686313) (lf 8855355988668131672116) (lf 11879686313) (lf 11879686313)) (node (lf 14430134467) (lf 124809065988156) (lf 14430134467) (lf 14430134467)) (node (lf 16175177957) (lf 104464611000356) (lf 16175177957) (lf 16175177957))) (node (node (lf 14563942553) (lf 3416479) (lf 14563942553) (lf 14563942553)) (node (lf 66524279136281) (lf 138552156323916) (lf 66524279136281) (lf 66524279136281)) (node (lf 52232909905947) (lf 972854491232010252) (lf 52232909905947) (lf 52232909905947)) (node (lf 2023651) (lf 14898937912) (lf 2023651) (lf 2023651))) (node (node (lf 125906229469349) (lf 138550679928886) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 1022421578413490188) (lf 1613893) (lf 1613893)) (node (lf 53332287299617) (lf 8560027921910960783380) (lf 53332287299617) (lf 53332287299617)) (lf 2089211))) (node (node (node (lf 1138699) (lf 3162407) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9298077842039919706156) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 124805576065060) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 7969741125347505913888) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 12013707411) (lf 3391835) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 9298185932829023305780) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881991) (lf 1022439174492110918) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523735143) (lf 11140562982) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805797005) (lf 112161729380396) (lf 10805797005) (lf 10805797005)) (node (lf 105015911276699) (lf 138552827412566) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332555817037) (lf 127552744914956) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980582645) (lf 14898937916) (lf 16980582645) (lf 16980582645))) (node (node (lf 100617059377319) (lf 123158993305676) (lf 100617059377319) (lf 100617059377319)) (node (lf 6912925767) (lf 1022425976594284558) (lf 6912925767) (lf 6912925767)) (node (lf 1013431976714764448) (lf 9932603412) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 2089087))) (node (node (node (lf 42334217707533) (lf 3424565) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943850287122169894) (lf 9372080991117006307372) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322920488879407054918) (lf 1022438072832983078) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 909387) (lf 7305793446681575456800) (lf 909387) (lf 909387))) (node (node (lf 98966248267922) (lf 3359079) (lf 98966248267922) (lf 98966248267922)) (node (lf 99517816152213) (lf 138550679928886) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798001593970114710) (lf 1022439175968505948) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13577312605488510992432) (lf 999895880608219184) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1297089471455625232) (lf 117659421818926) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 69823216705583) (lf 131956831289446) (lf 69823216705583) (lf 69823216705583)) (node (lf 1135030266232520908) (lf 792711603769704462) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 7986798647) (lf 114362497499206) (lf 7986798647) (lf 7986798647))) (node (node (lf 7046766631) (lf 123159664394326) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 1130525562193559572) (lf 7047028805) (lf 7047028805)) (node (lf 107598678076771388835266596) (lf 738672806019235862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260675))) (node (node (node (lf 9664848010) (lf 3277117) (lf 9664848010) (lf 9664848010)) (node (lf 8781442908838841073806) (lf 126455514972206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353741) (lf 16845766704) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859755) (lf 7969741127546529169444) (lf 1859755) (lf 1859755))) (node (node (lf 1677910037) (lf 3482023) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 136351925076026) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903762043033) (lf 666609714691473420) (lf 136903762043033) (lf 136903762043033)) (node (lf 974965) (lf 122052099407928) (lf 974965) (lf 974965))) (node (node (lf 12013838499) (lf 125356405981236) (lf 12013838499) (lf 12013838499)) (node (lf 1556640) (lf 9371954915616207143002) (lf 1556640) (lf 1556640)) (node (lf 1144037465621479638) (lf 5903633724897170210836) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 13872496543863466033208) (lf 127558113624156) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959791659) (lf 139653010145376) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 10067140630) (lf 6107537483) (lf 6107537483)) (node (lf 131407277777063) (lf 7969849206241004863510) (lf 131407277777063) (lf 131407277777063)) (lf 3293453)))) (node (node (node (node (lf 335889) (lf 3162395) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 8855247897879028072492) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1022425977802244128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487591464) (lf 114359544709146) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026940557) (lf 3490127) (lf 14026940557) (lf 14026940557)) (node (lf 16174686377) (lf 125356405981236) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 2056252) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980484325) (lf 118758262374436) (lf 16980484325) (lf 16980484325))) (node (node (lf 50031738707979) (lf 3539325) (lf 50031738707979) (lf 50031738707979)) (node (lf 11511308765289750364184) (lf 8265123241897275113548) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 104576584825608357357895706) (lf 999876089398919180) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056371) (lf 1044939574134423612) (lf 2056371) (lf 2056371))) (node (node (lf 1026919682362613922) (lf 117660227125306) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 1459221259950293061) (lf 1022438071088152588) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 123710025212121) (lf 81367887446036) (lf 123710025212121) (lf 123710025212121)) (lf 68727329366109))) (node (node (node (lf 5033385995) (lf 3326247) (lf 5033385995) (lf 5033385995)) (node (lf 8707655931444491223180) (lf 125355869110316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 1022431475628900388) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579048063176) (lf 7674638256163890004000) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 14161207443) (lf 3277149) (lf 14161207443) (lf 14161207443)) (node (lf 12550824099) (lf 9372080995515052818484) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 16845946950) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523735087) (lf 7969876236634862157862) (lf 8523735087) (lf 8523735087))) (node (node (lf 14832328845) (lf 123156845821996) (lf 14832328845) (lf 14832328845)) (node (lf 1126004372998013082) (lf 131956025983066) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1567305453124927564) (lf 82472901722126) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 16980549813) (lf 114361960628286) (lf 16980549813) (lf 16980549813))) (node (node (lf 127005338427555) (lf 138552156323916) (lf 127005338427555) (lf 127005338427555)) (node (lf 117661167575234) (lf 15234875406) (lf 117661167575234) (lf 117661167575234)) (node (lf 827491) (lf 108861583835156) (lf 827491) (lf 827491)) (lf 14093884496544365527102))) (node (node (node (lf 1207006484530069517) (lf 3211577) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 97318524510351) (lf 8855247898978539700270) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223437) (lf 15235072038) (lf 6510223437) (lf 6510223437)) (node (lf 614443) (lf 8560172043696106668064) (lf 614443) (lf 614443))) (node (node (lf 1252047977019793426) (lf 3228009) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 134152566751380) (lf 9150620988537844842550) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426882121) (lf 15235530846) (lf 66526426882121) (lf 66526426882121)) (node (lf 132507192074417) (lf 108863462883376) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1297089471455625232) (lf 126455514972206) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17114325179) (lf 138554572243056) (lf 17114325179) (lf 17114325179)) (node (lf 69825498701915) (lf 936826793187835918) (lf 69825498701915) (lf 69825498701915)) (node (lf 16712130775) (lf 120959567364166) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825606697) (lf 139652339056726) (lf 3825606697) (lf 3825606697)) (node (lf 13490512069) (lf 1022405086409916438) (lf 13490512069) (lf 13490512069)) (node (lf 134705543946405) (lf 91269531746326) (lf 134705543946405) (lf 134705543946405)) (lf 3547567))) (node (node (node (lf 1140973581) (lf 3178821) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 9298167915131978907694) (lf 1450033) (lf 1450033)) (node (lf 132506252353681) (lf 124808529051704) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 8560081973902582349860) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797333) (lf 3473779) (lf 2214797333) (lf 2214797333)) (node (lf 100617327796375) (lf 8855419042361449857082) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008925627905540248) (lf 84671790792716) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 974947) (lf 972881979022753848) (lf 974947) (lf 974947))) (node (node (lf 1351717) (lf 138550545711156) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 8855473106447699329120) (lf 1597507) (lf 1597507)) (node (lf 139653010940118) (lf 84672327663636) (lf 139653010940118) (lf 139653010940118)) (lf 1121531563521933528)) (node (node (lf 3959775267) (lf 131956831289446) (lf 3959775267) (lf 3959775267)) (node (lf 13758980291) (lf 1022405086678351898) (lf 13758980291) (lf 13758980291)) (node (lf 9076870068535266394278) (lf 8191291199919214952470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260687))))))
set_option maxRecDepth 524288 in
private def p33596 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd5c81281a5035a0c3456d50c78abe43165ee8ce10f321e5c2bb84f72169430e08b80a10069298e1ab8a62a18318c43c04bdd8e2a19bc386863b0dd60fb43bf4a8b814600d250eca1d0e2a1c343c0863d0c762a2a55bc15306f92a2e3378035216a1bc4051837c943b1c7c38a879b0e1a42fc3188c9f0f06323c08b811505be2f741658ab715160df41a4829b143942fe38a870d0f0142f63f88911102542ee29c8b3a8fd31fa406588ed1015402e013900b115d0a7614e80349063240c41850b9813200d285bc29506f542d6150829f006942ce14786c704f112be07d8109095d42c60ec8184a15f426c298867f093a126c10490ad840a006a855c2c1057e414a854c7970ec61b243e450418f260d54464433b86761f22453c90b114d238e33086d52082238a80fc0a5006921c643e887091bb23dc46e49218f260d5480f47bb9242219c381c78f0f761c0c19650a79f6a244a852c6d704fe09d2851c48f0ab6146a850c13120f1427e0988fae9133244c4918898a04f1704813509d8e9e1adc3dc509b8cea1c842985099876e17ba28ec8b70a39425e04b8076a12b1a643d7509387d600d2848c79b1f020d047c182bf0582415a7d5c79b0f621ecc3898faaa11f209c40fc90f103d4236416908ba016009a7c0c79b0cfa08441098f80a11320ac430c90310c1421e458886591822192842c69b0dd522d635888b486771c6c19d50838d621ee2840c6c70de123a64748660a0ff1b143e3507d8a8a1ec4388852aa0ab1d943e349158f361c9415f82c120aa14ca3edc7db122941ee23086daa07b1e441fb869120791f863f089130f4941e63cd820d06ba0cfa45ac791116e22d428e50758d5241d283bc20720eb01ac12048b5916a1ee43f086f712261e8a827c923116914763c8851f0a3a195c82747bf8f1e1efa839c6bd0f7d41c636287cc91931d4c3de48b78f1a248449287e10fb6244c45b90708fbb1f74464500d804e403419250718a3e147432786fb0f4541be05d80f2a0cf1ac43a987b88a033b341788e0889fb1a4c83387b889ab13f40188500899f135438c84cea0db1afc3c7875306b21eea835c78f0f46213c834c78f0e9e1adc3dd45f38b8217ca833c84f0f510db61b687c8a0cb07a40f285e2a0c717242e681c6a0c31f84471866091cb198412b88e5122e212245ec7dd1179417e348853b20bb15ac3c7905b0f46244c3f088b512423e9282dc56b07f21af43c786f70df61ee4243851aa0b3245c45b5057880e4156202801aa0a7100c1ff801a890f121c45b5051a062249a827c7010f7141362e585cd0035412e3a8856d0f71412648d889591ee22522a7c54f0d4a1eca823c6d7208b245448b88f0a0873e1c4775041924623ba81fc6a91fc140f649287db116e24843f089130a761e8c37d851aa0771ac481cc78f0f7540de2e386a31fc140d614086da909f406449047df8fbe213a819c84b2063242c46d502f83f6095a816c1f50502095a815c9270f7140a6339866f06753e2e7c58660a04f0edc2f950258f82405e80b8256a047198445d88f711d140860358242a03f0aac19642498ca2197c36d824908b140760fd82ab06651ee63c787b8a03722d480cc9231225213647b884c84b31e3c0fd835704b21f0480bc84d11ee24a280ac1c50d960722809c0b301ad40460e286cb1f91403e1918027201b218c805c8ed0fd1402615e8727017e0c2a803c389078117de2fb8265038d0b960f28173033d0b6e16d871305c940160f382610389400e4039001922220a2093c4950a590496093800102493ffe04381549ffb02e405b87269ff7007c7fcc03b00b13fde159833a9feb03ac3b680ec9fe70ac41854f7d8ed63df27f8c3e109093fbe25884b90e4d3fb60618527093d3f562fc83e51fa917ee2e485fb0cfd3fae0b9819c9fcf080c10281c69cd73f8433f8799026539960f381e50479397e7f38e5f07a639aa72bce571cca0f2c72f4e5787a20f5c72b4fe9871e0efa7f3c3db07ae39627f2cf7b078a3f8e1ef83e108813f863cd82070cfd3f7e09d8d849fbb000c7edc1db03093f6610186a91faf100433f4fd5839200641e14fd387c212227e8c3e500693f3e73a86d31cd93f362e487970ec61c9a7e5c14105c520be488882e9f9307940b981c89f8f09847e2c1e70395222648788889f871e5c3ad8fbe9f8311cc01a4fbf8d9a0d943e44fbd8f2a1a7c39e87ae9f771e542a987370f613ee61f780349f6f00a427f4fb59246219a7d9c78f05561d4c1998f9b0f753ec625484569f473e8c2cc44878fb62492240c481005a121a7bfc45f07ea108a78ecf7f0a65346e78d8d1b08323c727d7c79b040e0cfa7d6c6a704813e5e2df87350d1e3e5a7d5c66b06753ea62e385e09f4f1e6420085309f4b1e3c35e83f90f721c0428d47b58f2a1a9420087b50e2214c27d1cf8711853e861d2801a9f3f05840c980349f3b1ccc349834b0f493e6e4928869922e21a27ccc2a906593e5e0c185d69f2b1e6c19d4f938f1e22d445b87e10fb6244c49287a30c961ee27c8c78f0f7a24943ed88b707ee1a547c787050a353e3e3c786bf03ea1eec7c6c661124a3e2e48b88e49f131cac34887a49f0f248c4904f858fba24aa7c1c5310e4a0d027c0c5311eff126c24e801a9efb172436581c30c093dee1c783c68c8315841fa83b708ad18fe31f80330c81) (ReplayFast.packedGroup 6 0x21564608854907b230441e4835918220d23e9c9110fa52206488888090e724444394821922220823e8c90f0fa120de48788368e132404384481d91fe1c223f6c8f90e11198647586608fd7239c330410b903a042a013c7ed004d1f963f580268fc71f9401347d78fc6009a006c7d700191f663ec800c8fab1f5400647d38fa60032890c17f0bad41ce3c79072865b1e4c19643338f260cca197c793065d0cc63c983308f471e343d147ab8f1a1eaa3d4c78d0f513e263c68f888f831e3c3e0451f8f22147a290c7910a41146e3c8851a8bab16fc2ea45d78b7e175a87dc5cb21f5438e3cb90e2a17f1e5c85f50018b92400283bc6a920ed01e63ca8078a167080c85950718f2e41c284ac795212941fe3cb907ea0ab1e5c82a45f783ce17da808c1e5202141962e390648a9f1e542a7504b8d7a412a093c799024d3fde3cd8ff69fd707947f54fd583d23f527dfc7971f7d1f2e3cb87ca8f931e5c3e447cd8f2e1f323e3c7970f8d1f3e3cb87ce8a5f1e64297452d8f3214b21a1c79b068514ce3cc85328a571e6429545318f3214c23dac5490f691ec63ca87b082fb17340be43958b960e52302c5c90c09178e2e385e28bcf171c2f346038b92180a300c5c90c0117fe2e485fe8bfb17242fe433d8f360cf219fc79b067d0d063cd83409f3b1e347ce45e58b8e17922f4c5c70bd11ece3ca87b28f5f1e543d747ad8f2a1eb2580c78d16012de63c68b788bc31a5c2f0509b8f32426a88fc221043a342a3e8c7d10019013603a804b009a19fa88eceeb1dc61dc4769511b8cee084c10887272233125c24c801aa22f395479685971e61445633b867500a64132889c4830ae21022888c1510296443e021806c9f0b1adc2f8489f8f1e1af422c87c11f0a227a886c099220d442e1c783c0a2131c3c38b877ea20f013403b4b018f221e4c58051058e7218c43bf51038d1e060c1144b798f221e3c5bc510187ea117c22c50ff9aca093475e4789899e13441c883c08f0f1e1c3858788a1fb28742de50f7893243da87dc3e307d20e5250ec4f9143943e60888782a1ef13dc26950f58ec218f43c04d879c5a36341668e4c9a73362469c84511b0d1f863c687e0a1e73e1c46650f18b821aec3ab90f0a1df07ec1ab90eea1e306b42f850ef8d7e1eee3c687baa1db040480750eb8e2212d43c150e9a066095a873c5bf119a17543038780a1cb1cc434587a58f1a1e9286fc5c921bd438e3ad90be908723dc42150e19d2a36dc1668efa8f4f1e343d34f9983f63e6286fc6290eba400286ec27f04ad40663148f1f8d861bb23ddc7a520321eea78dcf1b1e3d227647b889c9e37174478d48678ad21ee23f0c7e110cd436e1618726a1b31e4c0fd83530659435e14d8244908323444858840a1ab19cc37850d3909a21b247ec90b091a23f2563c3d9158d211e4918846a1a3074462d4ac7958e009a867c027158e017a866c35b061142fe36287c8a0031b0c2ff4bdd8d8e0a5437648db8ec21e022f0c5c70bc1234e46d890b1135178639c86310bc11f9e47b88d28cdf240c3f380268aef2344485891880f301e433786f117ba1e643cb87150e1a42d43c184f709f615da65fc261038d32e64548811921e204250ec4fb006923ee48b88fb0e110a265fe82f118c501e650e8079217e2f7438a870d05121e0a3f4c7e9004d32be0ab8b7596ea2052638c0cb17e722ac403c911100d28ae1a38a2a9463288c1a38a30963f0f542764ac795b61f92400c82b02bd0a2637486290c7a173c3cc86d10ede2b1c03e809f014611fc04c847b10020ec42ab828919c233746578c33175210748008bf3163d0a2614484b7197d0a266478c77195e30cc5d48bc103be0f2c08280390512403c123824d05ce072c6314c298a722fca400c7990f2e15da144c28900e621544608800958f18f48668ac697e714ec5874b6d8152037a563c7990f2e00d427b85778aee33843cb8ac716d315742b5856716d92b1e3cc8797158e2ddc5b2c56d16c92b1e3cc87970aca1e2e2b08b6880f342fc314863d17ba19bc3c580790de109be5a18b4d0a6e2c5a03cc7150e1a1e0c337867b0f2e1e648668ac70e3a01e41b0826f04ee072400c8015078215f465c8b71822203aa137c2470e2a1c343c190cd0f321e5c368876f013209bc01a80f509ee045c088857b16e232146388bf3185231640ef808d05e20a24191886110a101e638a870d0f06433453e90cf013200d407a84f7022e2dc403c50018b12337203cc0990f321e5c03c84830aee00dc020840b18e230a45d1808d00b605543f8d0010fe1433e38a870d0f062b1c8678c631782093463b50cfa19a1e643cb871d0e2a072c18081c7003215f41e08cb99972135c5b84cb98f321e5c38e87150afa0f0426b8cb913ba0edc50050cd89f6432e23f8034958f1c54386878319460d445638035022e0dea563c35101460dea531cac714c62b92864c92710b3242c42c50c7921623f647e8708915b240c45650c5904e1fee48787fa9703055c4568b75920620aa5b8c7990f2e29fe53f8b790ace2dc23c5c78b0e2a1c343c14b6b91ba21b23c5c79716c62f743c58b6789f642d2450c8a115b724443f84a7f8ad615b45b3478b8f321e2c5ba856521891e2e85f862917ba431c5c090b509ee04445b585690e9e1adc3cd8b0304fe1e2c38f871505360a545278a7f03ee)) (q (ReplayFast.packedGroup 6 0x4a26057812301be205441152878246207c3f752858082024c03b47039f0e3ed438152838e461c5c18652818dfe1c1c93fd03924fb3e6c196527b83d6067a823d0470f4549e63b08308a3d314e42af91e8a4ef17741d85275808201b2939c551233d49c65a38539167949be24a84d0a4db23443ba526b8ad246ba934c7350e5a2a92933c64b2071499605780dc9c7f020c0408e3e9a8b023c0428d44a4c70f646644c55996631542f68cd2a4c344642684fa587be3e9292fc8d1124d49760b88184a4b708cc0ce52598ea6483292bc84f0f5148fe15c923ea4ab043c0785253812a01ea928c0c9249f201c409524d8d7e1f02925c1dd2115492639587a6a48f0ae41ad833ca48b0d7c921c33d067e1c6c33987c8a4831fd4405523f86ce08341a1523da11648f28e6c7470f790dae1b591cca47b22bc2744b33966613745ae523b8ec247da8adc2b906ce456a188c1c3062148e604584711142017291bc0bb01d948d638086570a3548ce495891d0f7e1ef432586f70f4548c63a3920ca45f1a9c3d74f1d8d7e3c72916c2b906b63e52915c17f0ba948a61f88648a44f060c39a85d4a44b0a9c8635223868e23fa910c2b122a1487e1ad8376a43b181c2ea433b86be474419d87ae86db1d9c366836ca4371cdc3c152198e92431a90bc73f0f5d485615d81c6a4270ac416e5211810e017a8e7c36905721d9c8e7520f83320b8a54bc45f152d3ece3a08fb2a41b1e8c42787bc8a03140478b502989e247ea3e6c7cb0f9a1c6c814520b8d4248263a08fa88cb7196c28d51ef8e661a4c8f752078eb61f2a902c0410035480e34987a2a4031d7430251ff8eba47da8fec35d23c947ee3af91f6a3f31d6c8fb51558d2245528fbc73b0f052dbe3ab875916dd3e4e7c9851ca3eb043407551f38332178a8f8c7690bfd47be1a587aaa3db17043ab90c6a3d70acc19e51e9916e1ef27f6c6c11fd9479e30385fea3cb08347fb51e380d61aa4101828d0481478643a88090191477e3958b5ca11b42340aa51dd806600bc28351db8e5644da8ecc67d0481475e2478b32a3ab0aac19751d3822203c219dc6630cd60cea8e8c70b0e26473e81487c8a39b1b34106833aa39700a424551c985660b7a8e3c10f01d5471640387e2a387066435185e8a38300a428351bf8d420eb28dec401233d46ee09891b4a3731a9c3d651b7840e3e528dac4010a9614c28d9c2b30e4d46c645e892b0f7946be3a3872b233946b649287db0f4546ae34587310f4546a61038ff6a34f063411e50f7880243da8d2c38d0751468e3b186c90f8d46861ae915aa33f1aa40358446a33b3e4c28d864f0cae1e8c42787b8a337192c3dc51998c0e1dfa161c0110585463e2fe86030cc61b2c832918f0389465e42787a4a32b1b2c2fe519382ee066a8c8c1312121463e0b985e2a31b0e241df51298a7a44dc22f91291239462e364876307c646261f885fca30f39b473384511aa146160f481c4a30724743d1518182f607128bfc0bb1fe945f682c851aa2f705a42dd5179873245de43d8026a2eb1a7c8b9c73d0f5945c648b877322df232c482516d9cde399c2548dd4a2d705a42de43a78d420e9c7d4514d8d3e45328b4c04900e9459e39b90d707e21e0a8b2c72d0c161dd28b1c207068145862848578a2bf09e413d820b039112b625688a7117145760eb866ea2b708347ca51599cea39bc3b88e509f67066416e4f799f663de28abc8810731455680d87aaa2a715442de51518e760b7a8a7c0e110221f5a8a6c73d1f5140b63af802f09ee1e1c8168782a297154c3d851498092425a8a3c04900ed451636691438eb61f1a8a0c293052200d289fc53707ee23d289ec6cd20a9448e29b9122a2770d9489cc6cd0f9944de29e91358d221e8a899c6a50a921eb2898c7651f7d190622f8640a25f1cac348853b224a406c3d1512d813201ea895c5550d4a1eca894c7dd0b31449e35285550f594496247853b22470fdc28d50f78a8614aa875c1df201d439e0f581a2a1af1cdc3c050cd83de190a857c3f90a35428e14c82970069426600b80ea90ab02ec075428b8fca21541454499899e133424c80eaa0fb15bc24a852aa05b1ce432150258d161eaa810c4dd0ee5226e44d88a70959407604b807a9fdb07d44734fdf9d9217b47ad4fb39e2e1dc47b84fa587120f0a7cccf8b11b13e1639a90e69f071e6485742498d82092278ec78f204913f63c684fc92471e6478e49178eaa4262488c79920f90cee3cb833a84b31afc12c490f8f363e0a485c56b1f4924261aa8fb28c831ae432049038b823e12072c0e521ed240638c90ea86db1e5c1b648ff8f263e6247cc69d21ad23de15c90cc91eb1e4485148ed8d6a40b2475c6a9204123a61a9901c91931e3c46448df826e3f7a46bc4b11fd9174e2df85d28bdf17042f747bd8f1e1ef22f8c5c10be1224e48b8892919f245c46747ed92461fb2465c92311ad0036476800c910b23b4442483b91da20ea419c8ed10651fd647687f490a723b442947ff91da1ffa451c8ed11452236476888c8fab240c3ea48839206237a43ec903110520e64818838902b240c40a480992062022422c87d1089225e465889691cf23dc47448e191ee23d2468c90b1211215e4858856910f242c468487b90f6221a459c87b1165229643d88a4911f21ec44748c19182238243cc8c110f1) (ReplayFast.packedGroup 6 0x4fde2cb8c80a7bb4f7461b8c79059e2f2a9fac24327ca09029f9cbc50206308a9f8c70f0f5d4fbe3068b4ea7db1064045805ea7b70b2c08080c8a79303dc664c0a901b932ae2e48cab27912cae3048b2a995718445abc60b16ad2ad62e385c915632ac455a860d1565329e6538cab07a63322868d3db21a231129f5c10701fe2f4a9e7c093279d4fa6845877110c60c929f3c0871ff14f962e385cd24f54f8e08a8506a7c302440418bb8957b2af455d53df859e2a7a9eed3dd179a0b245e353dd85960b3461c53db83ba075c61a4ca787b60f5c65353d7a7ae1f8a9ecc087011e2e6a955c66f0fc61fcc40392aaa7af201c06753d5887a0eba9e9c80b01914f46664859719a54f3e0208074a79b4f3463981d318b54f360f081d718994f2e6688c23184e162c6104cd199a233042c68cc499a3165c2c78cd097a32f4c2cb8bd0979f2f3c2548bc2a7734ee4414530d8d064c329e4c5c70b922d745accb530c122d6265cc0df1972139a55ec60915794f1e03f908a96ff1fc40ab4b7da5e6209a5bdcb7d16f618445bf4b7d8c1618345be4c7d98fe31f420c8b92983b174460e53c581f2037a9e1c885102d4f0638b87210b92172c1e084d2a77f338c66a877119154ef69de85970b2a333a9deccc30b2633029ddc5c70b960eb29dccadb00b14ede66a8ccb0b2e30ba9dac43107ce0eaa9d9c2f117bd4ec61f383aca5c7027c97153af813e120a65bc63b0dd52d963db8b6916c92fc665b8cd109522fc29d6c28f0dd94eae2e385c9006200bc32153a987de1ba49d3c0a509114e96097812b00354e8e3588747207147ce3a091f2a017402c27350878646421c27442798cc619ac13c53a185ca4e543518fa8a73f0f8c281539d8146120a9cdc38907594e6644288ae8bbf177c1d6415d82ba20a440380c885ff3fd417f80eaa72f0434809539582e6066a9c9c1e703de180a7cac2b90ed60c2a15fc2bf04223e528c2c605230a17f29c8c5e903da3ea29c7c6a1074a17a29c6c6a904854c7e396931ea717028c0528378a713347c749821f1dad4e1e04e80a508894246098854b21214e1604a916891831b9c370867e8c3f187c460880c922b1c9448a49238cfa08441098922a7070d7c83853818b764dfe0b5816d26fb4df431d8786a6fb00d431e8786a6f70a6c37653798ea640e29bbc4010a554dd636186290dd54876379817f24394dce345860b26554dc634c9216a33b1d44247919ca2ab449429d9154a6df465c3dc519d8a7246729b5d36b0f0e4db627c84fb0deb42d4379c6f50cc61bca9b5c5a50f0d4da634d84770dd5245e2e08916a6cf1cdc84a536586263c429b1c10f01d9406e3d1901b215d1f3e2ba87cea2e31acc2e0860d22e14d864658912a6bf246c47086d4922b14cc2038914a6bb125426648678ea2219a400c66f10014d6e22d86070da94d663088772a6af249c4688772a6ab21c44969038a6a715bc0935351838e0c22483c9070ba943de2b790f6a69f0ac43b6830aa2df1dcc8b785eea69b0adc7fe82e2a69740e432c832ca693234447953478ed217f29a2c2b91f294d0e31086c30dd54d063629054903b239c40e533fa34a0ea41c484cca67b15c43e3533b83da068a99cc3eb07611fb615387eca66f0ac439353358d621a1c23486d4a66707dc19653318c0e09fc36b532f8ed61c9a996c17303894c3635887470c224c3481c532b92521f9c2ea817f05b94ca638d82dca6274c4c49453278ade1332992c1990d4608f2991c8cf11e149b69368926a64318442ea89070ee94c7e30885d2920f233c483531d8daa16443b9522b8fce48aa98dcf8720714c6615b80d305bd4c5e06a90a2a62b0914120818d0412006a989c8e10dad4c463b08ff2a61f1ccc1a387a4a2430e5c89051f38d4647ca986d0430da9460631791810c094c2e51e8a3b0a72291a984c63d00694c1e3be877b0e4d4c160408154a6070b340c2488f817e02f43934803911e200a980c6cb04e94aa608892a8a5ff02a406652018cc619c4222444b8c8648043244443889619a422152fd857e08441a052fb81924be618e92f790ca203297ac3cb0702032c9678398a5e7204406e52f18cd619f422346dd8dc61b7433f52ef95b6220402e839f042e173c0d14b819702139a976c88f10354bae2cb8f70a5d30e64973c87b0ff14b96052848a9fbf3f7c7b952e38872122a970c09f09114b7e06e92dd800e06ba96dd2cf01954b66165896ca5af152c8de52d587ca0f12969c6630ce2111a968ca4509ba28e2967c87b101d4b3608b8504a59700cc0158488a593163478850478d0a411a963c3d10cdd49e61589278a58b1dac36581c30bfd4b0e334867d04794b0639f87aca57f10ac21d867e861f076c07d908a860f0c3c38d8306a57b05c400e801f107a219441a81b30642182c0c452bb8862120a93ac09324e94ae62ee83aca56f030439352b58152032a959c5ab09fd4ac60f680151ffa0b64957c5db033d4ab60118021004a061441a880d0fee4aae064800100b14aa625f80eca54f128427f42ff85fe1c9a952d24101954a8e05580caa543189c849529f89920efa94ec813100e032a94dc00100b54a660549297819620144088b6ca52b20d4406529385e205c40d9529187123e9431183ac8ffb2b6c3fe524f8192493c06f528f85e225a2946c7650f914a2e4ad856512cd))) (q (q (ReplayFast.packedGroup 6 0x43c21c3c2a9068a4cca01fc929124e239c42c90c7007e0bd40588519070e06ac00688250245551e146829b14f14fbe30893eeaa8b0c4c3a68774aa2307bca8850878212421a984c63b26113e363c78f8ca35b1a148d655378d0a54da9ccc3d5273131c60818c70a8870f2ca21541f83ae507a97dc10125f5460638d9180a2e31d548b8511b8f36446a9aac75326a94b9e1e992e6aa1f0424a875495815e5252a31c0af28c54cbe831932ea96b1d1ca5a554381f2055a982c10526094a063299280a05b00c4816553b855654eaa9cc6c92a714de63589378aa0f07bca8354f987ba53e2a13c101284d50ae07e942aa607076c981529187d64a428b2c74922c955061f48502a2e71a848b955178222545aa3dc1ed28f5540e0f69502a55f07b4957544b822e512aa59c403296551460869450a87b1694a1e543b87d650ea9cec5b1273949760e8925ca63f1a0c98f53f58cca4fd248bc6b9122d4d0e34b9342a53f0f8494f525b83d6496a71fc0851c7d35160488d4492071d3c48140e58ebe03925b6c0f716d932fe0f38cbe91ef1d8447b48e98f2623a246bc38d11ad4cb60f2932ca7370f7c9cd553f87d24eea8e1c741238554f61f0910a80f3199c03c501182e64042803c3df200d4d561aa9355124154ee0fb8355065954e63b191849f1b17047c69068a35b46b49bc54ed856e53b2855d053215604a41a05537a32e4de28b9c55522e542b603585c708023e0c224867f025604bc1d290acaa6b046c7c1553390e2247c3d355319f6a0cb2a97c633074d4e3e3a0819911d64e3c104820500360adc06982e2aa5b15348ba552ba8da17f2a94c51f090e1f02a93c64b0ca249faa92c2b11f65548e318873911b554861f88506aa3f43c45a3551d83d6066aa8dc3ef0dd254660f78648aa2f130407754e18b225382a4cc3a929320eb2a8ac3ed0a05544e1f083c4aa2342d4323547b87d651ea973c08b08320e7c973805eaa1f1dc4191550d806600b4119925b002201b2a85c0fd0cdd48260cd9209033954260b88186aa0f1b9411a82a2aa0b02648a3527787d649daa81c5dd033d54060558103019553fe084866ea9fb3fac9ca8741074d53ee34e86eea9f304243b884eca9ef1fc47ff54f5849a4ff2a79c6630ce608f2429c853105953c608b80a32125527e04f949e9f7307bc7dc405180a2013c33f54ef814a07bc37482a2a9db0ad400d54eb80320672a74c0990905539e34d867ea9cb1a441fb853b083d538e0878a8aa9c30f4c20b9399a7320e62a6fc765217d46ce3cd91b2a9bb155496054dba2c63f84a6cc12d02524132a6bd42f29ab025c02654d387ea107aa68d0450db5533e38887190f052406267875f12021332a66c3e10781532e4ef856713d909ee3cb86cd0f8e1c5c33f427384f619cc13954c98b821abc83051d5924a21a48ea54c78a5e14c424a857ea98b0acc8a854c38c521e1a8dbc2b906b646daa60d1bf088d52fe15c835b061552f604a9146a97712542ba852aa9731c4c18554b78d0a4c3aa5ac72b26dd52ce03294b18412014aa57c1fb121152b636185fca957207c4024cc981523322a54c0f72569529e7fa94110e4d529626480eca9472b6ca3254a18ba22cc2a4fc43500d94ade06192b6a93b106ca4dc0392935344603f8d10a93701fc02d54998d42178a118c2310cfd525e1e9908aa92b00f404080f925121574a31549396fe016aa48c3e30069523e07c908ca91b102c02d548b87ae4232a44c09900ed521e01d9468a90b0f8c08b84b70b4e13fa371c3ef0d461b8c3245483901a219419254818b5a51f608b8506848b0fc4a3e423b847619ac122547f8ed61912a3ec11728694cbe00a81c5038e0af49974c7198e213a2a3dc5dd0c894e669cc84e6a8f30fac1d6547787c20efaa3ac3f10a0551ce1f283be96fb2df40aa5471a8ae0322a37c09500ed51b61c483df075151ae1f484fea8d3022c20c805aa8cf022c20d805aa8cb00ec02d540581fe5012a31c0f9195e037aa30c0fb03c6517e06e8323253b219440c4cc981ee4a74664545d911e03b2a2dc15521120c8aa2cc0cb28af201c4148154a8ab0f8c1df540581525012a29c4170731514605980eca89f07b47e8544d8ece1f2aa25c3ed0b62141297bd2f7019d00260048001083a4ba402d5449883a016aa23c88f28454e761f6939ca88b0e2c1d55443870245e2a20c0ff2545011e02280470cfd50fe25d9436a87b0fb408884bb09fd50ee2ee83aaa5730fac95c539583ca4e52a1cc82b02a950de0889236a86b026c01a5433a512048ca18c01d104a1fd402d426fa86209bc59c853d161950c6614826ea85f097c135867ea85b02ac97a542b8952037aa14c09f0856011c036542781560b3406454258bb60b92a11c111097603b2a10c7e510ca0c72a0fc3d10bda1f9441e81b2a83b00bc019941b875a005c06b5419803200541d6803101ad505e07e83dd2495505607c80af195e0372a09c0ab17e7040c0658bf309cd504626280bf01d9503e05d8b709f6f00b47db540d83a205c40c4540b81ee4a62a04c4890906501e34d8448a80b055c80180caa31b0f7c8c64fb9814a3ee2a01c01100e950061ea908aa7ff0f9c21883a8a7fb00f403948d989522fd2467c5d5119e2362732ce65197e0c2c0e453fb9736165c5ce53f980924132603cc070b2e30129fac67727e9) (ReplayFast.packedGroup 6 0x5a8e2e4863f19c55a867f5830c908321048815081852a4202b4fc2a90e8e49fe1ab86bf03f649fa815c78f103a431c286902aad3b431c45c851aad371a643d956999f6a2332b4bc2b106111f3e3e7867129755a564928869070d5a4e31086ecad231b041fa9060ad1f1b1c3cc869b29b55a360b0837aabe30fe4af8568b8ece5a262bc87ca96eb2dd4071568783c64232b42c67304814dde2a59376ad071a5c7d456818d2652d2933d2670f4559fe1d28394aad755a4ab5852aacfb04bc2038532acf7182c48156798d3a0902b3bc29b0d3a42cc1019652aceb42b4b39c29b2ce319cc83a566f8c16489a890d12111f159b61ab9638acd704c492356698a6a1004a5d56678a96559a47fc34711fd3c16101828d1e09599634188e6acc702ac97d5661a50a0522b2fc0a12cbb079c151565b8e1e171c7f582dcacb31d9c1b190be955b2ab454956578262458a15ec2bb057959561019576aca74a141205651a97619c4b12564f9e623ce43b88efaac9b1cf42f1564b8ce2590a556c461155959262ba9340ac8f1d9439356458d321eb2b20c54d0f621c443899640ac8712542ba8532ac8304c42a683412c7f19f429847cf8eca1f3ab1ec91d226954ae361952aac77170435d81ad11c954ae310952b1f51196e86390590cb51c263c78708ac731afc81c56379f0e4e8ab1ac76b200158ce0f281c6aa6715b44eb531ba636244a940c3e90999121e24390ae8e134a0438490c710e2249c9a552818cba4a0247fd53311fd58c64fb856b13c1017601c807f00b955563639554ac5f0fa4283562d8e22135ab15c06b029958a60288132ac4f1d942ba87caac4b15d482a55db8c421bbaa6dc4010a9646d484d849b093a576c33f52518566081ca6d88eb031a42aa529c0a901ee4942528ca510c16294ab11d5b708911fb63a687ecac430ac406a82deac3f1b242fe561d87d20ec2006c00d01bd586e47088c6ac3308ec0a382daac2f05cc11f56158a86584e2008446ac2304c40a65273880249cab07c5c10d720fe4473560d8c424b1290cc5c12431582e3b6911a88e7111c2398448aae355c4b04c6750e4d581e3af873b0566446cafd5571856a55c2b02c4d92bfd580e278875f24dd58060188484aaf706fcabd55ff8ec21cec3c255fd87b620029c8c739272157ee1598340abf30f6c33755f78eba17f2afac3f511cd57ce41c81b2abe31b044734fa18d5e3e82af7c69107ee108aaf6c1ad11d957ae0b9830cabd305cc0e355e78d5e18343a485f0a6030e5c98055e58d461792af1c54702624d4a862d0c502ad524e01d80872925494692880dcabc302ac064415d815603fc0ae55dfa006055aaeec60d0e921dd286dc0170032436aaedc20f0416006aaecc73b242554be3a0952eabaf034c16d52f180d64bc483a400d801a205aaeac4950e4d0af615e801aaba70eb422155d183860c22a6ec6a529b9573e018802f0c91573634186110da9572e23086d4ab934c7c991d3230da940ce12b90330be1571e42688e104ae1b5c0d291e6ab8b069418455b98aa201acadd95b8906b20d43ec55c38c0e47caae0c6c90ec617faadfc0b501ad56f61f483a8ab77058c06a959eab7319cc969938d032611e2adbc6690cfa090aadac133016a0542acad4ed2b2911ce23983acab67470c8f983eb07512c9e3438683164d56c600b8132ab5f4adc099520f8e82483aad6c23b02760b6a7ebc69b1fad48963a69224ab571da480055a9813a01b2ad3c13b0485569634a88e6ab47063412155a183260b6aacfc55100d6054283dc6b320f53e8630686d69247083419f4915924624541a0443f8e823e82217c42f087e19fa990c68326415676331959b8ce21102accc3e90759565e35a86d6ab2b064416e559382a202748884fa18d423ea47d085e2ab230e2c1d4558f822a035aac6c3bd00354626281939f23114c0622d84429197232c4774f0f822203b2782c1c326010c463b583109bd33c3c6f484ab1e090e4e1c9849eab1709d484b827ca0cb41940e35589a0a6111a1a1c923122a0d0a7d0c1911f414e462f49391033545f6433848f0ad245f4492522b8c221cb43419313274609fc494922b0479561e14d95858d3a1bc2ac1c1fb055606b442dc2f504ae213442d55819d2e088c69153298e164ca28d3c205234d55fe1aa8986aafb1f9c47085d5043a1b5aabdc6cb04ea4cc42ff557981e2043416f513d8ae644f2abbc6c7051e1a74376823d0c0e05fcab955758cb240e2ab9c68b0e621752ab8c725056e415c299556f8a8e55b6ab493a50a5a14bc24e956b880e006aab4c49b080a14aaab3c40100d61aa4224439180320e44a9c55658566458a7e0c47700d64bc4221912111d511e623c8fc0aac71a0c30887e711c24c7c20b86d4a5870b6c961823b027614c201fc2ab03f6249401f88690665558634e82070479557e3089333a4da4e8a874c1ad21d24ccaaaec699217e1c2c3d753138d621a0c9d186112625556e34c86a7148555663ad87c8aaaf182c87850a58d964b140e18607214954c648986592a614d161039344aaab080c34e867eaaa7151c8c855518e6a1844aa250f7892a43da93dc6a9271a49ec120554f8f661ec4331870b0f9155362a2857112231ecc3348910aa972a6c1fb8a90919f1a0c30488cf2665465e8cb9038a19711f48655549a61e429c91153338c12)) (q (ReplayFast.packedGroup 6 0x44cc54f403f9f7a00fa352d1f30332470c1f582db262e23ea01fc54906aa1d3415587930f6a157c820892710b2234401f89210b7e1cb486384930922123c7d68b150d4a449c2aa94dd0e162a8c18987f72a8a0bd48b28a430c0e06944ff806b0c0617fc9cd92d18ce211227d6c5490abe41044928869124e234442c83550e9a0aac34c969b2256485c29a8a910cb20c4caa2811f001a181cb858a68924344ac588403f8a921ed42af9041124a21a482c892711a22164494889506aa1d3415583f70a6e44fc89186590df61c142498491023e2484346948f2ab600fc521900114f2551c1018fad00aa3dfa800c7930d7e07ec473403f8a92157c820892711a221641aa874d05561e4c84a92170e1625bc189954525a20bd48b2860705360694b8586ed20021ab401f8a76a91f152429b83550e9a54a2490cb510d32485c54f83132a8a0034303970b14e91ed61aa87b512421fdcaad8b738f66292e2a989c6924324842a98b4926e22a72490d69b154621ae39f87b08fef1cb4155831303060e1c1a296c910d51ed65a2877916a115262a48a4b16e61ed439e9127161a10968ba85350d3e1cf41aa93a3124a21a4493885910ae24a447088950d621e743a682ab0d0e11a436a86db0c0e59347d4817f072e107c212865f01120ccc49082211ff21fcc3fb880910f20d3c189872f05a60bdc07b92a28f6b0d54a4787b51675523e234930d16752dce2a48b730e7a425459f4b7396e6523c396854906aa1d341558b3f2ab6425490b870b15360c4cb88892710b2234417a954522ca0694303900116795c461aa97098d7a40e2a47c549291e44ac586548f842e2dcc2a4948f0d7e2cfc53886992e16485c99d8a9b03060d1474a548f83ee16fc1aa874d0f2640e4ad2892896e715244f14a4ba91e15241aa8b731f7a292a5b9d313167209fcb7b4a4b96e6154c3d987b10d4e1cfc52591331551523e2a48b39167e1de62a9969a89cb139484641ab8e5e5512006c74d05ea0bdc3bb81ab01fa0032237c74d0b361664237846d2e120bd417b877903ae523ab84c317062a42329aac7050a324b063c981f70d12239a3dac355274624a43f389270e9a0aac3c985bf0e5a4c4caaf930d263e431c0488317062a11b41c2917888cf119c235900a8a930d543a6854d2a5a4b0435285490f6a537420085590a4e55ec82081f303f607dc49388d12e4e5ac48f1922b14e94b063ba952d2e120d54b9386b12746271c49492c10d021a9cb9193552e422722960d3a3124e23442a692c12e2255444e457278eea2732abed57d2a754d663969358ae232a44b888a9eae4b1594839535583ee4d5435889ccae4728ccb888a3eae431cb4abe52d186260d543a682ab124e249442c88d110d20bd43bb9545070e069430392d0ae131d342a28fbd12225a6c3d987b10ab219a435387110e7e4104abd892703ee234452196b1947e554450c559b906a140aa94c6bd2e12121cb588928906b1a6c23b83f107d2566c9b44187906a061a243d7090ad6121a32cc3330cb2197ca9456b18e0a5ac2b8fca01268627eab8ec72d0d1a1752b8dc6a7242d5c66101823c92231514488571789ba1662b81c4772e055c563a6872b2dad5c4e2af9122a5a31dbc51f92d122ca56ac520571188d24c32b87d709167d5c362b284630b315c2e34c8bdcae131af42b587c0adfb1af42b687c0adaf0aac1aa95270f4a5b5c8cb56fb82d215bc2a396fd2df55c1e33486710dd95c160b48376ae071a6c84057018b6e54542dc56ff845a08d433f56fd814a16e2b7dd0f70ade151c0b485b70b7213bc24255a1826a568401a56f98442348aabad57506655bde0b4837cadeb0df48028376ade702d4ac756f188ee1bca300c6c30c015bbe31587690d865bb61dd85fcadd7154423b85b8add30df41bb96e7852a0dbab72d3a31252238435886d704fe0df2b71c11b295d56562009594adc3214414354af8d7e52bab6fc0d502315b760318403088d5b6635090532db2006ab6dc76909a103be08680eeab2b1d0498c86a1088e110403183a52b2a006ab6cc3a50881592eb259624a32f549c8cb56d7922619647da8920adab07ecb0c53478d964d1a8c7c769231d5b4e42791aaada30aac19956cf8802152ca635693853641d43398f9eac330cb485387aaa6371b0cb494f9f8d3a0a6c376958707de01ac23d88f91f3e0df247dc1992c31193647d864d0ca64c6c3d156cd8d4e1eca474c11b11d15b2e38886690a614b0eb0c92c2ab931844ae45671ace242b2a9bc6b12a6d55f6308957caa070814a8156c990ae0b42b15c54b2c555b1eac68604ad87198cb6156c58d0a1e8ab61d2d308920f9c24456c180520a8ab5fc29b20ed5af61ac9638ad770a34b5a518f9f5251b48c756af8a9a553ab4ac6270c4a00d2899d69527451526200854922661c44295557b86aa0aac29585310ab2046cb5787bc8eeb1534b4d415b8c1a1d3481888d12bce0bac3ba415982b200740ad515f841655ea5b5c8e916d643c2139c6c717ba09cc0f4915ead271a5cb4956b987de120a8d6c6b123595ade0fd9690ad6b080c99256b3a082196c4938653218d5ac63c981f72b4b0fd4ad256af9f360ccab56d40f09ad5aae0f481caa4cf06b4af348fb8f1a23ec86389251232499ab54c60d0bdd5a9e35e87b8ad4b1d1c841465b8f221ee4493865b1249) (q (ReplayFast.packedGroup 6 0xd5423793a3124a21a419981f703fe080432e832f295e036c3a6892710b223443c990c709261244247834f06265514aee82f705ea1ddc30d861901fa06c427388b3107d142e28582ab06aa11bc9d1892510d20ccc32881f3295e036c3ed892911c21ac43a6872b261e145c206810b1522478c52d450b85560d5423793a3124a21a419981ff0402197c32e8651295e036c493874d0f26189c39591ad218e142c2498491091e1d349d1892710b224a444e86b10fb21f4c3e8883d111622ac43f861b0c3218340d883b905ea0c5c3eb846508ad21fe9d1892711a224a447086b10e9a1b543b9933307b20c5c273462785560d549d1892510d20ccc0fb803f148d15062e285c3069f0d3c3ea8874884317142e187d310520564616440d81b605a41aa846f2746249c3a682ab0f261034210872b235a145c29a84e10236144c0a690c700d616fc58844e186aa4e8c4928869124e234449487e70e9a0aac3c994af066619748638491091e12bcaaf930d263e4d6418b94e0895f2c448f18a748843036c237803f1f5a2d52206c0db08de10341c28fad147d1036237803f148e24845aa40db82d20d5423793a3124a1f6c3a685410e5654dc34291ad261e14d447d89090842046c195814d02960154035806701b62c3454891c32b660e2c1c6957a81b7031c39583552a6e0cac2e791ad0a6a1a149d1892911c21ac43a680db23e6470cad980d50c0e0e2c1c690930daa55ec313840d1f1a2cf206dc72b06aa54dc195811b235a14d434293a3124a1f6c9878927114e24a447088951f0e1ac43a6879315364d4c06d8a9888430d549d1892510d224a447086b105560ccc0f9896f021747cc998932481b715b432c846120f60fd438285c30b8a1b5444f84210c36186401e8083073a21fc44087d110521f8c06d8159095e138408549098a8211bc1aa853f139123ee2a088bf870a24e229fc72b235a4e8c49388d112521f9c358874d2626557c986931f26b2558c0488317062a500445f853e8a8300fc0b4835508de4e8c49488e10d622d0c2a08a4711f62a9c484811b2c562c5c3438461261a1b54ae18b54921300fc5538a4706aa4e8c492886912521f9c15594af065e0ccc53e834f0ca207fcb5d887514222d5247dc54702d20d549d1892510d2249c468885912522274358803f0e9a0aac189872f2aa2577417b82f50eee2d545ad81a50d4623ec08d962b26a62c5c59b846107ea15b47d848fb86aa0aaca57833314fa07cc14686cb11f5150601f8b430a8e05a41aa846f274624a447086b10f2607dc8998689124224245538b55023605340a5805501a6150458b959500c64d6c21f45418d12238444a95a508c20fd42e186d50846108430c8541073a221445f4fad86aa4e8c49388d112521f9c3a682ab0f2616fc39693132abe4c3498f9359218e024418b831507aa123c8054a1190621cb498986112162175232cc6912be915262df868d200111be01f83550e9a1dbc15585490cb211bc5af91df2e2a0e1428b83471486284458a446f88de271c428c16910a1145e348851691f7594c13b46598a9200fc1aa874d0cb22d345a49715070a0d1c51e8a9d05365c248f996b51252181c3108a7311ba547a32cc03f11f619645af8b152e2a0e141a38a4314234e3c55148fb807e1d3420588fb16be2cfcb8a83850a8e0d1c5218aa323e606648e195b307d6469420285312af607ecaa395ac91f705a42378851890e24e22a4c46f0a92271c284803f06aa1d34155816911f63eb42df872d10a22d7c5218b150d16478cb878a7912520fe480048518b7e0d54155879310a21a2c8b28929124e24943f390c710d21f6c8d585350a2652bc19981f314223f04abb8a68942328ccb818a10a2cb05a482085592dd626c2428ca47162e59cc4284fad96222d4451f855108ee01ac969958691f723ec396868d0a2e3eb45af45178a76483489a864d0a2e244c7c38fb52ae93eb62438a4691f7417c5aa454988de152447d8b49167228f4587829b0d3a478c200854b20ea29cc3399535295d23ee0b48659167e290c58a91e32c565b8c53c4851948e2c5c23b95868a9300fc23783550e9a0aac3c985490b7e1cb43468851169a2d2459c8a3d2e1224a449389250fce431c3ed848d226a14d43da965514e5214632c89cc8f6b07ec80083f32af519660b487b7064e0b9cb74454988de2d445a28a3f09cb05a4243c29b06f911be1c28425807e27421c2c3492e2900fe1aa803f274624ac3ee892711a221642a482ab070a157c272873d0d3e45d421291270a6a11bc26e8b0b090e28cc82d82e70d4a2a4418995452bba181c8c78b12890f0aac3a6835527462494434865912521ac49aa848689cb15241c2855f06aa00fc9d1892510d2249c468874d055613943da89c9261a4d6423685910cb21cb41aa930d262602449d189290d0616fc493874d05561e4caaf90c7062e0c5433788510a32400414347b586aa44cc4908a9f29ba2c42272c55f274624ac3ee892911c21ac434384690a6e1b5436d85990b3a186c30c808d09c90e167de8355007e4e8c49388d112521f9c2a4874d05561e4c3da88fb0b7e1cb4aaf931f26b2431c18b8385091e4e62490c72d06aa4e8c492886912521ac4344957c91f72d142a78b108f6b0d5401f93a3124e234434389c702d2154c3d887b30e7e1a9cb7286112d62) (ReplayFast.packedGroup 6 0x231e46385988f6b1a6c3da4a6d87ee239a530c68f2cdd297e2e396a294bb1c8cb2d4a578f323f5a523c1e32a1d290604194f480e31a5c0384a3f8ea25bf251bc3611e0928462b7960292ef1a1459349218d1e489a484c761243523f6398937291f71cb499548bf851a5c62453c69b0dd9227e99e87190a55222e2b9905490ff0df414d911090a70fbca74483f8a8e19c429547d987da120a3ebc1690aa201ac354959f029a02d4b1447d18ec6587a3e7c477088e110c96983ff28f24da23dac4770de11dde23b85512dd616cc0b1959a8e1307b416d46a58ae24dda34fc00d130119761a28a568ca30a8c1be451580621452326c6c52b0d189e0f5837c8c3718343058ab28c1f11dc2a8916a8b8b14d41b287ce8b871e642a596708a8300b48e0453f91c2144a28bc6830c224d649a485128a2b00a424245138d66118c36a44e186a62982257c69f242d127601e928888df46ac9b09556884b0e5c303914c8843154c3d9440d855643621d5c55310d50e162b99340869f02a4927432f83f60cb2195c68720f50c5e35984632b990bde10281c485a70e241d5428b851e1bba12cc69d0d8e4eb20ffc4630db506c614084690d0e1b6a0c3c6b10da9047e043908c82171a1c51b40db8d7a5692058c7990b921b2c7ec400d801a1092038c6c32bb5003600688be807f1a2c51f400d8e56036c1aa874d030e06c429a86a5001a1a440ff400d83625c541a3800d0a962a42006c1b12e2a0d1c06d8583007e155c8f18a5b15360aac3a683552d7a249c42c88d11252237439581b10a6a1934a5780b100d6478c0c3810b2e2a0d1c06d82e7023e157c8ce849115462a6400688f9062e0c5499680710c0e18848788aa080e35c541a38aa303f61afc1c295ab00e22a820d8c72b01b60d543a681b1030e042c3a6825905160b4c8e196bb2b660e34202957b03e607ec992829b14d90b4e1459715068e25b2145c259030e042cb8a83470e9a4e3c200806b051607eca57957b023612740a7962b0226035a145d1e30f321a8cb3a8a5e84b3061cb8a834704b22c349c78a9a84b3061c0859715068e036c2af90411252237412c8a91162a47ccb5d86210c0e29a48788b1284b34e3c4b7420190a605520c3c72b01b60d543a689c90d1608043a6835501b61cac4e4868b05a6272434585bf02161cac06d803f06aa1d34155879304b20a2c2b29041030e24a449388fd0f69061e3a68355007e036c4e4872b02160964145868b030e160c3db904112521f9caa38b1514d21a743638203048208f4033817f031a1754ab686070c1653ec589848307c24d1c2bf428b8e561a2c2c1826f03fd096612c8401237a559c1f383ad071a55ec0f981fb2a8e41d212cc6a900d6478c1aa868b023a16fc12c96bd12521f9c80083f30892448459f4259823a29c20d8c691040101c6820892911ba21341aa874d035a43c4307825904ae01c41454187ae2a0d1c39580db06aa1d340d8868b030e0b4e29a81fe830f0d540c382018a7a07fe2b2920c830f0d540ff8a9100d610048de956707ce0eb400c838d030e49ea0ffc11d153506c6b8a834712ed061e0f9957a823b157c29c920c82175c541a3872b01b60d543a686b127461a148d68929124e14d429c853d11c22344085931d0c0e1ac408e91f3095e2c4459d81fb080246f4ab3957b07ce126c1d6411d95362a4454f8799237a1aa422d90ad0db619cc13f907482174e8c49388d1261a16449ac40db807e0d5423793a3124a1f6c06d810b296e2d32085c0db007e2d3408580db070a28f2085c03f01b62d341aa846f0e564e8c06d811d0a7e46b429a868512522384358818702362ce454e8b450d46042c339867d1f05061e1aa846f05564e8c06d811d0a7e1a14492886912522384358833303e62a740858b44823b0aac3a683550e5611bc8d686852a6e036c358811d0656144c81585bf153a30a49c78b44823b0aac3a683550e56145c23791ad0d0a036c9d1892510d224a447086b1295e0ccc0f9811d0216138208eca5d23c62a4a06dc2ab0e9a0d5423793a3124e216446888570f2605a406d81b10236047c08e81ff06261cbcaa89133030d07fe0ff80db06aa11bc9d189290d6200fc10082d30df2291c1fc92c085a708040ff80db0362047408f816905561d341aa846f2746249c49486b1007e1e4c52393550842431a100c1ff0362046c06d816906aa11bc358874d05561caca9b83850d0a46b428b832b0a6a14547c6814d0296103450c8a331482034c06a806300d25a5421f41ff81b60d5423793a312522384358803f0f2607fc16986f90e5e0d3c34383f704010b4e10b80db0362047408f811b02d20aac3a6835508de4e8c493885911a2215c3c9832f062655440c3d54505ee1ddc30d86190a16123c2b492252d66170c2e285350296031c0c382d28a1703f465c432f83fe085c06d81b1023a047c155874d06aa11bc9d189270f260d3c343832f0e121504863434f83fe00fc2068aa7271e2c5a197c0db0362146438281ff06aa11bc9d1892911c21ac401f87930403239c0f9840d02162a9a0ffc0db0362046c0b482ab0e9a0d5423793a3124e24943ed87930e561a148d6930f0a2e14d4289814d029647b40358067081a2a4458991f32386035495041b181b60d5423793a3124a21a482c82ab0666197c0d886fb0ad614820d8c50b0556))))) (q (q (q (ReplayFast.packedGroup 6 0x4c7c29a9300a0434c3c92787410c221a94345914d0d6645f416c891b11c2144c36b86d514e60a0422d92d714790b66200930f249e1a943a0868b03f21ca48d590e50a6a0d24a5d902105b228f2810c6110a2623cc44388d1263e40841cb9667147145f63a0924f261e1a948a689b121df1a2c8be90ef14e623c43ed91daa2cb46ac0bf891b0fce55ca8a6d30f249e1d0430886a50d1642c40fc872915e22076289861111e623c446887db204244dc8d58aed2cd22b9a352c1f90e161a948a689c503f21a94b2c83850e163efc3a0930f0d161e34858924f0b7e1ca41fc899d12aa270c4c381fb0d821d2c24782ab10391a9638581f91f7e25540fc8741261e1a2c858924f0e221b044e6899d22fa26c435289c507f2489c8b28938a2fb16fc8be88ef21dd0ab63a583b70d720ab2858d0b103f148361a88ff283f307e44e950218e964082877c6b321dd467609c837c8a4316fc290517d8f265ada8b7c4010a8611025a1c4290dd52b5e34e937a95a71bac37680a50905197e33e84408be3151c83e449385ce4cb21fec363215107060e095aa87e726b41ab89648707181c24942ad8c1645ba0fcc1f90aca07e42ac924f0e8e1d042df8711055a4c3c34583fd0706255435f8357207224a449290010fb60fcc32f91aa87070ff41c1966b13390e0e1c183fd938a15ac0fc4383938e493c3888987001a0e0a156c1f90ab2493c39f87130e160ab45a691fd15f2003456b8361061206f42b5956f16850ab656991fd06c2467492787411396267430586b7055a17c4872834907fa24e2569d17d249e07e4906800d15a548368be81f923fa15ac577517da2fa48348fe899ca41b493c8c1c00d130d45f68be81f90ab21c4c3858361233a0c240de82ad2ade2d1a156c2ad20d145f68fe899d03f20d442ac870b138e55fcb4b81bd2add43be30895ca87070e0c4ce5089938a15a44e14ad38ad62b42565caef0a722bc23ebc22b011208a232fc5350a551966ab1917c8a431a3c7f644938d864da2156c2ad124d0e0e2a381312c7e57ea157c7110e164c9a156d031249e1d04389870b2b8a59ea0fec10502be422418e41f983fa24e43948741249e1d1c98781fd055a0abc006868b03f24b7c3c785bf058a0ff490687bd1252124c92f838314f22d240fd87d70cb22c521c1c7470f7a24a43f3868b241a00342df91572626557c9869563263e04240ef809107b219bc1c196e08927493c3a0849315a61ac4ab191e31595124e146849186c20dd21fec35106ae271c4aa828d06e50abe96f82af07f75bdc4e342af83fa0a6c49c42ad83f226720fec1f9133a4c3c3a0868b0e520d24877924f261e1d0434587470e521c2c1a490e526de244c35b8f870f7a0d44abf969712aa070c4e541f9a61e493c3a3874103f246ac4898f870f721afc98b41f9a49e1d0434592df0e8e1ca48fe931d2352081c1a887bd12521f9c0fc8a7303fa29e4aa3869d2ac20904243921d032605ac23e943483fb1ac491595630d5229a20fcd31d0e26595c3a0924f0e8e4c748d483510f7a24943ed90e520b224a44939565023646dc103832725be07e4354922b2d7e460c5a441f98d7e085c92787410d161d1c3c785bf0e7e0b14394826f03f22c340b49563090e2cfa0fcc53b069a21d456581f911ce14441fd83fd218e0ab415741f98cbe07e40fe85210922124c3ea531d92724c74992c53523214c764e291fd249e1d0434587470f1e16fc4aa86bf03ea1ee4af88928a4bf1ac435f8a78a2af1d1cb52925f26b10e0e800831d0706455c42f52dfa49e1d1c96f96a6a62f47f44aa52dfa5be493c3a0873f124a1f6c4e8899d23b646ac4d885392122271296fd2df124a1f6c9278741261e476c8d590e5136214e41a489c505b224e2987c73f13a14b7e92792c38e8e5a9a950c3492dad487614d921d25414b060fd95f0969714e45a550bf86be42fa8a9c47722a54a8634e94f30de13c6e78d8e8ca4e720cc431526d8a8e49460b485b8a49f1cec4e751658e1e1c348c19164a4670d244a352278b7e0d24960891b21c9489635887bea42f0d8cb8251ed814a121216cc71105b246d28efc0ab23a303fca3851c18ea65b5a16cc54b00d64b5cb3383e72382054416c80d5214608ea8e0c16102ca56822f8c91b11ba1d24389870b2b8a17c23a0c741139146f61b290bea3071aa48c1519d86c246723ebc1690e221c3c38695b92b76567c3eb82d924e64b0c14b8478a33b1c4c38595d0a31f1b9433f5183ab724942157c2af0fa945ae18e886128714596adc87d6a29b1b1499e483f8e221c2c2b8883f267944ce36687c8a24312ec26a50d98d0a579c9b087a2a183025403a50b186be47425aec74724da5a925abcb5116ae2d725acd3ef16b10dce0b48372a0f71ce483d50ad9f0e28fa83dc75b218141062b990550cc61082815c29b2cf122de29b903d24661ef445e87012e25192e02895ae8a3b22dc28e91e90f7e22f437b864b23053f6600780ec9faf142425085809f834a146b14fb186c651327d6c54d0f653e662b1875121053e0e3b087829e0b181c4904cb98a7246aa614c1e702f2096c0e24839902a20e496f4b3b807201ca593c0f101d61d7c4474b178e6e1eb2589cf9921e12c4606b8148956747bc1a581832d92246254cc5bb028616ca549c8bd2c792a462478567215d15deab985772355) (ReplayFast.packedGroup 6 0x199488489f30dd62dec6715531820e52360828c80a0c7073c83190d098f72d1c3058b4491b3334c46c8cba957b313ca988c7a95730104024814e956b172455a8abd2a8a184455c53f9815e142a979c2c5272d426ea4683ae9837306c60895771826029c5e28bdf05e64bcc60c88052abd2fc6ae68c2f195a54fc65695a5195a4fe45df8bf102d2426a55ec5c9157a2ad284dc09500f6451c38b909b1f7e15f25f8c1690cca19b4375910919c62fc4ac153f9ab5a32b284dd3f92135573665693bb07ce17248038cbd08a2332aae4c6832b91572e38b866d06e21f22ae2c0f7069d56e62b29630ab671fd402c55afa00e32c2ad6c3e7277556ae2e385c92b5553fe1e794feab571ba486655a58b8e172ca3c534b99c64d2c6654b658aca2d925f8cccb19be162c66a4be997e2569425284a717d1569665984ab17d9568608792368ffb1ff402c559b9362274429d89c4aaff19d4332870f2afd49c69388b5aab2b199438787acab072dec4f9557f828211243d6826e96fb03e40578b7c9463204451853e387da4f8a5bdc5c70b922dea41dc0b320990a1e07d82f1050e0c8c41d8862aafb02cca1155438b12550a1e1c5c90b960f0aabdcadb1ff155de0f3826320c555d6173831caae300e402c556784ce45a2a1cc0ab2871557e16780c8aab701fc59d555783ae1f8aaa3c7230e1e0b7c9f24ca787921914653543981fe0322143c1d505e206ba100c105011a08041435361810202345d944918cda1994a1c849126c21bb2248c4910cca2f748408abf83d24c5a248c2950e2e1c3c3c08491157d551630586091405432686482f8aa6f0c4c51755358dae41147cf553185e62f92a94c7170e1e1e043c1951f822a4c22a87c66d0cca1bc40519308a6571c5c2e385c90e1e4cac3c054fb8b9217340f381c8a7674ecc60b54f583ee586255fc5c90b9a07a40e4407381022afc039533d8e46171c2e6870f05ba0b7c92d933c961302049fe8abf8ff628c641381548cbb28c4584865d157d4ece9d98c12a9e71d5c35d83532b0532966528c1ea4c7498c1ee83db1981498e9318cd2a76b171c2e593b4a7f3171c2e5854b075d329660985ed1855307665285d118792b966718cad0ba23122564cc1d18552a3e33b872327f113862708a8e950b2b94542834715915386150930895f70d2457d54d9908a08aaa5dc9212d320e1aa5bc3d908e152be1f8864583de191264ac5c70b9a4cc261dcc3f171a106461d4a3194620d2c1a48a8e99232e5464884191929523e0f481c6a8e30fc4322544d83ce418aa1cc5c90b9a0a7c14a81c6a16f0d8485b4c518e2e1c3c3c141b7836e07c214ec5c70b9a07ac14e819c986b30d42e88c50a86b14f458c53f9a9b20d02941c7170e4617242e6830b197e4a0a60ecc1d18214fc633293f0a7df0b3497d53ad8e461c3c16f537b83b620028a6c6750cca45329aac5cd0b964d529bcc2cd18814dde6588ca508322e62168c2a9068e0b429b9c6650e1e05143d64c75989231d410f8ba6a6c307a4831535b805a00ac3215355a74a426a9a5c6d318e94d2638b872304ce098c184533d81664452998c1eb033932a662185d119514cae3c183f121994c9e05d93f8a63b0fb4244531787de1912987c66b0ce61bb2986c5730f954c0607f8154a5bf0fb48658506a1730fb485c505d8d0a4172960ce2f1a0e087c720526b9ce23da42c78f749ecf39c47b785971ed13d862ca85931ec93d76247926a9adf3d9c6b784511eb935ce7b58f6108a235ca93ec75f0a0d493e31495f6a457089c02c522781fa4a2290ec2f1036547d605991f4a37b22b427649178d76245a834c34903ee0d5c828c6bf0f753e3635b81f70d2a3e32481d06920a2240a1e1c3e107851bf637e87a48f171d543c551b18f325824299519783f21e6424a85750eca55c4b21452d8e9e1f02202d09b0f3214b42988405080e15fc15e87670e4d45f62df9664a29b018c22450e592261ea23f0c7e1066119162e485c70c8942c63f389208f771eec85886fd24f942c681c86f70f7542161aa9378a04f42a40e3502186c65c6c3b381f92d2e0b747de8fea9f3f1a143d24acb8ea64d2a51dc6050bfe0e3ca39491786a610340d690d304ad207634295488fd707b40ce47c78e021f023c5c6b9204d1d068d8851e8e7f1e64aea473baa4e465ca9887a48d4b2da43c545c5a14e0cba16cc6c5210907e616c89cd0b8a1a943a0930f216207e438591bd138e1a2c3c685bf0a7246ac48d899d258225522e2d0b1133a0b644e6873b0d4a1ca40fc930f0fd6493c4e286c52c4a135438587c70ab2270c26e91291e6226c41a48f9f127114fe305891685b31d04987868b216207e492787290c221fac16c853f103a2bba29fc7eb261e493c3a086110d1614fa16cd30f249e1fac3a086110d160b6429fc5390a7e46aa16cc9c50fd64c3c92787410c221a2c2e2853f05b1171651d87eb03f21cfc987924f0e82184434587290b8a14fe29f891a8b8b44dc8d585c5161528ee3f5924f0e82145e3a584dd0a2d1fae35289c68e7f4c3c92786a50e8242c439f90210c221a2c3f5851311e623c444387db263e55cc8d590e5072e05fc29a826f0a722b2c1a48a3b21df01ac7c5c6a92c451fae35986110d161e342df8b3915e229cc1fc90ef258207ec9138f8b0fd62c3c48d8a3d11e2221c8d5806b0daa)) (q (ReplayFast.packedGroup 6 0x21404187850b620fb427f84a115b2496c56e8bd519320d3c6214add887a0e5c137914d20992b666008bc9015e4a5a1e3c7230cee0d043908675028a14c408b88a90b8e17345d583c724b62ecc9f085b107da13fc250940a878f22a40a28bbd176a4dcc39185cd0b961c3c7e58b0a8787015c33a87210cee1c8c2e385cd0b961c3c1e3925b11b22b640628add028a4dcc7e5853106820f0c5d58bbd176a2c2e5d882cf150e2a6c553801b069214ec030806314650f0e3918057078e236456c8add0e4219d40a285310e1e17342e3925b1f964dcc21e80850f0a39941e18cd317a6310464b8adf8ba24f7a3c2c7210cea14c421e83970cca1104acd8cc28787173402b85c724b610f402a8b1b078639943c28bc7179e52845ec4785887a0e5c2e387851976324c61e8c1d27bd1e1605484a90f092b765c1801d18462f145d780a9010a032c610880516360f0c408942b183d2b662e685c724b610f41cb870f17061c8c09b8bc518222ebc60c82e3157b0b3c0428a9f1842399456448d98b9a015c2e3925b1706007403e87210e4622a4062813722d2099c60d43c78e421c3c02b805517061c8c33283c7182a308c5e28083012202a45d78c2121a222a458d8c1f018a04ac254813f0f5a1e121e3c0570cea1c843918145026e4dcc29880c511520f1c46c8bbb09522af246cc4a1010a020c6358c6d078612a463443c78042236455e8085010631ac58d83c6957b2ecc5db8b8d27c12366390805700aa008438b83b309a60f1c0418bab01522eec0488784915317342e592048f0b0074010843d0b8e4bd45988bf318e22cdc59685370d1a1cb43d190492bdd0f1e6368bc918de02a45f98b370a722cb202bcb83003a10f433b8665174e02241e388a916360f0c3c28c69182a2f8c63684a911b2050c5e4824101524bd402b8a3891b310f41cb86750cca11245858c6e8f0b22a473283c716360f0c5c1807d250653ec55e88d90e2e1c3c3c28b89182d236694194fb0e2e3994387878516360f0c5c293bf0b8e172456e8adf15b230d446c4b898b92308c6158ca50ee22b7a5c2d54725061c5c732870f0f0a2c6c1e193bf15b22e145f44abda50653ec9d98abd17f20bc462f4abda50653ec1b88abc96371c5c3908b8909a522a65c88ba6878f2e9c0458ccb078e01f41f688a9022e2c6c244947d0cda199498486ec963722a41e3811707da430c85a92ca91532e0c61743c7974e022403f808b170610f41cb86750cca17241e388a9172216c41e185ab0b4a2f7c5d78c15183e30946138e652aee12ac20e8ca508922c6a5c8c08b199522a666587170e42169486884d6878f2e9c04587170e420f1c26990d119950f1e5d3808900fe2e0c21e83c717222e4c5cb88a917be16a42d78be916162fba5cbc43d0b92308c5dd8c6d0b5216bc732957717d2333c62a841d16352e4e21e83970cea199422485af185d22a62c1808900fe2e0c00e8021087a2e4c5d78c15183e3994abb8381095232941dc88891152139a5c9c43d0b5216bc5f48b0b19b52e461e38583174e01fc0458b83087a0e5c33a8665088a30845f58cb1177233042548b930b462e446624b93887a330c585c41d16152e46010807d171e451c6024b8f894e4fe25c6c3c317130f849e043c78b92172c1e34b8787c60f025c2c43d072e1c5c33a87210b52050ca04935507da2f425c1c021087a021c0408b91177e4f645c18e652aee2e945c790d117320e042f68b97170e54145c480af170a2e341dc92ed27892e368688b99094212ac2548ba1173a16941f6811509fd2e165df8087172e2e1c9ec808117062e44abb8b8f1cca2e948688b990bda1c8c2e4870f170a551c5c982e125062e3416682f115052e5e0438bbf01022e0c9938bbf010e2e440408b832aee2e3c9ec8e65174a43445cc85ed0cee1c8c2e48b89172a0d044d38329172e099c8964bbf8102426c5df5109a50653ea1a7c2cf069d30d621e8397183a17b461a50d18b92172ca66509b8082425c5c84e6587de56aa5c8cb91250a4d82668d24128c932b61e6908a99030f448454c7f84ce4f3a639d5df019d10f6656953f195a569421e4c378b8e17349e6925b21a12fc604b956697a3134c2bc4b7ba9461f8a21eccad16f6171c2e58c3717a210f49ea8ba4973702ac3f4443d995a2dec61b8bd10e2e1c3c3c28bf1276a171c2e583af087a2e745cd8b930ee2165c2a889f2986f1c5c33b87230b8e19942e485cd039e31cc0f081e303ba075c6328c37189e067c0ce95472aee31fc7324c73839e171c2e485cd190e077c0ea81db18e6316c62281c92aee067caa3928318ff04f499e4bd1995a2dec9da8bd117e2021ca98926310012f465f89531195a2dec9da92630b8e4f448848bd118fe3204668939b196533460f18bf1010e32b496387f30fc6201c2e385cd0b964eec1d780330816016c8678001042e03240ce937898ff2fc46568b7b276a4f446688583010e54c4931859718fe1dc40f1909b0a4a009c45984e9094215e284dcbf1195a2dec9da80870b92301cad7803b0b8e172c96387f3213544265f880872a6232b45bd93b50b8e172c1d7939b081604f4603803b00b61fcc88492c71966165c6585109a212078c9fb510983c631fa5bdccad0b8e172ca3c8cad2b5a2dea5c8c08d010e2e425f6c10701f22fb25bdcbf102a616f45f893bd0cda) (q (ReplayFast.packedGroup 6 0x196449446578d66118ca1246538cae194cb4e52e9a8d210649745567815e048a1a1c1310685557e0b9956ca46b171c39c87268f7f0ae439b911b24591ef62af94a30f7a1efc45e9234aa870454a3550c580fe4314aad524d86ae4932a98c3752a5707ac16e54f58eba188ca73c7390f01536639b90d70f06476c1bb54a38abe24ac839452d8d6e14b2a50c109284151f60f295e8a8f30a044204047808e01b20ddc1bb0c5a58d2a29c3ef0915483eab282070566483c35181992b4d50962cc961b0da95076140959694db1e4453653f7814a4ea41d38488a7c301acadb919ea7bf0ffc1ca53d985e22df29eac35f21c54f460b281612611495e34292571f3144163af84f122093a667528e990bda39e29e6c75b0f0547ce31891f2a783027c24253bd87ce12129ddc5150b694ed604e82a2a7673ff4ac753b18aa216e29bcc73d22954dd60578120a6e70bc4529489b90164bfa3aac2cb25f51ae63aa83b70d72159c1fc848f1136115a9b7c1f9026a454438d91f70f02045c0b29308a6c3348410f8e94a04b2a3c8d949058e6240923f6c1ab0fda24129a6c7972c8d409e1b69026a03f0fb480f533d81f603725f4c2a917d14cce0439542850f075414346a58b061a92156c72d055922de2af88b695671ccc559455b88c2156a168c53705a10b8e3b282e2908307dc42053278f6e56e251dc6711475436639590d8a5ff03dc97f532181564f6a98cc2b305b92af61318abc963715d458d502185624082986c1f92c4147260fc91c8a36707e48d9521383f2484a957c1f928394a860fc93188e8707e43a1529d83f24aba94bc1150f0d23f60fc88fc91f707e447d45c38d42170a3e7c69b0f9d4a5633896c2a1d31abc874526f83f255e216fc1f905bd3f2e0fc8fca81b71e3c06d48ff8e6623fa931c7912be1493e34b952a8fdb1cbc3f652418e5a4c8290dc747266548560fc934ca40b0e24a3b51db87e207bc8614bf5883219bc3f9805b000a2fd217fd41105fd45360fc9424995b023c6565109883231b2879d0f31e423ef489591091d2e2a1c1648f00a213068c0d0802b03d6004476d806d2df143ce7908fbd057e3eac0d09581027e0cf419f871321bf19ac3d7490f8262243a853d6a521e64c7a84dc0a9210f03dc97a506b8e161c44269506192860edc49d505185fa1c9a454c17111510b860fc82e0a09312ec8e94f89938e270c26e89ce97f307e49cb4bbb8d362eec86f85c900f240649ba8bf918523fa44604f1f8c5a3c7a7c2d10d00f601dc244848300961b1ca734f4bab7258c42ae89ec9cfb0f449254e479a3234dc3b88d309c870404166831c873b0e041e5839c9c5305c4a06860b036536961e9808f020a1f8a667c38128a53316043808f1a593266b45857a992700b4015864691a71d2c35983b70c1a17bc469845698df0c1c90a830a954b1cac3998aa498db021ca3248c387a60f6c7a5455b87ea1acc22b433183aa0bc4191929d01c50b46234913f0ab6413c461971684530d140fb82a903061cd4347891b1232244c3f3884310ae3ed47cb82290fae0b4416a833107ae077c0808b9a85bb07e416e4c6b87aa0e624c6c9f7131a0d544d14c6981fa037a62ac7370c0e18243bf875d134d30f611d824102ea067a61ac479233d309e01a81ef0f01307e7dc8780983b39246a384511c8d306e1858cbf0619301617693c89803004c20196dd276211225fcc69b0d8611d431586ea97eb10641e9917897e7198c3398242881b10348538f8897d735d47a382551d9d2fa639983472da92f9e39996c497c70d4caa44be1870e060c7da8f84882b1e340fa86bb08292f4e3b383630f912f4625b84fe922f07ec48b478b835a1e2a5e7c6990d8a1bb25e4ce811a2a088c76c4bc785920b2c6cc4bc58a6e5c4c3808f9096872d0c5694bc38e6e48ba5dfc34711a92ee6303904691ab0d5c5dc48458a7a11a47b4441586961a442df8183082a3e5c42291ef1236210c5df88e6908b104420e94d90cc110561a58691119a23544439061108a2464115841523dd2efe209822a977b1d442b1936e97771b0c9274bb983f641423ddc3490f752ede8418bb5909e5b125d9c1f90f012ec63a992a0975f1ac436b4bad8e6245525d5c75d0c521dfa5d2c6970bc92e865c9884f23b52e760c1857697331c048414b978abe5a925c9c56525852e462b286bd26dd08861108e7c971b1a143d44b899c520b3c7214b858a9a2cee39b87b0966f04146d24b1b8eca49ba585c69329e91ff601c807f0ffa2cea56fc3c109ad2106490834510812b763b681f905621cfa56cc68520d52b26278921a957b025cb2e48d9812e0a8a169c3df05a522a69819295284d1e160429496878f079c1b883068787116c2d942e386c64c3202bcb83087a1c8439185c70b9a1c3c02b82e317be050409b8bc3018a2f9c4548bad01060f0c5f18bf524b62f847e58ade87870b8c042808317d639945f1434f8ee2421a171c05705c62e0c0a08c2e85c7015c5c1834f026e0b8c60a8083250a2eba171cb8318322f1402b843d072e1c8c2e385cd0e1e496c46c8c1105c62af45d7434f80ae2e0c00e843d072e1c8439185c70b9a0314454834f178a2ebc05480850106308460a925b1cca44246088ac91826306416780c9252a50321a7c7210e4603141e18057003a19d42e385cd022e05149b98531078e) (ReplayFast.packedGroup 6 0xa1c28f84b3058623b439b87af0d024d9c1158aef21be083483c89e703061cd43318ad114e2233c8368367167908ae0c1834503ee0e1c5f0886d0eb61d743f388431f2e08ac20989d31f1a2cf21b3c367125115a65e1893d050f0b0c39b87af0cd62f0c2f790df06821c6c14386410abe15a449f8ac9127519065e193670bde437c143820d096623b432042878f8216fc16187370f5e17bc5e182871f7a4bf40d0907921be12cc1fb87910a3e23b434087b10a6a4d9c0c1886f0f8e154c539925f14f2528c2349225112e108c74a8929043645f23e3c3f70d7e07d453688bb12521f1c28d486f8e6e17bc19d90df0f62157c2a996308f8317bc161873720f2437c25988ed0f623ef45e189411f7a154c3e0855f13dd1f065a294a314ea22f45e245ef8bde1e7e7de89c88bdf1e7c2f7851f11da1cdc3d78681133a2f843ad89d28f3f17bc259851f11da1cdc3d8853526ce1e7c4378af50f82154c578486f8bde1e7c7de8af28f83157c234922512121f04494479f91da147c1c3886d03ee12cc39b87af0d023ef49b3879f22960fdc3c88b4516921ac48be479f870e21c4496886f117a157cb89922523ae2d443af8be08c830fdc39b87af0d021ec429a8a250aa61d4c3cf851b148628f4320908308d21d7c494890911c213648cc81868f3f22f4a518a3c8bdf2f0c49c451f850e25ba259c28711da1cdc8938fbb0bde25b2161c7372296147c1438a9d0f3e147c08d828711da1cdc3d88535224e0b0c2af94a3117a12ca484cfa324491e7e484851f93aa147c51c8bc30e6e1ec47de82870f3e068c0f5919c8f3f1e7c79b87370f621e7c09e8ea305920b3c6d34a398b064c9a3cfc5830f3e147e2c182c38a3e0a1c39b87af0cca198c3ca90df13a61d6caac836322864adc2bc813305863fba484c2871535218e0fb96d08f3f1edc2be4641891e28e2110d389044208741118d1284430884684452da5d63daa28fc909050e1cdc7de91270f624d9c5e1876f0f061e1c3ad875f0eba4cec2a9813d02724ce41bb837d1f8e2fc48668acf07de091c837857b16ca1e7c28f92eb138d147e6a78d8d1c5a39747268d87010a218a259d54b0a3e2a6a143c7370f5e19ac33486631f7a1ec49b3855325420a1c16e95d926520b6c15a91f722ce435c09e80d50286051c27f837d2dea07bc866844b2d8e3f4404b8052850f4a845c287370f62154c7de936717861dbc7f58aeb05be04f406a814306fa48fc0f5816f0966236c86b87870eb61d7ca8b901f09fe2b3456782470af60a1c2968a3e850f374c71c82871c9914b60478ecd1c4a3c5c9ec8e0889673ef45e187370f622bac16f8143247e00641be81eb1fd64a845c287af0cca198c9b387950a5a4c1c1f8849f0966112a296c7370f623ef4303817f170a154c47687af0d02449c8fc91fb23fe271c4e48b6513a6272c2968929124a1f9c44e90590baa1bec58a8b0d0c822cb258ad12313612bae38d82b50fd6435a574c2230ba317444a0427d839209f2567c02d00660a8a525ce131c3e1b4c7134a3f9e1637fc1438ec291db0d4451f87370f621ebc33195590cd60d444e9898706aa23b44ce49d58e6e292c3d846a58d4a158c2af89d4959b13d45b24a6b8b1e16347b24a698b1e38023cfcec31e163a6c3cf8dfe947f1d848f34a3392d20d644a642f785ee2a02426c745109a1d144c149f786aa259a426c359135d1d161ab8353133109d69ca81a3052209d22f7cbc30e8a249443485ef070e24da2f7c9f70e8a24a43f387370bde236c1068607124229a22f7ca3f13761d145198929109a1f9c1628bc30bde2b3c7de8acd2bda43cc1ae8a6a959f1d1449487e7146617bc534cfbd15d128fe3a289290fce4d9c3ae94f514d228fc5914a698d121d743a28929058a2f0c39b8a6915d2437c35887af21e6198c1ae8a6b050207d4ae34a698eba1d1449487e7147f248430390d685eb1d4c17a47c189b21f9c62a89208f7f1824a5d420d8e6e08323a2c9b713ee4d9c3a287370f7e1af42b292250f821d4c56788db1f7a181ca5d8b228f7f1efc519d36716291efe58c84630d663f0c5348689070e21b447090348e8b1d1486f899a8e8b4d9c51f86bd0aca48943e08aeb163a1d143a987bf159d27de5e18a3290c7076c0808325292e218a4efd1c113ee15844ef51c18aca54ca5b4c5ab0fb12d965b48b649ddb004c00c821496ef00cc01784fe96cb2d943528b768f3f05c4143426d84da443433f464f8c9e1bec3cf851a9d1b1ccc1a391c09b5b3a3477682cd1b5953661ab88fea6ff0ad40ce46f582da05ac9bf930909f216c437a5219892a4d328ead1d5210917be304892089471d2c81888d1243217bc2518772a47f189c0ce51e7a9b20dd286fc33b13a523b619f813906ed0d9e3ae87e7109a24848f3836703d21e021b3c1a5038a23b41a882be841b437c91640498d9608341b381c3247e562c024827c8017002c0d951cb8062472aad7c1ed05c13e661a98be8976b2ed47cc55ad820e4232ad5c0f902a92d4e9348b5294b30fac1c683ac89c314c405c80d685ef13841aa835914b1080e10182f6ab4f021c5be53ef81564fbaad2d21305ba0ad40e2559781524f6aac1c089211555e607e83cf0952139aabbc593020e4e62ab1c08b28c946e63a3855f0f71219e2a691b88cb30fdc358865910cd5096ab189288cb3)))) (q (q (ReplayFast.packedGroup 6 0x40363959170936f11844db4d839186360c400500387d25642017c033005d3eee01680290a05191e1f88647005f00bc2814ed1aad237d2744d18b0fa257041df80190389395e72b90ce9cff4c742224e7b9cfe3a2473d81dd1da13e7ea8c95c09eab07bc1b34f4d820a40327a4c1e702f53bf6332867704853bc611782370cfd3a3e2b3912e8013002420e92f49cc719a48ec4d798cc65a12590c6110c1a2c822fdd18b0bf5344e6bc8d129b5f0f8c1e245fb8f2e57043e88fe90bf5241e0ba81a084731a0c396890726b108c611c823094ab24d41a38948945f29541a38a2e9b0b25f44d58345128d360e1eb83d11e913606a07814a97132e246c08d83059236126d1d301200651026cacd951b4636bc1668e8e9a9739a46a584551cc536566d182cb05923652085c6850d12042a75cc68526be3ae25cdc0ff17353ae63998f9e9d0f0414a2d4da39d0e368c1678ef0934700444d14d779eaa0f2c7a64d139a2635dc07d8d82936f118c4db4ead8da2118c5564e7f9d1239fa72cc4091beb004cad84841896e1812304c9691322260c499898f0c1221026f3ce631b1239648438dce9bbb377477e8df505e23ae26eecead1bce0bac6ee4ead85da0bcc7564fb5842a268e00a81328d0f3ed44db89751346256c4fa86872a913ed6234859512a6266c4b688ff137d197e335865e9f471d9c6374f97818a41327b6c5cb21b5237e09d88de9c57023c07c8e2a9b2f52a46cb4cad811e57f2461c08f02ae20ac416866f195a230a7a8c08f1c5535160468d449ba7374c6a248df9712237a6cbcd97019d3c2e51893c49af303fc6bc4b7581f22dd40aa4dd38122374a761c1ef00693a260f081d903be3abc7444dbf9b7e52a2002c66f0fe61074a24800522f139fe73f8eaf839e4e8469d4e7f83b6078c73f4e2b87a620026ffc1db059a37fa6ecc2cb1bfd375e096801a950717b45414da983ce00d26cbcdd91bae0b3c6f14b8997120b2c1668e2a9b23365c6d481dd1b21365e0ed81e31b2d237e46f8d83059236026ecc2cb059a3762742d1510e3647da535d32d1d0a5bd2296ca6b0a592fd620c946917ea1fcc30a887d073d3aa608081031e213a9e045807f1ad933360f18ccc966f1f1c59b4e9b8116023c6834e85856a0b826acc08f1ab1372e1e992e89a27040407f80f71b9534266898d089c9f34b4ab88d6c9c9b3b84a348edc99df202c3fa8cee94cb27dc532432185e20c8271fce3f1eda0f447ab4e3f87b60f347b14d0383d60b6a677c461293533966778d03011602146724d039a0601fc6a54cef810e023c0408cee9c7703e48624d79820a03e46bc4093812600d26acc0811ad9351671f8d451ab138e60b18167006938c6342872b2a6938b617894208cf30df408b86789bff040497b83249ba7020c6a546ab8d56011a1efc3df006936fe07f94569a530f3c6944da5801e01b2670c0a901c131ce07f8c72999b0f749f44cc781fe515c0674c85900e369262cc4c901e5302695080ea97bb040497c80ce97af1ce47d44ba397ba0a5413c46678cce333251cc11728d5199e33387990f2e160c5b28ce08ccf327c6638667027236fa33cc1650069199e6638dbf0286331c6df81450b06199c6e987990f2e1c7c3cd879505be37fc05090a3006a19740f581e714723a8c5d18c8518122f5c62c82231151199e38e8715028a199c1ef92808ccf1e6433c86670f2a11142ab4dff8cf6199c12087990f2e1c7c3cd879505be197451c8ce09b7f36fc66e4dd38e3a1c54087811709a136fe2c38ce0998f331c3cc87970b063d2a666cccd1866163c6704da7882e50b26c6c3d307024ba26c3c6650cea1112568d39703f22b426b9c1f905ae1c9a6a7c2332b5134ee69d8d4f03c2074c7574d4f9a763a9c0eb8ed09a7707540f181df1d51349675881d31da5344e0eb81e31c61342671d81d51c9d31560b9900497c339340ea8e3897930b2c1678e84978b0b2c1a64b85a57e01b25a4c67f0a52192a59ed2cf07392cb6082937a963b0444a484b1983c657e258ac3e10bf92c360f381c490f35784194880d10f20d32578c2b92c152bbe4c2835912a52bae165937285eb0c4c0d682f48fdb170430687ec95a312d4828433181f60cc2566c1010fd12b2e0a187b095932b245658d33082e3492565c41908363d42564cf4f1a5a10747b44a6d9ae6114c2278d68947f34ec2288dbe91330f4c5fa46fd9792447c9b046fbabda269a37cc69303ea1e341fc86c10df2239c45d891b215e1bec90146f98e0a1be480d445788c61acc1fc853908ae2264b6244fd87ce122a06dc5650d7a1a441a481f709fa1ea437f80db1235010693a804120a60e5400d44ad891e12b45484425869207dc34986fd0659107e34388e1112a107c21286d493df07e42e4876b266d2756829903e927f171c351867e8f7707dc3dd492d9f6a3e1c15583551595242629b949a91db1a4c834489f8cfa19cc2b8889e919f05d40cd489787b24fe2437c1e302024b1a3e3c103020e04246c147c18bba53aca1d4735820e2e02340c0a50dd20fbc242464182e617dc1f585dd1fd65bfc82994448bdf4ea42798fb88ad3045c27f451f805e5b020bdc17b039112ce4ba89a3127e52ec4f744138b2e387a1b3c09700690b0e7288f110b2e3c32143c5dd267508ae1ab895483d307a401a420d970a0a1c7de89e30ad2) (ReplayFast.packedGroup 6 0xb5e22a8d6a83374e748ec85ad223d030e0a481690eb63a242b44045808a030c09d819b008a030c09e811505ae140ca8a846485af066c02280c3027a02d408a80d705ae550c27f836987da110a16bc75b0ae2169427c84430806421c46b91b30265066e0618045016a045406b819b027a21ac26a8fbb228e15c49cf86d122e21942117c2a306f1066e06180450eb608bc2d28571033604f486d90f2847f35242288e52845f02d47a7419b827a2cea064cec505e23c32061c19b250a1b4406180c907e245f40cd802f1f76191c85482d70da2032406186470ec61b24854802f245213542b88fbb008a066c0218797221e08fc117893f081228ec72c801906d2401211fc0c901860fc48be837c846f233c33f40c9808a066c09f80c30da203242d38237005e3eec11f91cb06ed08fe02280c90b4a169c2c1943f047d08de11b806b033508de022819b0086030c11b8fbb00d908fe11f8fcf22ce5014369423783365b3406485a50ae2447c1178237093e17ec6d7449f83360114a1f80c90ae2169c2d280c32d9a447c3cb88230f8a20943a18237005e1f0c2c1835f06ca0d8c4d1864b038a344c02b8c37093e30ba412c22f127e400c6ee4823819216942b890a91b5e553c328d59b1ae23da42288f5e85af01ac16b462f8aa21352232c3e90885066e31780c989aa030e022943f0f2e1d6c0cd85830ae2169c2d2859f09f213ec3288043250a208c6fa813328aa005405380c3018248d4acc8d1325422094205908700d2567c98380350342073c0648e3f23fd03266898e5f1b1e237c6f380c910161194845482589f213ec1be90a32b25208e0cd85a70cbf0d7c1bb4651833618be2d3859f02a1127e21e88011ea20f2c658419b83361b441c8cfb726390916040808719e9066e368819b07e22ddc7db8569048a3f0c3284245833601143cb86d107e213fc9d58569048a0ddc3e2857906fa14a47784245808a09142928578848b066c1f8856902a108761c8849e833708741228fb716ee066c368857925ae0b5e8e5837c843b09141b187c51f6e2ddc7e1821d008a010c106875b0f2e41448f3910f0af2149c294812b26aa208c6d7823103960e5400d820502fa1c4c3c0424583360dda10ec579008a066c29281508337011409b819b027228e4221419b808a04dc106875b03360d4409c8371147247640988fc30f0207e439c897722a1066e022875b0f921b34854943f16ee20940e58a4a808b011412285710b4e16942cf8dd3022a46743e187c50c5e51d408a87970da200bc7dd939f2312140c84383e9088601ac89591cb03361d0c5ac93b305ae08720cdc6a10bca482c0cd80152b1d08767758f391d4a08747b1462f8c5e4a140a6462f8cbe13e408a8d770c5e2874034814c9aef1f441df80171766035a32fc6d11b5e0df432f81ef029a027403591ca8cbf09fca2884f9022a160c36894e7029a02740358da923961e040e7871303f24abc186865f0682182493a91be9187230c4008d831aed49d671f8d4523ff356440051bf9ca237541788e3ca33b09142d383769ba709142cf85a702951efe49e89731342278c3df89e4848b1b447db931d0da213547e18fb716ee374c022806b05461d6c1be8b7709aa09140a287810e223e9c2bc5199880215e26e9c0451ba615e286bc0f7020237b2847c97f12620d244b54dd38a96374a7a7c4d5022a563c27f81f91d130fc43c04dd39f4e110cb09849b07d246fa6a2c0f9020a37b2369ce0b1bc21b4c7004c278cc64b4211fcd451ba5080e101932d047d1aae17982f11e0109f66fc8ddf05d637b2022c6d10d5645c426a802f1f7615c42d3859f0296053408a92850a06462c1f883e90faa447c6138ddd0546472cad4836d0d9a0044022827c9bbb08ccaf24c27ab3646723eac3ab2d9a369406b46ab8f2e1b443ad820d0faa15c42d385a50b3e13e427d814d1d12447c6ee809d052e0ddc613932b0f8a1ce43554e898eb61df4613837c9bbb083488f809d1439208e74490a88fab3edc3ea8fc316ee208c343807b0a121b4486b89b71cda387c7008d6d1ab203e4057803d211e0552343c6d11f863edc86b820d248a1d6cb44855704de052c08a84ff07e21e040fc86868fab1b447db90d716ee3f0c2b4918b104620940e587d506e2292e4db8ddc8fab3f0c2b4918b16ee208c1f88fb7022e524451c86d121ae4764284807b0fa920961b18fa290471d6ca1191d3002a02f41b191988fab292c4db8ee11c023d5c6b68f4f015e00f41c08123104620943ea87ff02de29040e38ec4a3cf0fa4a7383b0a3b315a410683f12247155c89151d7813a3b0a10ec21d20c1472e1b282a2a383099c80e4c27813a309a8cecb591eed454656491509f470db47d15199a04e0c228b3d1671b39447eacd911ea2fb169c966517187da1694282d1cb0a09459e6e386d31b811a1e3438f68a2a326fc4b6899b2a92254a8a5c1df2119448e137911f9ed23b9c3698f76a1e7566c7b450db88c226c286bc3ed0915423e84781228d0f0d443438e709f9f3f3c7205087aa7e4132201c4430026100ca6050698b2a57f2828c5250aad37766ee898685af3ff416b819d0e4e006424f417b9f9205ec1704e8986c63a22826c6650cea110281fc6650cea112281ac2df26fe0b6a7cbc7230e423e5a793d4ed05bd03be05980ee9abf357c79584551e4d)) (q (ReplayFast.packedGroup 6 0xfb4a744cd187e20fb4379436987d20da2197c43d07ae0f2c65d432d865e0cb40fb892e999f0fdc7c64cb1909e1ef24b0c9a906ae2582327c7a90c9e1e9a485c539121530de21486f095cf1a6c318930908f601a41ff490ba0b61e9c489904f1f0e242a533c0a907a2453a20acae7150e28a457989a7082a299a59fc99d12de26c44aa869117d108a648d822921612b7e29c8b3e888f441ca1743ff87fe111a2ffc5ff15bd3076135901c98030bb46d543ff87fe574a5ebc08116f9161e93585871cda16247b545878b0e165473948b58d0a22d25d7c68529a22e325bdc9f706b22542125d0ff0496093c6aa46578aba195a59bc38107960ee2595c3650af92c96413882910222b6c94d80de964303e40578f0a960302bc9e24a71ab2a29c466d4a7d892a3e9a539c2bd061529c69aa826e9133022c44c4a6d80c63002525c0ff166d28e63c8960e93ef0d4c4fb49b78d1250724bbc6850a25250e0ed8e42927f0f2c667493b83a24a4a478c0f719c11f060f687c091bf0744a8448c387fe59fa449c1d71c51218e0438b7a908f1e64a6d48458ed25b1a41fc67d2155209678a8dc31c464fbc75048238e6e271a3dfc26f19b51cde4e2853913a11bee01a94ed2b5d1b6e5398a7d0a7229c231cc7390c721e0236cc1ed02f91b4e8d2946d09ad1ae6385962c8d0f3abc73d4651807a559a304c3f10ef6140a297c08b19a1127e99185d481872c840614441a076410c5d74391866e0dba13dc1eb034508fe4c0893112fe25ac476894c834740d40d140c396562c92022c045018608fc08a9515234609ec24f8daf021509ee1be86d3047f030c1c88147008a481c36880c3047e0e448d191452286198c09d835f06c619440a0827f0ce20d4426c852f04f607e439c958f002e5664220806b2b3a116c58087bf0c121b6435c81f50d12272c2fdc3f92c7511063688045018608fc1c89143028204ec338852f0a0a16e434342d785ae3d4a13dd1a3240e450c331809d0cda1d6c3cb8ffd0f023d3c13d85b9086a4ef21c8c045047e127c0619143234636bc36884410722141408545e9926e26144a989bb133626fc1a48916888308fc02291430ce645143ad80c3022a468c3688441029a02d406b8f4f03f213e42dc87810a0a4334a778c270bba23aa220c371240d08fe061823f02820df211fc0c3047e10ee0a1837c847f08fc1be43ad802e0eb211fc0c3026a01148a186710da214bc11f939d02d247621c8c1470aa2550c1c8442b8dfa3fe213dc09d07e21df40f790cd239608cc2f440c38da2030c13d85fb112509ee36d80c31046110402286d10df620942dc842b087601ac13d8736904b1b6c26a427ba272097413d47378a3e5c0237dc04510461b6c22086d10a0a209236dc04523461b4442283ed10464e9c0618505086a116c3ad91430cc64514359920706a2027413f84d90e6e046c1af836300d60a8ca778d030f022f5c41f86090db21ae434486db11e223bc434884710c61bea422c045108a11042dc80c3228a208c04e86d116ee01ac1514845808a030c41184410b72450c3318b17136e052c0218d4f1b2a0b6c4ba897f108a25b2449c0c3008a468c6d7928502151ae649d89430d7224f2412c5b909a9208e220837c8e6f11040a546518e6e1eba2fdc4390bf51106022844106e2481c36944418da6030c02286d1228619443318671104605140b48a390881208e061804522861b443288169026e19c40a2852f23b11f360558dc88ca30fb42d892e083330d7c3e640c38186066431786508db325644af86b912ad194632881508da705a426a4199808a468c6d7913b01861b4426a8fbb00f61944369819902151b4eb8096010b711946022913b01863eec03d91a31b5e512c085450587da47b224fd1c122724072085ca6d02150cce044808b1dc106661f685ab0a09042e7ab8f6b08aa35b2061c0452286198c06181f90f5e48843ad92070cda1b4c16286710ce6468c8a286b31b5e0d4436882df05b61e048e482a50e4a05dc15b901103da181c1f88643033217741c88395093e0df413f851f23da3d5427f8ce50b72160c29a801b006e014c08d926d1602344c08590db1abe194436c815f11e223bc414886911262b6c41183f50846016410d83332992269a411c9371336218c4c2449f8eb6030c0fc849f0f011b4e3cb811128b919467248dcf1c6a4dcc6c4464b83b6075473c40c3808a450c33992070eb61b44061823f0722192c1af814902a215442a58b771f6e37d48e584652719192e36880452286030c11f837c88cb566495c94e6872319c43318c27088a16ac1c8423f8ce2198c11f8fb7147239fa11fc5ad0b624b4a061c7970eb6192c022920706be0d8c32886d12286198c061846506e250dc68991a317e217ec6728daf047e055441488070da6160c27c84fb0a8e268c851951d272243344618d971b211b4e3688045240e4514061846506e250dc6898bf10c9617ec67291a31b5e08fc0aa882915b62ddc7db89b70546085c727423f9a72352c60e823f08c24b62328c3e9234a5874ade87391ed9192e022920708ca191e1b8815088cb11941be45fb8b561202232c465093f0fc40b4856888cb01149ce820d0186450c338875b0f021c440b481390a56448a061c0c30291066e07f81051b55030e02291430ce2030c38887370a661df490383710335) (q (ReplayFast.packedGroup 6 0xfc49958b67053a2f6c21e8397209a29c214ec72305be0b7408a829c97b70df438b870f0f023994995866518a210f41cb867517b64e1c222952926120444031813f1f2d2f6e1be93e516ce1c5c38787811cca19943d78c510b9a172c64281150aae4e945ed4c8586fa1c5c387878118a20fc485a932a96cf0df438b870f0f0231441f88b672655319677e8c49887a171c64e8ce3174e2ba46244c0d87da16ac9724c07a11a2f2e07f810517952f6e21e8c2f199631245ed8c0d1916076c6429426962f2e0c6038b170076088c73f4c4183aa074c6324c3f9dfa10f42e39292962f31042cb8c3e8f7f2c5c3df52cf99b2164c6694cb3a7f62e2a60acb831842024460a4c97996610f2609c43d0fc6200456d8c2117fe521c5c541d1982207446094bed9832041c64b4bdf97da2f7a946d28d291a308a660c43d07a60f5466052cda7d64fca66bccd71986163c61252b783da0b72949cc1118322e2c5748c2a851719b4332828aa51b04240838c16a503417c4d94bdf984603f45ef4c5398a6074461f4c7b98f627ca93acff324260c1c3b59632a4d70f74a85493b98262f7c02b87e5107a329449d4be597ca305c07d8bde97cb03e40828be484f31db46c884c51fe509ce13c8272a08b1cac822518f8dbe463a924c29f1bcd48c613e82ed21a948861768e06a42303ec0828dd49b07360c50650db8d8a436a61bc69b186e19fa903c2a10ce619ac85a86350dd60f9cb4141798cd605e40e24fb5820a481a692cfb51a4929f62be8a7d0afd482e05082a2a40f03ec0848dd0a3ff47fc3a68753141547fe4ca87471331479e0518fd29f2b0c1c7ca81c68827104c71046ab9d7a1aac6fc51d99e663cc42c88f2ca39b10e49d74cb387960f5465951c580320ea2891d1231e3146ce7b18f40a34b15e4a6f857ca33b1b142be517d926a252c499800d128d45c69468578a2cf08eca8182409fc73f8c1e0515181da03c400a80bd26a145164e089bd133600344c2484d909a25528a1c1d7190144e60ed81e31d49448e1668ea4a1ab0bcc7584f358eda29ca480c9011fa21e1a741ca5f27ba2ad2696c2451f1a341a0e6cd2d1a6107160e681c49cb719ac86a41cd9e3e07326d8c1e303ba3a0a6c5c1792c2d17462fc948e84433cd47498f2304421742637c76d18dd35ee08481011b61359e08080fb1af50b5e16b844f08a6359a525c3d907a6396a3e3ca4b0f8e362a6d0c3ed2901362e7258101020a362a6c9c4f709ea00d25e4cbc91b260b246d0511f840a4462756c5f50d9d115e2ae8456955b0f648054a97955a160c7568a96987b1aa461e4237a67607b43508236a08b1834b62904512ed2ebe1408baea1ff1d1c3958bb6a1e742d41ba449f8d06127a465c60d1195436e34b86f09c8753bc3c342398c2208e2105c20b1c851dce3958772a15b42b4489484fa586213c92450cd8e8e58e21e1c5350785232e93388cb136d42c6aee82e9094542ae46586d484631aa41188444a0471c6c3c14a9187f2408c548508f8c222482843cf311be6129c79b428f8d8e0a3cac250438cd219c4375502783f20b7c808c71b0f01400e38887190f013ff63b3836306ea0c240f390269f9f47149904fb583aa077c7554f8d848a01fc6a84e8993d626841a38972959b077c0418acc971b2e344e64d87887a0e5c6c34b5f80623a22027c04f1f692bb657b84dd15d92b7e56f8b5e9e173c2c7c6441388263832696cd070b2e34b2785c52d1e153e362968e6e8c6b18d4319803482eb05d49984f8587ce469267ac3e72b210cd601d803d19e9031697e83350426031400d4f6da21a1b9c37094d69ecf26b48474f639e7e16447a14f618ec236427afc3eb03d13d5e15882de9c9339244e84f5384ce0dba76bd489002651da75aced71ac2093475a4f4f814a1ba4a294f0b9ce6162c7364ef39a9e08cc008951c9d6702f417e80f29b9f1b846e74a55813a3bc402349ad94aa0d141a589ac9d5f081c8154ea1914652da71ac0d529c12c0e71a89c6955f184447d4a898f0e1e0c39c9338949f06349094a2b8ec252fa50dca1b149e0d2c5154a1b955e2a241a48a1a949f293c1a28b02947b0d2451e4e8980521222680c23304f521e611188788e3f351c03f8d008e2b020416591de86171c5438f830a9b9f1b9c14d8dce9cff4ee40aa4e7ba9ee4842679c087010233ca678c087010233c272fc3e7089139669fb84809a2f1d7451d4a8d9a2e281a516ca2d06962a324b0c961140d36460fc93369a2f36445014cfb9a2e33ec1788d0c9bdf3bcc75982f11bdd2996532895096c750d45b14ccd82123332729c09f221d393e56792e4807f1a4c01f4e498a7a26c2721c1bf04ed38fe374837c9c6b15fc6cb4e298e5648c26c1cd83141135ae6b5826e9c47336c66a8593185d37f69ad94529ba70ac4aec87612d4136be6d78f669b2f365c6e9442590d21f6c2124de788f611d401a4ddd82ea07ac9044dd39ce23dbc2c68f749b5f3d8473785911cd9365e6cb8dae9b9f027c0234b7f96fe48426d7ce730b263dc26cbc5850b1239ba573c63b15cd36464d4800d1325362633486710de1360e4d6800d132d35de21e83971892317c9ee8ae52819285e166821f142d35ae21e839700d640fa1c3c3871f3647326afc0991f09352e04f8b849a9337f470585ed1bbd1f8634981f70fc134e608a962e99c3) (ReplayFast.packedGroup 6 0x10f40138cd907ae30945c183970cda171c33285cd01861bbc0ee92092a1a085c1458b9f289a300c86741dd887a0f5c01383971952310c1cd81dd22ed10ee21e802705ee33641eb85c90b9a03d408a811117aa320c5f780a903c6453c17382f10392315a17bc29d28e10b8630590bb16a908f6013829d16c22d2c9aa8b408303009c02b829d0b92171c0c08e2318f5060611e802700ae10f42e386650b9233646158cd317064b3c1ea8107168a4d5459c93f1169a09bc6b5853b26160604805944309423f9465d41818b8e17340e78181033a311211ec02700ae0a7421e83970b8e17242e5863f047a102c82684751cca2afc1e08e23251a1bc45a38cbd0702510c1db8b832732308a11ec02714e2015e9f8805705c208f452f86650cda1bb41f690b50e2e1c8c2e485cd022a0444aa38c1b29f6133202bc05705c1030e14e85c90b8e030c591954516510b86585823d053a52bc61c4241882e11c211ec02726aa074401385bd14be11dcacd41d199b6009e332870f0f5e009c11e81430876074414e824127c6399414e82e0848308f40a3824085c34efc17b89f284831c8c3878721004e1c5c11e813d236207446c38556847b199438787af047a12443228491047a0b8401381d10e2e1c84391870f1cca361c09c824089230514170c2e103a2009c1be84910c8b551c63244cd887a30bc6718c5f1aee2e0c5e583d7105e555a248c29d087a0e5c38b87210b9252bc73286452796361c1f28b47161e13349bb83b7165d0bde66f8c2f0b1a3352170c02703a21c5c39087230cca1c3c09f91b105c210e43d7855685c30744013837d0b8e173492d82e105ee0cbe33686650dd50bde2e385cd24b60b842e385cd24b62972170c72305c20a74a578e6527962ac2120d1b10aad015e14e85c70b9238fc31f40278876009c02b8143028a551c77e8e651891015e21d802700ae051c09e8e6518ca4f9464a92a1051a44b488a40578876551c9d680271cca1efc73285cd0b920ddc65f8c032a8e4f749d690d1065e0a74336813f0872015c5728ab515ae56a40079423277e2aec1208ca4804f10ec14e866d0e4619940138143151e551c16f93dd2b960dc417b86eb156a338a17bd54727ba1c8c16f829d0e2e171c2e4863f09220a5418482f71941009e332870f0f5e2a3c21d81d11276051c09e802727ca32549508299051a01ec88a4027887a0e5c0e8843b151e24ec09e8147004e0a746538c3f17061a1c26a84bb25062f94a7d8c5a8d0f3bf461f872305ba285c64d8db10d0d285e9468a1b162e32ca49dc0272a8e4eb450b405780ae301c49d4ae5993630ac6438c4517b2302c5c18bcb03b63f3a013c29d0cda1c8c2e385c9295e18fc9db86d12b0e12445728c95028e0b7450d802695cb1c8caa382df15634f7454e4a5d99c60a7421e83970e46171c2e48ae505c24f74558402798322e0c0134a17853a19b43328c108f7f4fd4624443b887608f2378cc41189a077c627467782023f3a2d6c3ed0a0d09065c18c06847b19b433282410cca0a7433686770e46171c2e4863f0de24c5c16f81ed047a4f742d6814518ea28622d6c29d0b92171c31f866d0cca38fc37842418dda297a0e8c1d1048239942d585af0b0617242e6928d06ee32fc6018c2f21a2325c5ca424183a216bc1be41d18b5a361c33681d1053a10f42e386650b920904a5786eb19c6332c5d38cab08322d5a2d6c14703a21994336829d0e46171c2e6824124b652bc1708c10848307442d6837c83a305a42a88cc10b060a7421e85c70b921efc50b813d0482074452e8c21171630fc5ff8c2b0832325401d80c3042e48e252ec1d11706297241dc2dd1ecd07466608583053a19b42e385c90c7e1b44ac38491192a4a3441d8b2d00ae07446094027998210f41cb8c9117da009a52ed28d1982160c41d928329f6300c6094687987e10f41cb8c9117da2f6a120ca17027a1efc2c18c39251a19dc3328241182a33043438a5d1a76304a343cc15087a0e5c38793970d0e33045ef8c12942f1efc2a98a8f142e305c585c66d0cca2c2a60bc583053a19b42e385c90c7e561c64a8c1696171bac52fc29d1616297a50bc6770e46171c33285cd04820b7c0d08f67142d30e614e866d0b8e19942e486f10c7d305e9668cc1053a10f42e385c90c7e1b442488b2d18422e2c0e88898965b10f41cb8b83004e30ec5968c7c98231bac7414b0b853a171c2e48b5916151efe2a98147151e160c3df8c110b8e173492d872305c23d9c64e4c118b8e173492d8cc1053a19b42e49587051a18fc83192cd185e2e565c1880096af030c5914027804e07440af882d114611c46294027804e2004452847118412c2e14e85c70b922d5a41dc6750cee20ec8fa8053012e4d2403d47bf853a19b42e386650b921bc431f934b277e280a244c34916150a7614e8c51022e1efc05183ed0b621c5c3878c1f0f02543c24447bf98222e549aa843d072e413433287be972b2a3c14e8c510e2e1c3c5ca8bcda3b61e025cac29d028a050c33b87230b8e19942e6824105be068450b820d1ecd285e39182df27ea361c21e839718ce2f3461c8b951922285c63c4c1182d20a7249dc32f18062f9460b893b1821316e8468c039806078c0eb8c4e9807321c0ea8c5a97b710f464d8b9518060f5c4314b6783b63d3214ec37d0e2e1c3c3c08e6518a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273220ac37717e20df218fc21d03ba14d42a3831f082a18bc1be829b0c9a2a941bb83511416273c7ae92808c9b0a6c0fc82b3239204f408a92fd068217269038b40882b167c9c189d2863f08742d5859f03ba14d418f841513a625544ce89cf130e19341a9872b0556122449c4415a276274a18fc547043a167c3db831f109a0dbc8448f44863f08740ee802f052a334433c41dd882a197c0ee859f1f620b9c27885ab0b0614d42a389d30ede273435890891ce63dac78b808f020a057c4158861063e0c8c39981e30b9107762a384150cbe13c42cf84d90a6a1e248d1804513262dbc4f389d903ba27fa3c4c5470aa2105432f84f10f12274c21ed089136210f44e24789882a27323a5c9a302911d165328745135d06066b08d1f1e563c8c01c8180882b10543148787082a18a42d5936c8de31c4c18441dd876e0772343cf1b1b5a346c54a4415882a13ec27c90b506f918ce84494ca882b0a94b2c84150f0e38fc8bd4415854a197c2a385510a6a10542ac85510a6a0ddc1a889b113a61a4471489ce882b42dc5978b4d243e121c20a89d304562cfa2d6c349129511be4d592330d0d0a963c4821d968e197c51a846f2152468c2d085590ec615440fc924f17560e143cb85470c9a0d942d6821d1f9a0a945a189b1139e270c395878d091e449445c874b218e16fc4e445ad802a48fc4b8446f968e197c51a846f0b4241fc38d847d2dee2d5416f446f8cbe28d42dd8b4b168e15641c285470aa214d4b8283650b5a18cc4e589c9139e261c23786f0970747d416f47d58d3a1f5234bc1ad1d9118ce362869721b61bac31996df2a212d8634b86350dd52d2e32f8b2f168f1e2432f8a351696154429a8b4316c24e0c89d8b4696c32a941c285510ab2168432689b1138625bc49c834b22a92d2e32f8a350aa214d49ea8fc3168d28d651a8788965f2cbc5a59380946b28d44e94b5788fa4724b7b8b5581aa42d251ac5510a8e271482f89b0941728d44f487470f46244c7c39708851f282c1474b4da20a1602505ca0b221a42ca51ac6930d2228d25a5ce8506fa38d49b54b4989a20df25a0d33105b9197e5a1865f0f13154c4e8465f96822d245a085510cbe15cc3b291a30b76145424cc49907c2533484c87888cbf197c2a889b113863a3c4e7465f9682197c5a4c36306ed197e5a08fc323f2154429a865f168f26744c38b3f06a625525a2c1291bad2d065a08b438a8e27125a0c5530a6a274c4e8905d13992ce635a8bae965f3a141be878701aa3ee2596c75f22324092594ce4306f923be1fb963a89a31a043c34271ac6e23ba0ddc49508fa1db49ae84d10782039c0dd426da25a09c41364b13a05a215213cc5c103f62c4a013c02704f11b7601386dc964f009c8c74b23804e30da11bc027046d08c6013823094ab009c52a4b17804e3db2587c0271ae52c2e0138f6095cb009c6e74add804e3bc2568c0271b212afe0138d4a9577009ca2e4ab5804e2b42558c0271691275601389d4954f009c5c2426d804e09b254ec027243119060138640808f009c0234a93804e4eca17fc02705fd10be013842e951f009cb7f4a71804e357a52fc027269929760138adc8e7f009c39f4a57804e2c9a028c02700a1285e0138a569417009caaa4a07804e53524edc027288d265601394a69183009c460488f804e223a4b8c0272429250e01393069277009c9584907804e4afa026c0270099241601390089143009c7f747d5804e3f823dfc0271cd519fe013867e8e4f009c39341bb8376432a3ddc97112f225a43c5894c8f5b280c7ae89d88e471bdcb6247218cd619cc37546f18de2254a38bc99f001a26222e5c5cb140d1c3e013917f28b91c0693989428d0f1a1c4f446f192c6256489789568ddf282c504897d128e276c85691ee8d0f27e44de8bad13b501264f2898b0092256233ac98b06b22562336c72b2d8a2464468878d0d5e183485890d88ccb1d243324447804e025c22346658d5e5aa232dd183133919563b4915f2b1a4d1a2bbc6110aed194e4c08a0b06262662322c461137917364d583551329172e23089c08b93077c82345c78e26408a17ac9c9120a27420c0c3d30301071658681c4854f0a9c17a45ad9d6649ba2a0d1812bed05e66148178899b01547c640c381f6030a105c6cb041512b62d28ce08923109c67a4175845a05d221ec53b207a420c37b83f70e022a4c28d443b8aa61f52197c3d317e90c863348b4285ef0bdc32d42f586b20bd213ac90704e90bde32a865285c3154461a420183be080214ece49138d08f68548fa283bb159c25640db8a7a036a0e8c6930f75030e0ea832080af076c9f7402780ae009c08b80c3053a16b452f832f00ae009c08b80c303b9009e013959508760bdc0e8802726aa030c02b829d087a0e5c33a85c70cca17242e5826f24e2102c81f81371fc6124463d82e10479124621e8cd317b2302c65d8103285910ee013935503a2030c02b843d072e55fa17bc0272b2a074401393550186015c21e83970e46171c2e6826f1ad640fc3f58fcb27ba2a74145caa70a722a6a0eec29d2a41060620c808b28d2228423840c382d2015e01393550186015c332870f0f5a208a061c027184a2e0c0c08057053a10f41cb85c70b9213542a091dd09420bdc66c8c7b087600d4a4883ed196a330c66b838122422fbc07c845f209a) (ReplayFast.packedGroup 6 0x40c455885730f16270a027c7971f8a4cb461486c90ec6241c8f68681162900be5a0836506c60dc406481f312aa00bc7c484d5009e04cca7780d11f8a5bd43b194ad003251da099c1f3005e271c06484d51f120d941af836312aa2d041b89117058605e42e5813301a105e66c2831312dd04ce4ec8b4106a209fc1b2835f12aa03244e1875903f6181c02889cb1476013a028c6bb035a40ca027c04f03e600bc4e380c909aa3e241b2835f06c625545a089d906e2147c56780f100a2445c1618fb5026603440f7864923ae3ef469889d1069246fc7b2894508d239ea099c51f03ce5bd42e593b5002a3d9c06b854d0e950346ae0869713950146064836306ca147c0788acf009e07cc01784d51f1225545a080a529de4b8c72791cb1b5233ec218843703d657046f785e5139606b473b8ec715d23afa027c1f3005e271c06484d51f120d941af8363168227641b88d971b5e1f143e180a529de013c28f8acf23963f4c6d493931fbe272a027c9c709aa36bca778d971f121e5cb4d86e713a2013c0289199118215e40bc8a651bde046406a8f6680a300c4569404fa49242d414e83e11eb23cbc3e8834920c100be4ec836506be0d8c0f9895503f603245a0879306e209fc1a88051005e3eec15186c50ef2274418f804f022a5454281970116c2462c41a8571007e272c2f488ef1389013e1b281f3019201447dd802f05460dc41b1835f0ef2274418f86c512aa2d044ec887f02961ddc9b4811b0f8615c4303804f16d6272a028cb4106be0d8c4ec836506e21e5c55882a50f8a15c42de80a505ea0a7c86586e708ee011c43f814d01a2014409942f5a9de02944aa827f0a3e2b3c2428da90a9e570424c89d083e703241b2836306e207cc17a82a5165d0bd627d804509f242d44e641f381922d044ec836506c60d7c1b8835105ea2ddc7db91cb0d8a07ca17ac20d0eb62ca43c1878723f21ce43038f67222e12ca0f9c20d055609fc150829f20f62bc47b3832d10da21c442188dd123e0bd4411829d1776285c3dd81f31392440c49c40c9968227641b2835f06e209fc1a880c905420a7c9a09649070a15642a0820d15e2364c7b394c31652445c280454192aa273c49c85411f7a4dc44e487f712dd15064e288230df22742064cb4113b20d9413f835101922d2c8208573234617ec4aa8499939627c448b40c986ca2b3c28f8b4113b20d8c1af837104fe0d44064820d1f7a24e44aa849903ee58948958541139a272c87489c88a832b3ca8c851f1416570400880151346172cad48b1081930d9456793a70a3e27645a0836306e21e5c13f835101921f142ba89f50a82271c88b89f113a1150628384b1096e57dc2a0894293eb208c15585fb13e20cb4438891f171917ee3c98a05129225944f58a0103ee1a242fd49f1869224e2280c50113e103261b28acf274e147c5a089d906c60d7c1b8879704fe468c82a8fc709322e0c7b381f914ae0324280ca3d13e903268df850114d2163c0644b8393e22dbe7968f370b1e395224cc9c70a0e12625aacd5505e234fa4f8c95b122e27c224cc7650f8a1b2436284991e152d3656791ec96975924b7d4b4787ce599c2404a65a3ea5944532488f911e2dc2483c6a9120e090a5a1c349126512665af849896830d8c4c34af1a0f61d6c57847298f061e1c3948bb8967f14d4b284b2f965216f2420d1a30d922102578c1f923f240d4a8f878094771d8c36287972b82181451d862b077e3bb45934ab1854a16da204c52308112abe14c86c923461e5c1f7951b155e54e400c8011031e081433f824300d6444a557c2990d92468c3cb8fd323da15cc0c08fe9231a2a9656e8a8f1f15172e0f385ca952b3c2c4e34a65a0de052a505d5392dea0eec7cf49e78aa6153cb668acf0a3e140c8f685bc93b30d7c4ce404f85361b248d187971346013cb7a95c10c421b943a18ab092e340bc8699222925b4f443c048e3a1f22aea46dc2a50b6922e60fc8af12459214e1bb837d06a24372384c70903da050411d47ad808a47e23cec1f911b648ec87a930d0c7642d433c4789955e4e8a377c0f3017a2e0a326d527125a43922d0c6991f7e420489d870b0b425912139c6992cb20a54b8583652102214c13944f78b7e184447144f589ea13dc87945cba65a5692237c24b1db510ce0fc875f23ee1e0427b9308884f10cc213867e887b14d44118fa7053908be07e9298843b12a42538f0683bb13bc27990b483335154794418183320604b2c8fb10b3e197a0c0c19903ba060432f8fbb005e08741ad91b722b608ba10ec1dd0332060432f821d0b56167c2a385510f3a14d43198f6b1e6e172c744905d0f1108762d5859f06ee5bdc986939f2382042a0c0c547033207743ce8535030210f42d0847d0c6608741bb8e3f06fa0d447bc829b0ddd10f60c085470b0216ea10ed6f7261a42d20c0c5470aa206640ee879d0b06167c2d58fbb087a04f409f821d06fa3d5c14d921f0da237d47b395bd0c66060221ec5ab216e3eec2cf86d10a8e15443ce85830a6a491c21e8115028e0df4aa0850305360fc4319807b03023d9c0fc83772d060d4401f846f1c52274a21ed2470f3a0df47ab829b1ece18cc79b421da16e45a20ccc21d0b3e077429a831f0c9a0664317854713a610f43c4c7ad13cd193618f821d03ba18bc2a3864d13a610f4546464d808a)) (q (ReplayFast.packedGroup 6 0x3b7c1e784a10202139c2c88ee7021e03ac00b800f1e4e202c3fa8165028a3454045803b00b23f3ca348217031e3b72302c6051dd1183ea378d5a8c0b17a40878d9d1da63b642fd8e132642203443285f301d6005c0078f2724aa0b2cb7b89750b163b8c25f844f1dbd095612a89508bf7043c09b8d1510aa17a46ce94bd0272356c7738ed9293a1fcc4308ed30be7040417382cb06ea0c741808d248bd33b4c63b81350166043c1ba936323ea3fd40a08ab502860c0468a8ee31a4a0d840b285e900f6356a2f4c1091dce47d41738e132dee01fc2f48ee10be6102477481270a1e16144f045f382124bcca1045e980fe2b1ca4e454189421cd2296c3ef03d114064158319237911c60f18c80865f3b841ec80fd1c2612842548edf02823454199803b0836016c3fc88a5231a11c476e8dcb065e0dfca398eea89d700cc0e783bf06fe45e2268c1351b391336952949c8967106c24cd28700b511ce287803b244d112e2548734888b164c4e3442d85963b62204c3d5079e3b7476f8389253d0b86054830f059a4f4a10ec1ef2125063e0c782871ebe192a0c7c1d503c644e49ca8ece82c70b2c0ea93d680bf08746f4405d80ba058c15f90910896058c008820725fa0b8435484090f7e01ac02e805f057e41dc0c7837102a210b4214909711d605cc22289c7245a503c2964445a0ee0dc4035840b042e363c6838e611c7a39b472883d303aa0404222418f82c61024008820725fa0b8435487bf00ba017c15f907700d6063c2148646831f058c02e805f057e41dc0358647031e1aa40b192fd002241dc84b820711d605cc848840905c21efc02e805f057e01ac2058217027210b46728d1306be15f47a58e691a0a39745f083d3219d063e848816300ba017c0a98d13031e0afa225c35f0af9063e035840b02a6085c1af857d1e96112a02fd2fd20ee081c475818f00d60b8409e80d7283200c42218eaf274d01760b18011040e4bf417086a908121efc83b9097057e23ac0b9818f02de00640f5909100d6102c10b85830aa205a4acf939701ae5064ac7803101ea110c23b84732b9e190c3b78d170bd6128424c805d010e2dfa02ec05d1c8a351c38f8e4b07aa2c7c01c92ef1155017602e805f1a9a374471b949b05e20754af987f280bf13ac012802107aa017c7198dcd0fe60bc4af9405d916222ac41e8adb00be017400f8d43243a34f224cc76f1a1e34641988cfc88e700c423983bf23e254f2239c0f50b06081c10b922d06be2ac42c084a108e6341c24c815f105622b42598cfb1a5e349ca0f8d0c8967139c1ee8d28893333cc0408cf119d633b41c0957688e7133402f8adb1052057c6848e56888b3a9c8674409840e23ac0b1818f003201ac35486710812154423944098ce2058c97e82bf040e23ac0c78019212201ac204919f240204e4acc835f0afa2a52204d077040e4244035840b05c2085c05286e1245a0d7c1b8857d252a2d7c98e8fd3027a03ac3e384cf0c66112a0b1d07700d61aa4170820724f620fc0b184092d7e0a64096801b074a111424c87111fa6230a24cc3a50d523964222444b9ce639ec69a4409a0ee0b8414696bf00d6081c93d816313aa3ebc1b8814901ae2d7c90083a500364074a5942e1858204a48b14163907e40dc10388eb20ee07ac03582e10aa2058c613814d074a2d12196c6b50c1a42ac933431f872e572217cc75302390bd62cf82a484af1ba42de406989e21e1c31d863d09e201a471c8257169216f212bc385146901a630782f504ae18f40348a1c85eb095c31885510f9d095e12b96f106e25c1212bd6f108ee15442de84fb09f242d20f9c41b292504ce010815681a33f240b990152bed03261949374809f1b2c803402f84fe0dc41b1836513b22d04017829b05320a5c064875b041a013c6c9878723f2273409993a903e603444e841f3967e208a068c68501a20d1c7cc911712b504ce2b98ab0809f00bc14d89cd06e20d8c1b2802f01921d6c14b829b0f2e01143c187870e7204cc55882a50f8a16f4268804f07de112c7f49291154904ce06480450f0e1d6c8fc835106ca2764017820d04fe4ea44e8813310464b5c14e41338d0a03445f4895481a3253435a8728819300bc5a089d906ca0d8c1b883510192255414b829b04fe1b0406889cb0d921d8c0f981a510825704302918d09aa011430392292386279c5028133140507ce3b189550d8207ec155827f139e1d3442d89cd062601144b785cb1081034636081fb035a095c4259031139a579c4e740c993b20d941b1895503f62d0413f835101923f1c4e5875729e6014430380d10ee2273a064c36506c6255401789d906e21e5c13f835123461b2406481a52dea4cb461485cb0032004436081f313a225c44b741f3ad9a1a9c121867f00d61022064c36306ca1d8c364835106e227645a0802f0192255414b829905365704302860707ca3f443248fbd13a2468c14d827f0d8207cc2b985750992208c08c88ff01aa04cc4be41f38d461b2414d879704fe46347f491c315ba11140998a0312fa19141a38eb8826727344b783471c61032614b829b04fe013c06489cb2b820fbc3718aaf0c923ef44e840c992aa07ec15587570d7606b412b884b10922164818905905f217cc06c80c90766120435483b713861d9458d84cf09a641ac4e28559091a1ebc41190ae8193) (q (ReplayFast.packedGroup 6 0x5282139c5a104e51d5e29b841f87ee11a420f43e587d60f942218f7d00c618fc0c896d88e975bdc387c02f2e091be634186110e5a1ac43a382b1242623ec0bf96a50472162c24f462d83f21e6c916924706b622e498682110e1e49d22b9c5730eca1be20dcc6c30c5a06e48f8472981f232bc07144f589ea28ac90f810f11ee0d6c8db816522b60dd45678da889eb487c515835b05720cf4ad084f527a21e1a36bc111203d123e394896f139e0cec4ce87930dae2554898836506da270c854898713961fb4b57848f13891b5e19d899d0d6a1ca44b789cf1f7a27243089479127248bcb66870b0dae09fc3a58363130e5544486831791c20c5a3a5c7c906f205146bc46d7939e272430886830e5e1b4400486d7005e23cc854888711a2272c31f85d52bba0b2479c4729939e1b442c181f92e3624e48938fbd1362272423486112042261c39489550502232c00489cb005e42a2394d13106ca3e2426a90a91eca37f47b9471f9b723bfc75d93731bed1bee7018dd50b2e380237cc35f0f951b8e09d96788dc33adc1788efa8d2f00bca6f422f81f608ba340c811106e4b7407041ff8d6607fa323c55d215d0b5e16b8d6e8c8b0534b7981508c871d1c9ab93a28c7b027c0364579869215e2307c1f929da1c9a104c6a90cfe082488f46058d8a285a22cc6b307ea118422c42538d221af43c6853d0aca44dc48d8913112a22747c38f7f220241cc3dc87fd04a61bfcb4845eda3ea053a2dad2d72cce0f9c03592cb274e170c61e451b8abe22ec4948b990a350ee632f85b480170f442f6800b077117ee1828ab528a117d60ef81e30dad171644784c123a515e62e287a48987238c6e94311ab0e2b5cb5c8165090d083e3b690a503863df4365915f041e0ef442282bd01d20c42253c0bb238d0f8e1f1859f17a10fee16794388667177452c8b0e856f0adc16f432f967a032a117c1d505e2453a06fc2cf25fd032616f8f570e36172c8ca817a817f2fe40a44009956e39040048de101be3b8c07e80bf0192367411783fb1dce0cbc7098137297a34541998d5b099a3b82197cab71c8200246f080df1dc603f405f80c91b3a032c402881f045e12841978ee92dee15e428481230ca200dc30743fb956e39040a28d150272384c01d80091bc2037c771822f09420cbc77480c91b3a02fc07e96f70af2142409194ab019508be0648d9d156e390406f8ee3001208bc6f0432f8192367406f8ee3156e39040048de1094e08ba064c0df1dc62adc72080091bc205040a181351a2a3b9c709803b01923ba4253850f244d0326b7b8ab71c820cbc77081411a2a04d4709803b1db2050c77380bf01be3b8c0048de10666489c634850910262b6c41080c91db60fec4848d5b165644b21fdcab71c825bdc1978ee1026a00246f08141017e037c7718143066631a440d88b301463b9c4eb95791dbe3f4c261969b08790cce55b8e41014600246f096f7094212a476f83e1231a3fa4a04432f956e390409a8e1302863b9c06f8ee30012378422d8591065e225a06fc0df1dce2adc72081431b3a3b6419980a307da17d2199c0df1dce2adc72081451a2a04e4709803b0286367476c8ed32642202c3fa80091bc20b2cae284a107f61dbc9b98eab14a60b9c406886501f63b8419994692ac63fe476e840b064a1bf4a369277039e03421fdcab71c82045cb7b962f2896393206fced30bf63b6455b8e41022e00246f096f701be367416592a72b89037e55b8e41017e3b4c2fd80091bc203ec1fd96f718ee050409a8d151c2600ec302850f0a6e3ba48b084a101be204c56d890900b6356c53883328c0b5bdc55b8e410282345409a8e13007617ec0048de101f6045c95392888bf72adc72080091bc203ec1f683e907e20f8c7708edd1dd63b7c20b81e3213636740a088991a2917d655b8e41022e00d40e780091bc25bdc07b85070ede3b4c16594832b2d17ce08a945123ea02cc9cb8ff5096a2b422f4c3ed14e113462fa92d48267206c40888b3104e04cc273442d94622db2204c2f1075b03e4932428b879620020c7c07f284102fe0048de1015e02a42688e128013063c77080a30bd2367408780bf026e2154a5e81391a2a356c773807f05160f241f683e707c23b8c76e8edf02060022145ced905ce00d40e78ed301e30b2c5ee40bf8bd2367405f81011da502fe76985e91b3a384c055818f1dc217cc4068865017e0f241f683ef1dc63bac88e8a4718e20b9c2509254817f063c77080a3021e5bdc63b8035017e2ddc25f84bb1dbe3ba422a8a711ab502fe0788edd021e063c77080a3006a384c2f9880f1166203443285e91b3a02ac77183d508120b9c0759255002e003c05f84a109ce31c488e831303da07a437d8e811d5622a410b86fd028a01b477391b522560a2a078c10f031e3b8405180351c2617cc40688650bd236742168ee3075a03c4173840980ae291c74081ed1dd50eb62168e1309423b8c087818f1dc2028c01a85f3101620cc2f48d9d015617ec2048c71223a07b40f48e811d56015c166940d05ce173c1d680ea8bf73b8cb7b8ee9138e16147738431267e0ea400b8ff4885b043c0c78ee1014600d40e78e130be6203443285e91b3a5bdc283876f085a0c922f9c5e91b3a4c8476c418f8bd236747698ed90bf6384c990880d10ca17cc92a860509763b8c40788b30992) (ReplayFast.packedGroup 6 0x5747948541895a0444a2a801701d9057677d8541287e386cabe8db71caa03fc088861302ba055c870882b10de50f479c8f2d07e207b41e68451006a452c6b180971db1150625694511e620f3c72a86130a0336dc2808f3088573bec0ed842a8a03395408388011df63954083815f0a0231ca256ce550c26128425d84c91e623ca408383cf095a1504690868f170110ae2158e948d1f3cc41e78e55020e327c2c191170b263ccc3d584370f3e358c205843129363c943f9887d0d1d1eae72a8f31222e3bec6db8107001202340ef95832a0a202c9518e1a8f3f3bec7988f4f1e72593c0f1923c8a833bec2568db709763cc42648f29079e395408384a10c2615042c191170b263ccc21c813f1c3602ac8a58ed91e9e593c63845419e620f3c2a08e54895b39542568613810e02047e08d20895b3bec25d8f3109923ca41e784ad2b5a3952256c10d0166327c0ea81e303b63adc79c8e95229a0bfa238c3d9073e093694f8f2c811b358c72a8efb0072015400481df020a02340aa8073105220ac123824d15b6218475b8059042e1bf49ca932d058a55d2169c3d507ba0f3c1cf8f251e723ca421882d3299a3d3c98d848084d705847dc425f9df620cc69080a3193e002404481df08e2422c79c83cb079e3c9479885b1022e53c47af81ed1d6e3a5437e88df24ba173c16290e1255e34e4aa1875f1525080632f85b6818f031c77d8105193e0b1487082011e42301440888272b563ffc03e808f011a02046908f2d1db2358c119804304d6097c5534201848e04141008eb705e2075441c882b2b5602340408ed917e2358a100c247272a098410b8201001110ae77d8c9f03aa077c0f18eb71db2184c79c430fa31a3ca2117c0fb03b605fc2d381350282386c69080af03e608bc3f18eb715b6111c21541f3993e022c03f8f2d14e2358a0ecc3e90f3e395425687ab061e3cb4aa181150b06167c2818f330ede076470d80b501ae3bec1628b6683b303e40f988011a42073c0ec8035013a3b62187c3e90f3e39542568db702fe0c3a3d5c17f07d21e7c72a84ad0b4a550c6db830f9df64384187889a895b023c04380811e5a34846b1843509591e7e2d385688f07128479b81351c36050c0a080af1e66049c59d8d210a1e09bc01d81232512102ca18475d82863cca3abc4510e8352f46b14723846a17643f5439f879e0f5479483891e49067e1cf819f1df50e7e050914d03d6327c08980b9289e3ee49978f291e5a098c2288d62833f476c798810907aa029c007801702e607ac6db8f27272a067c11985cf1a421c8c796839f081610747a785af1e650e7e96d839e8e4734840b9819f0b9e4e5410b92e68a5f14bc95146278c4e0b72347c38107960e62341c40b0f8119664e2853b16b519060f590c28c5b0fb42d885688c274ae400b86408beb1d743b485028aab0b9c39444fba8564bb427d451ba4fa13fa27dc4a9166d0cce1f59213066607b42ee876128fd0e4e5479057072512ce1f692b2888f079c8614437962e12048968437088d127e8fe862c8913246c49487232105119e0479068859b00ec04584b28007076c16692ab25fe4ab440580032b65108650e865f21f90fde3c0878303da13ec71c90a306f90cee0f6909285df02942de42d5a7a24c3a0c1c6830f56246442b891b10861f9c154818303ee2e745598489211e1f5c16a86130c2a0bbc87643198b061ac41fb87bf0eae146a11cc20d21be0cec4e2879f0aaa160c2a78421075626c493489cf0d621d1c308865912de24e40c19241093e08e4084831908cd11ae32c86110d061ac4b529157214e2d7449483d50212238427386d50bea22bc23594008aab0cec3cf89c521be08344e386b1139e46e418bc31712510cee19d89c70ef2273219dc20d0aaa27344e783111272437c84a87131f7a4dc4b4d89b1138a157c2c1831106761a3c1a882bf067a068409f857d1a6a3cdc1118ea28d1f437c3a390950e2646847de93710d320fdc2c187bf0abe3e443de94a30e82296c53a8929117a046c0c187e7227e491c97e83412e3a298453781c50ce6181c8f88a768aab437c4e2855f062208342aa91271f7a5a6c3898b511406290c8d085bf0e8e1a3c92f8a790f7207d493189288e5b1cbc3968a9e8f8b157c4e347c3892a59f430742f58b460bd23dfc537138d09ce1b290a904e51eee305860d1609137639584dd0ac244a2327c5390c9d019603293148f4b1c2ca5c473d96ca13547c48f70883f0814ad140618026003c030931486230c4420f89d28d6b56d40a6431186222f0c21086a7891e271a27bc6b503f613da20fc20d083e273a210c6a70841107e20f88670e7a1e944e445b58da216d23d2c3110c22107c3538b73172624a43f388e1263e4cd41cb96671361107e35389c5083e2dcc39683110c221a0c35891b90abe24a485387e711c20e5c2ea933502fe26c42aa90ee883f271418886b10d4e2dcc8dc892913920c4435886a722e645d44d88535083e2dca188c6a706222dca3c9c55916ca1db4930478b9fce51f412147778562514416f4311939a160cb4d912b0eee19cc1884777853640ac0a2837c8eb3064c90943ff8eda2b42019c03325960ffa332c5150b7916860c085bc85075a5c183876d28a1069e3a783572c7224a447088dd0d0a2efc395860d001a1994af38fa10c86486c0d38283079e)))) (q (q (ReplayFast.packedGroup 6 0x29ca0a80dd1c36000409e813b1e6616e46909449240a3c92053c09509423cdc0028df309563ca472a80f90c26029c400809b81363ce40f18efa814f026c79c83d707b63c949028f2c81370b9c0028df31faa1b8204ac0051be6395407c861302ae20ac430882915b6209c4088095022a518c39493c51c36029c0008007027a04ec79985b91a4251241f68b251e4a102cade80d71f0a55a4162809b0a063bec215876f0649026e205946d1e5258747de85cf2b7a0064414882f1056001426b84f10ed2196404d92c703123ce4a3d8e9481370b9c0e781a903923ada04ac0051be6395484380951562184c2aa4095800a421c7988e551e6e00146f980f9013604cc7968c691602000470d813d02763ccc6909333010e20a4592873515b6102c20e83dd073e01647928f3928763d3c37e40938c26395203bc09307e23ce2002c077012a39540938613021212840768583000a3cc455885b70cbe1db48a9847d267e3c941ea873480ef01dc093810901da001479b84bf0b563ca422a8d63250a54140a74127821203b404a80051e6e3cb42dd844f097e3ca2084c0ed012a001479b81271e1e042400b8f2d28aa06e62278f28824f2ac42db865f0a8e18cc3b3907e821301dc04a80ed286e16ac0a540ed81da01dc04a8e55000a3cdc4e3858f0b1216347968f331e620fb48e69437029103b604a8e55000a3cdc0768f310b1a271a076c0051e6e327c25f8f29089e115479685e91ac5026e047809a80ef025472a80051e6e327c03b858d0be63cc203bcc9f28a2001479b80ed1e5a01dc6b184551e52131c1354077a8a2043404a8e5501324a14a82912d00ee34840a68013010e4ffc4e38f250b56197c79890cb0372041c0e794cd05163ca2076d4510942025472a80051e6e023c2278f29097e3cc404dc10707b22e0204ac0051e6e03b4798810901363cb42c58127026a113c2298f291ac6131c04a9253220e14cc8fa836d153258c2093c0ed1e6236dc081809b1e5a0f640028f370b16042425084e711562b6c0938e1b026e52f409c8d211ac6527479941279e6236dc2508f2d07b23cdc2c594128137049c1268e1b021212840768f31021e050c0a28db71a42040c055825f238e005c9ff8f2525460f54638880b0136593c7dc95830011097e17380ed1e62049c08781431b6e040c0a28d21049a386c051810909423bec2a080571d2a097ca7183c907de0d3c79c425f9df63cc40f581ed00123ce4b27808907ba43aa093c24d0212001470d8f37024e3cca126c16901da3cc40028f3702723ccc2c289c68333050469041278236049c28789c4821305a492a80051e6e3ec44ef40ed82d2043c64f80ed097e130425a8f29021206641f680a329c6073c1978017014e02f4059815d1b6e3c9477d8101049a0dc406580090796202c845825f01063f02126cf21049a0dd2197c109238d093679491db1a0636a432093931df63ce475b90e105d62a0a0ccc0051e6e03b425f81991e5105761f49599246a141a084c0ed000a3cdc08481371f6205140938f4a821304246db80ed05ce12fc7948d2102ba3ccc1268e1b065e3cb41f694e3039e3bec08080571d2a07ac0f680091e7202241e8900f0ede3682197c0ed097e3ca4002844f1e6d09360ae819f82723cca0aec1090a6a05740a74199889e3cb20aec0ed097e3ca40028f37297a11546b14109993e17ca076c10f01da001479b800f28de005c6b18455033100160ae80050b4e12eca119049002a02f47fe857e81373bec0ea81df03c6076c2158eb71db23ce474a819f1e49001619d815d021e504464f80050136348403f808b0112358c7968ed9221a30742d4843706e214c48b8857c81370014084809b1e5104260ae810f250a52946b18017010a093204dc3eb1e4a057477d833b000a05140a08e1b1b6e02ac7988f3301363b64084810f065e369c2e78f2d1a023ee474a964f1bfd0fae0ae8efb067600140a281411c3636dc0558f3101363b64a80880f116601f40878c9f08e23cb48ec808529f2358c79c83eb1ea911c62d4843515ca13f204dcdb700422b346b18ab928dd0016798815d000a34840a0833b1c3636dc0558efb0212026c79483cf0fd2077c0ed842b1db23a547928d010b9e0cba04dc33b1c3602ac0ae809b1df6042408784710fd2073c0f18fd11e71001677d8f3102120cec70d815d021e001479484c908e25294a288017014e36dc94f8f2d0a5e1064792842b0fd109aea2891f507fe4e5a002cefb1e6204241e7826b2116202c19d8e1b02ba043c9518db728a2050c250800484d70cec70d803b1df6057408781df03c610ac76c8f39095a3ee479640059e663cc41e780551df60424a7f900b000a48f43f991d91e4a593c7fc80a304d6424c0f686fc86773bec0ae810f2b42129ca1f813509920b9c7988d7b1b6e3ca41e781371a4252f409c8d631e6601fc28080a30a8243b4a5080052c9e438419d8f248a83073c0f1803507de3ce2280c7571e5912b66c68f2482bb150470d8efb1caa05742c18501222e3cc42c98f3305a6041c256861328a236dc0a4843922963b647a78f3903c62e6a2a0ce5502ba140479885931e66445c2c184ad20de04fc29295051a4232642bd802f01191406a1f85012afa5982280c5411e52358ca1e84511e5905760ae8f290d1e3cc42388e55095a184ca2885008d1f) (ReplayFast.packedGroup 6 0x37cc1f684470dc1030e0538f2d012a01dc06180f98c5a3cc2061c813104200146f980fd0186358c07c8f2507aa206c4598881015e029c796810907de0f8479c8f29095213ec1ce860b09d104264098821000a37cc07e80c31ac603e479283d5024e205c03b80a71e5a028c08980350212073c8454127814e3cb403b80051be6160c2d48b8f1e6d042603b81f3033103e60028df3015e029c7968077193e0f9c0a08d21007603e479981230a1e3cdc2d48a7081f3029c79683e700ee028c2d792ba818701dc061807f0331030e01e80051be603f440b87ff102602bc03b80a71e5a028c08993fd048e030c76c8fb91e72505c74a81eb006a0f9c1f08f251e520e0427d91430fa617ac75b816f038d030e0028df301fa1ffc03b80a71e5a028c0898a411d6e14b479c83dd03c24f1c0cc40a7814e116c04a80770286030c2d381412a86110c08440c39e6600146f980f91c3602bc03b8f370a1e05041668d20814f01dc0a1845b23b201dc04dc169138d025603b813501863c9404a8f3107aa00146f98e1b01363cdc5c780951e62026c79b80770b0a1d7204dce1b01863c9404a8f3107aa00146f980fd094201dc093858309ce026c4558d2115b6029a093c0051be6386c057809501863c942508077024e3ca409981411a4200ec7998f3107aa00146f98c690a16204c8ec8adb07c207cca244133828601da093ce1b000a02540618f25070237cc0578f31094201dc0a181411e66348420e8c69278631aa04ac0c3012a0fb403b814302820da4084cac91361025603b81351c36030c79284a1000a37cc0a18f330282348420e81091e6e169c04a81f31df608bca3280fb1d2a1fcc337864103be0022084c03b015e143ca1940c380ee030c08485b10b4e3cb479b8127097a06e2093c077018604d470d83e902863ccc08485a71e6e143c0028df30b623cb405786d30282102c690803b01161262084cc9f00ee030c1f481431e6604d408980051be634e428d8b3b0f0605042588109002e0e2cac7853103f22c3c3c091db04761bf4985410982820fa40a195992b7a119439c863929322a4ca7884030c1d030e03b8199000a030c79b8f31094201dc6f981351c3611cc3ae40c3800a37cc79880fd094201dc04d8d210186160c2d48f2d07b2139c4558adb014e03b2061c09b1a423cc42508077138e030c07683e700ee00146f980fd193e02bc634881315b6050c5388f331ac6242424e40f9826a01da076c1351c35030e03b814323b1029e01d85a90b463cb4a338f328137050403b409587aa0f2c79884b71e5102368c68f2480ef00146f98e5501f201dc798808d1c3602542c1861328c650540ab84a1095220ac4168f29115a46347928b1f2802026618a8efa812b395403b808d1c36025479980051be6051c69080871642395403b808d1c36025479981471a42271c798911705a600146f980f909523ca41f08099014a4ea42418efb1e72102c0f188628133348404380051be603e4004914b1df502562228f30811b01dc7988e55011a04f42228f32811b04f472a86130b0601dc79880051be603e479985bd2a0a358c0ab882915b604ec690949b0816107479283e728da0ea4794839f089501de03b8f2507d20254046859f1e6616947968e550c26160c08a80051be603e464f80991c36518c0ab84a11056140c430876f014e026c3be8efb08562a4c16283248137395408a808d012a1694796859f1e6601dc79280a707d2184c2c180051be6518c250850301f2055c4168f3907b6492c74a84652006005c04d80d6814f184c2c180051be6518c25080f90c123ce42158466813301dc79283e9012a02342d28f2d1caa184c2cf8115000a37cc07c8c9f0276235c32282c50132140c77d842b0ede2c2c04d86090bea4ca479c8fc907b63adc3f288650185026e1f481150a0607e40028df3193e1e0458792911d2a3ca41e681d8813302542d28f2d0b3e3ccc09d8d210836395430985830942029a03bce55011a184c2c180051be601dc25094631c3604ec04c4077812a02342d28f2d0b3e3ccc20b83d31caa184c2c18115000a37cc07c80990276386ca0a81571c5620a441681cf1102228c04d82411e520e04228839b1ac6185403b4099812a02342d28f2d0b3e3ccc72a86130b0634840a683d3000a37cc07c81571c5620a44168adb11464fb4a4e82411ac60a148a48ed8811b271c08a8e5501323ccc2ca8f2d07da146c04a84ff0962141c3098efb01da3a540ed81091a420534322950503f2307c0464109812a04541f684ff096e3ca428384a1000a37cc72a80f90276027c70d8b01102e32043ec92e115ce3ce2076cefb193e0fb408a80051be6395407c8b0f2b1e2a4c32280171276177c04f8f391e4a1504a4540999caa184c08a80051be603e404c84ff07920fc479c96871df5026672a80051be604f470d80af012a04541f18f290a6a13642ac80f909422c044098817028e2b6c410888d1a4200ec63693e72512048420586950a1207dc2ab8fbd2c3a3c9459b91091472231a04ace55000a37cc79b80950b06163c2c4858d1e5a3ccc79883ed027a045427f8e1b0942525458081471ac6204c690809915b631b42058b68812b02544e340a7800a37cc07c815728c62c9470d813b1a41025672a8613000a37cc79b80f902ae209c414881115b6025425084ab1e52)) (q (ReplayFast.packedGroup 6 0x2a820bcc12706e205a417380bd1f7a083418889c7225609ec16d80c71432067cb4d814502c242d43ba897d02f206a41f48da1031106a68d28f4b1ef1067e13d80c70142482c567965f1c9e07bc8ee83b1033e01b40a2800f1ec6471c38f419f85b60626ac0868682f308347de816906e242a4aae954f0c7e0c44895814524162b3c13d8e4f0762340c06386872b022862093c0bd06e23c0400e80bd02120b9c1b8812702f20b2c4b5412782120b2c08080c9017a0b9c1b881270312067c9968b0d1d2e00540b781db238e37e4acb880b101a20cc4329303064a085c006865c833f0b2c08082e71d7a02540ea84a71c3a4c8440688650d3e0c920c4c2e721523f1475e81ad12f1049e05e82e706e205e2064c0bd02120b9c1b880c9003a049c0bcc5cb01320252093c2cb1299032605e83711e0102f617380a106e203240938179003a062425391c7001e02f403a833d1d6238546ae832904a906261b880c9024e05e40c441998eb62f349e64189a1aa37b2099c2e7026505e61738b0d1f8a0afc854813396f61d12093c01d051a0a441b8812705be472481a871b095e44cc0cc899c824f0a34064810905ce049c1678e8b02465474758801505e6471c6f64127851a0dc409387b7026624c415f90792a3a04dc74582231a31049e146829502d225ec4e3898106d63f0c2478f66819304241b882ed024e0a3400e82cb031203248e482bf20f2547409b893102ef376c1118cfc8193049c00e828d01923f0c7df871b05be05e2064c127021200741658189051a0a4417682e702d2263409982df05b640d40bb84af0332032438d829105ce0dc413e8265039253d40b0918915da380a064c127051a007408482cb02660a4481a82db05be05dc0c482ed05ce0dc413e81c902c245041dd8625019106661aa85ad1419062617384a724aa026483c9131026725ac1aa8980824f042409382cb0039049e17582ed05ce0dc409391c9057e28cc58689812486129c6ef412785ce0dc4099835313ee42a44a68fc5024d04ce173837112d6172c093c09904f90426084812705d636aa084cd9b06e236ec17381090132048c00282e70212129c6bf83291b560dc4614833f05b63664164896a824f0dc46dd4123a65a0a349ca410986e236ec6008d7c81fb476c7dc85b281f348bc84a920a812b02546fc40cd9e023d043b88f4681970cf416091c6818f2f246d640c38e161bc2053c70b0e26597c1844099a3ea0adc8e3409585e23af2049c6370f0d0236035823b27c23e2c1f390a281173d9c00e4077822a550200ec08d01260016046807d00ee001404a9087003a358c8a3808a803b01dc79880051be602542548f29210e12840468021003e00746db80f7010a020c7968ed90b52479ca8993a90da217ac95a8f392c9e187a045d285011a007464f8d21029e022c04485a31e5a10dc76c408d800a37cc00e8db7015203dc06580771e6200146f9809509523ca4250808d1e5a0f6400e8db701ee327c405908b1df60b840ea81df03c63a5475b8ed91e7205cc2fc85d109a21c8c7bd825b0cfd02360028df3003a36dc05480f7011a516472a408d811a160c04c8f2907c201dc79880051be600746db80a901ee327c05191e709061a6c20580950942136c8c683bf2a263fa4792837f0d8645e41cc867f10f6203c77d80cd03be078c16290e11db23ce41168236813301dc79880051be612a404a408d812a01dc79880051be600746db80a901ee12842548f290196202c04c9401011902660028df3003a36dc05480f70196203c45980771e6200942768099199101de03b80a71caa184c2c180051be60074a028db6814f05a403bc0051be600746db80a901ee032c03b8f37000a37cc4e3801d1b6e2014408856116d901de03b8f2d000a37cc00e8db7015203dc06180c7014e4e1409b8d631a4213340cf40c780ee3cb400e8db71c36031c72a808f1b4503b69e78148818f030c03b8f2d09b200146f9801d1b6e02a407b80cb100a207ca0584a11c3615644e380c7029e4f3c6b191610ca1030e0538247000a37cc00e8db7015203dc06588050ff6030c09b8d212ab61d02061c0051be600746db80a901ee032c40287fb014e091c2ac80771e5a136470d80c31ac6271c0639285029d031e0028df3003a36dc05480f70196201440f940b02a614d40a2859b1a422314297803b20b2103c47a8122818702149fe40a780ee3cb40028df3003a36dc72a808f1b7d01de00e83ed00ee030c0538153239a0522053ce55000a37cc00e8db7014e502a061c077003a052c77d83ed0146045c01a8f3300ee00146f9801d1b6e02a4283876f1676030c75b937305e24384a3081ed1e71030e0f490030879029e250862c80ef01dc2508095803a36dc002940b1be501de3168e550c263bec0028df3003a36dc05491d12b564384063882710224f2417382f1265a3ada00ec07701da00146f980af0186025400e8f24812b029c796809500ee00146f980f91e6250ac18740f98b62550a00ec0770282348401d81431e66030c0028df3015e029c7968095003a1fbc40f81230a1e3cdc07c80a71e5a01dc2d481411a42050c799841d0146025408980051be603f4a1583d51e520f8401a81f309d5007620e80a71e5a02540028df32892526c00e80891ac6037476c81091e6250ac76b8f288213029c7968077000a) (q (ReplayFast.packedGroup 6 0x26613780988137365470f8f0d021225f204cc48103122a5c7b440958622029c3d7407f80a2261a013c099004e02541e380a102c200d41b8807f060e1e94002805102d2026c05c80bd051a098c0de825b272a3d9c10687b10f5e05142a6866900a6032426a83e929223cd488c839481931e4c06440bd817205a44e3809b0132009c04a83c70142058401a837100fe1e94002805104fe03e47b3829b017a03440a1814500d639240bd414380fe25847b3814f17e614d40dc817907e61ac41a38733176a411c4cf86070eda5bb463740bd806a0c1c3d282e5046651f411a86251f52053c3b583a707be0e8c2ab85fd14e6101c60e94b08173026c04c8027012a0f1c0508161006a0dc403f83070f4a00140b4813702721ec47b3828d02f6208c14e812b011a05cc0c7409b813205841b88027012a0f1c03f830706161e940028acb01ae02e405e932e81330dc401380950f4a05a47ab8ff3269e4c440a181350e32101464c873c812b0264093809b012a050c4354127ac8208e204dc09b000a0144063c96913060d1449c409b86220266002805102d20dc404d8099132e25a41a589331f5e427c02e8135027209bc0c440998132044c8e4409b804e001402883710136031c146810f932e2d0c4c140c7858a00142e580c70e8a260c1ab894e818f3c046fc8ebd01f6075418e885d10be204440395971b7604d49328e1c813700140288997013625a205ec28d1ecd026e1a38982813307e41b882bf23fa46a47fb82b32a620b749059207266101fe15f915b1f29009e08780a106e2009c04d80992542484c7ab936303d60a0c01a807f05465bbca3e407f821e028404d8099242607ac01a83c902d24a849b18a5d06e23d5c141814302820b1401380bd00a2098c06394fd04de34cc78a8cdd1eee35c40f185f300fe52847b740c786e2026c04c8f5705060a5490980271fd6043c05081eb006a05a4950936314ba050c05e8fb90c6e0f94137857d0385026e013812681274e5c70e8f011b76034405582cb25f64e540ea8ebc804f026c0638005017a024c028837104fe0a3414d802723ea02640cf8a850a6a053c119806b01a2298c29e8aee804f043c8518169017a0dc40d492a124263d5c52793630466050c0c78a5d04de337401381c39e963dd20d4c28d000a02f404981b9035205e41f981bf868e26720d4c00506e23c044b782cb272e36ea0cfc217033e25840d481b9930226bc1a38a0c8353067c0bc83f317ce1a1448d88e103fd067e7808f431c3a050c0a28dbb1a464c84165966310161fd47fd41339b263e0a063c169021e001405e809300a20dc409a84a702723d5c063828d0536428c0bd8133138d05ee7a1818902f504ce08784a722fe02eca5e8137026604e40cf81a9031e2d8a0d4c20502e64e345b1419f827204dc05d95a1026a067c0b989a32b6e12545a3852b287e46cc4b0817908c636520cfc139026e067a099c3c9027204d40028309057604cc0c4819f853a063e35490531cbe467a0c4cdc305963c52099c13302f726040bcc96b06ae2532099cdbb1e023af46918d65020207540c74127800a02f40498f66818f001405e8093026a129c7ab8f668127043c0508371057e024c923915b268a0ae4ad0917f0612079c6d4965f2dde071a05ec37100a202f404a8fbd02d20c44873820d018e04e42a68f4b019315f406441098652269c3dd8dc700ae3a92068cdbb1e023a5c02b8e1c819b391c0668dab1d16385475482cf10f103360668e270ee23882066c329134e1eec74c80571b8d03267128dc51e2e015c75140c7814244ac18880951f7a3eac3d8969b018e129c8e38da5029d031e00280c32cbe070c8738d850c7e031c5ac8dc71e32448c89c8bdc818f27fc0638dc722462a8a063c61b0f760d1452840bd821e02cc0a1886b01ad0256681809480a3033402882e706e204d48fa80c7057e41e458680bc818f0b9c02891f5026a050c089816906e2271c08480c7041a44ac43587b3228a274c4e786690a6e003427089a0818f0dc4028814305ce47d408480bd026a05a406380c9037e0342084cf4324423c52068c823053a29f4ab640c985ce00141b8805123ea02f406881e7028204d40a1811302d204cc2e5920b265a03247a140d185360a542e58f66819b01441b890a9028604d4aa79245018d032e7dc901f0f0d0326adb808d09c209ba063c2e700a247d41b88005017a3f147a48fc9051a20ea05ed2310d5502567de971b2069014608482e706e202f402891c9057e024c0028f0121ae37e43558c29161a098c091833f1aca3a5c09b8d232b0201fc0014093894e032a028c0c900a205848a08291017a042417380a106e2001478081010596031c049897d013237e404a959702f6203431288651e8e078c19240939e02328c17386370e72024c2e283e92922025406885e6818f02f4002805105220a3406480c7206a3d9a063c3711f7a083406340c980a205848a08291017a04240508371024e03341f49491203e00147808f3f1e763cf408080c8824f05840288291017a0424050837123b63ee410e8fd1000a3c047548f3f1e763cf4064c315059622640678d2310160514442893f1e85031e13d9035018e25f2028c127041a3ef406480bd05ce05a41b8827f02c20c444e3912b04f60b6c063897d14321d340fa819f216a05e4303862b00a2) (ReplayFast.packedGroup 6 0xfc400290430d2e13544e38587022a12e4258857d21f61e64a63812f0c1e56fa028c06d022a42d41f8829f203e0a84a48801909aa01443ca86990be61bac7d6919d0d724252028c051022a051c85a83f107d20a7c80f869b24021baa028c115216a006403684d507e20fa414f901f0542524414d81470aae12543cc813d022a1c84821805300a214cc25c860f01ae2a4c00a87432a3a2e92036c115053e407c14a829b003200140ee806d0a6a06042cf816d0a8e18bc2a989bf12ca252450689eb0132277434a81f50d7a02e2036c1dd053e045480f90b507e20fa426c883500da56fc06281f92d06001414d82a1221e16e414a8019005e16043cc96110a4e0dbc4f789cb159226cc4dc82ad137901b608a90b5106a0a7c80f82a107e21c841f48295053605e40368011001e035c0fc95fb2d064cc490980c50e960dba0bcc005029905b6017907082d700641bd415d830227420a2c65f0b79050e8f0834c82031bd401940f786aa0aac3a9864c81c30c5c5c940c38a86227a053c5ab0b5e197a04cc5bf0b825c7a044d451246e0522041d6d313c501fe0b5816d000a18d4379407b9b5e16f44e340798e8e1ac4a12903a8007000c03c86c7216e0d84a9180190f3a5a349e882750de61e1c5d181b72171000e00184f512a21e744a6820d12ca0d1c00e407980f20d84147400389ea548c3b0809300f2006403f820d0ede0df437a93d1125a1bcc987878702f6400c668800300f63d9c83a93ae80f740ac7b3400386fa1bcc0b282470006051409c8b6908625b3c929857d1e96030c1728eb48007334433c81cf06fa15a4b8386f302ca0b9c123808900f6334433c837d2e0e4c3c37980c505ce000c09b814101060b94186943d1e963ad2041c09904de29f47a58e191d2636d402b8ef6800705840b2902b0106000c95794088007053c4d18df5034205740f89407060209bc76a8db31dea34746f88e910202087c0014089894214c42958135270a04dca1e9485273a102c05380838112020c68840899aae022467440a7814e367c6f18ef91dde03dc53340a79ace0c8c42e885f1be6204456d88f101c24a6c67b40999d2236cc77a80571c2d024e3ce801906fa03149b7807f048e0dbc15982d5068101fe01993d10d8a0064453803300321bcc9ce878680a3126c1ca403386fa006600c802f21c5006614a803300320dbc0624019853e0a54019801902f22eec0e5807f000a0a84028829b0afe029c04c89c716de024c8e9854b16ca3c5c7668e0915d6371205bc0a90ea9026605382a1052a0064002829f00a215fc04c807f0536271c0498115027a538405b40a780f205e400c8033053e2eec03f829b052a53bc6f38431085211d40a190030f0e23041e2811127be029c062417b8e2640420bcc07f003200141508033053e01441068557018a5b9c08cc1310231050ea779297019504662bf8914816f4a5c39080d7016e0d0204cc07f00660a7c04c80d5027a031406594e12dce1c84afd4099853e0a6c04c410980d6063a081c3331ead03e63cc87c28017075c00540d98206139a02fc0d900bd03961aa91d481a31c7410440cd8d8a2b5a064c72d16a503160138374818708ec11040bd9b26240205cc7911521029e19c80c481433d5c535409b8ce20c8204acb551ab9024e5948f0a80ff0064002807f01360a8414f8645012a21fc14d80510afe024c13d85e1086a0282049c00505420a7c0198051003201fc04d8645012a052c1bb829506de21fc2bf833907220a6c049807902fa20fc46080a18b0e271a04ac2a105360454ac780951b49026e002837705420a7c03f803300a2006414a829b041a07e404c81152a8642d4a7080cb292202542f087810e42410c994950d029a10541b7857f121e09bc16b4099a06a18c481340958d360a7c85a80cb07d2567465b4093961a3f140088bbb00d9022e1eb915c80ff0014150829f00a21e1c37480699b5e271a028ca1d146a095c3c3404d829241440a84019800a0ddc150829f1b261e1c3748069000a2a5401980692dce006401dc1310af9006601982a1053e364c3c39309299e0064b7380e50b8e1d7c034834125fa19f4109857d00360e548dd8a8880330a7c1508d930f0e1b9403c86df052a013498480f50066530cb55863b0dd20a6c03484a10ede001426481190782442c0098019164e085419c857d1f0214240a389c708260b0c37d849d06624a2401d8ce680670a6c27a82a100660a6c106808a8067548c3b0807903f210cc261402786ee0016013879702c201fc3b38fb1014e02e455d941107fe02e49cb80a102c2009c03f8bd30ce23ec405c94110f2e0dc43b380a7120a52944ca8673006604e460e814500a60af41ca821d1576589c4ed82ff03320db4b2c8663012a473c854800500a205a44e3855707420e9421890a321ce024c04d80cd08c6280a019c02706e2029c3cb816100fe1d9c05c8abb2c4e0db4b2c8bd30cc60254002816901420264019929500d6482a019c169000a009c03f965917a60dc41b68663012a029c3cb81610ece02e455d9627013206644e38fb1120a0bfc60e90a900a2073c0f581ef0bc600cc09b88250db62b7c5ac8bea817301fc0138371078e08f2053c37100fe009c1b6965917a6198c04a86730ece0584854800502d207e43d280c303ce51f4b2f878b22a223ac0a081452c4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f4b838743037611fc27986348357027c6c14199a356278a0c3c5392d8a246c470889d0d0a1574231901b04921c149314175813e27ac4f689a101ee262a0b0c09f1045056e07d8e2c825f24a449588e10fba061c2cc86072c0903e62ba80f882532b544e28a5d166903363629587019a121c0b0870903ad03861aa953b1f36232204fc09f01c104666f68e51282a3852064cf151e1a106c68c409f8aa60c449bc83ab041a0324097809f023214242c1812902ea08e40b48779003a16e42ac819908d62722094c54f13610466188809f02524de40ba81690756154c2de85b909b2156411c812f0ef2278c8ab8aff15560464526409f8aa65b340948239035616a443587790a9e027c72986b502a2003c0ad409f8a9e1de42a981ab0b52052c0a6809f0a2a10ea0d5c55310d60c442a781690b6e1914729809f0296045421d412d8d6209c436a40fd8b7216cc6c49043022e03f2094c5452d3604a2095cf03083a3462094c54f062208342a2886b02d22444094856f0256056c0a891111ca604b20add5bf2b1e1992096cfbb028904a63d896cb0f6503069a9856f0182073a015c9d30056271429a91910cb6273a015c9cf0e561a143d189131f0e04a409696a52096159438b802b138d04b64d09085131504a64898f8727460d44b5285591232234448d88e10d621cac34283430cea262c8f2892302b625cc096812913ca06ac30386550c6507a62b2909c83cb05d450441e194ba059a0efc2b10ed60d84ae8417d84664ed20a7c1692761030639282bb018255aa046c6a900d605340a78161000a059404692f11cc611241f3803503260654a0d405380a617b20b3c56f0a8e4d4c0ec85470ade55bcaf1802b142249b4b288a8d08fa11fc83e86710cfa19a42b79569092a079427990cb02fa059c38d8f1f299a135a0bec6710cfa059cb83852d0db1059e2f78da903d617fc38d817c805715bc2a3925103be1b442b790f70056059c2d88ff1099d00ae2f8910d0ade077c2a384910ce219f433495692ade578c50886d121ee160c0f084ef0a0a4f042429625001200ac0f48955109a0dbc140846f040645f20f4c6d1048e09dc105955f1b16324c2f2917d16b24b0469b8d751c76382a0f2c56f2ad21254b6d84cf299a16ca0f0c56f092a5b6c26794cd11b5077e36885470ade43dc9a984a7281e4eec42a41d9894e503c55841d787de2a2a0e7c76d0e7d03e63b2956901f107263ac95bb0d5201ac23c841f2b11017e02f8de91bd612946f241c787e20fbc1dc41c3a8a23d5c37741bd87b2542a0dbd2a1087d068608a90a2827308cc0f59429276a2b9446086e7086a377209bc4b507fd049e09c8ed081ff03fc51893c881c3049c4e3812f01c2157c09b817503420c440cf899d045625bc1c3893881c303843ba89c481c327144e6952d138e04bc0ba80e1139104de4e381a1025e05d43ca94dd026e06dc0de83ff091a27145cb892520b25c4c4d841bd825e06840ba86f9026e53744d889c505a20c6459841b7a6e227320d0c175025e049c32d419f86c203120c7c7050e0e0bda09bc54d10d504be4e9812f031e102c86f83111f7a04dc9b882732aba0d440178bcf0c0e27243c885bf0d1a067c4a88a87145224840fa96911199067e49c94bb12dd066657a8aa3068a290a09bc9cd041a1a9c09b85532a9d04de01796f6825f04bcaa689c4825f04bc0c7840b02ea08344e3819f033227142a68fad0eea1ec4b28866909021c4426a8daf0a6204dc0d084690d660c7c56441a195462ccc9b2419f834206640cf41a186c65abc4e2419f862204bc86f8175033e1dd4b57899306a218445608a2529762a020cfcac3144e046454d412f825e0666435854d138904be0979175139104be86f83110a9a3ef457e812f1551063e89589b082eb08344e7412f928204661a2801c80d3036c1294033806600ec08c817502f201a401d80330232396c159834102ea05e49b8879b025e271a0bace5b245904be785812f20a100ce08c8cd100660acc01d8e5b06821bcc0fc879b05be0454a908115027a140c45085b88233472406a91c9243e0acc16e82a123fa00ec0fc8119068245a4028817502f30a942de4175827a01a208cd20702e900ee5ab81790076028c08c417b81aa00d20bccb570076028c2c0817b0e79028e1af80c4807700ec3b290be807705e40cc803b014611fc23d937105660d044e381310afa155c6cb403b856606641a0803b033e189a01dc18f056606641a0922d10aa05e4865803507c200ec2674199831e0acc0fc82070422172415986730cd6063c0d081b70146066401a41b78566063c0fc909502f606a40db8de713a2271c4d889cf1742274a0dbc2b30c4d06a631390ca83430fbc376419f826a0b7a0bdc17b031f03548e4417b82f605e49be417b814600ca0bcc2b305be0acc08a817b02f24b7c159811502f6063c0ccd2b7261d063e1598341026a189a0c4c1e505b905eea95901e82f305e4159877b261e05ec1a04179822a07e460f82b302f2458c10386e282f306240bc817b2bf505e6159811507da07e41098339223605e431684b308ee18f40a64189a3d605ee09a803282f30454283960709fd05b62c385b9138d04be292919d164502e67028ecb05e23c4a04cc4f907ed01b609e8b0280a7129c8fa815080a3045414f901f00a201b400c84d5216a) (ReplayFast.packedGroup 6 0x3a8441640c1807600cc0028e5b2bf604d48e4407f8202273c39580450a7644d44898f8713a615ac961407786921f82022c07f03da01dc4e789c3138a030402289d281831a4435e856d296a554c0f8899c808b1c3c022407f8182173c0fb807f138903064e289c90ade059c2a3956d0be2030407e81bb021254f40ee82ae80ff151c060407783da273c4e280771362030c4e9407780ee007403f84e5126d01fe1a49553133501de35e874708ee1a6cb0a928521ee45bc8c6810b0ab21ee449488dd0fce0e5c03b872b13862724345853f0ba60e0c4e54077803a1a6c23b916f074a43dc2a1807f0b4201dc1be829b2aa65b747938264838325ac4d28b9d126906768a982a52b25045e0fc801919a20df408b851b125906362ba8fb12c96468c5894189a00224a4926417f88c20fd448d8913112a22744708f8729a6108c22c855b065641cc84e824f2ab6200c59b416986ca1b340cb4017802e070a0b2d05f1362416c82e9203139a5afc49c413799722722084c6210381005e81489c711720ac40fc8109262249e407392130036062400b95ff02ca272200bd279056206243b68017262204dca118d932716199a0b2c1730c4618dc2ec9065006a45040b28378821340a452e835101a705844e382b1003627143de8925133a27242128fb3127100b652e87b7139e22e43a3872b139a00b40b08f4b176d00b652e876d02fe14d412b80d302120d440164109856205a4909969701a604240b98189033905fe358872b0e8e5b144898f8720720d44b82412f84c2401497e836e82134e3c354806b14da1ad204cc7a70f521bdc8cd408f829210e40a54079811e05544148adb08be526a034c1d503f90196124800d018d006e2e7801b0007000c4e6401b893e03141a8899d0d621cc40168065003601a44d8401ba4260634345873125424c3400d90a3021214d42a587a31962271200dd2a124260634829806b0f6e41d400d8d790cf62c2c24b849b071a1a944e28231244a14e422d812e80cb02644e3849f24263fac0328a5d138a14e43de89250fb632e457981d1128100b603c89b1005a271c4e481298df2273a03cc68500f102660b492131eae40a43b08099247e51440e7407993920ac4358921302fe127c03c81d104f20b9c3c481c9244a40ec3a8856b025107263988929124a1f9c3ed85d70baa44d45ac8411146e152453d407995e62bdc03c8576805b5c1401692a10aa2072406982b1093e1ac434281e1205209e40e889cf0f122bca13cca450f1225020f0c36124263fac0bf8f570562127c844945100ca489418689290ed61f9c5ac9573139e2bcc53a81a7169d00b690992a10aa207240698feb1eae0ac43cc81e103860a0c1868719005902663b081f92426026491d406585621d843bb830c80371aa48d380650035044e0899212825b0d4498840918d0a1e343a4860d0d5e1cbc9d1890315b21104096921b0c86249c0e9859101220c6c16384a3155908ee80e92850475056610b86d11ca2357468c8159048a00e411188291d162b6c0f5805b054611840528f0c82b707540ad423786960d1411b427783be4b14782897c83f707ec1ab86bf0e0509d682c87db0c9d065eb8290a90f921d943ad8197035b3e244e689cb138607b480689ce832f5c143e4875b0eca42a44e38f891396270c26a83b71eb6544c96a8f6505b2117c4d841918c1a1a14933832d035a237486c890d0b221dca033c067205503a6173836e818303040b340d38d423d5c986921301a606440cb84792dba5b6200bc017001e03a45394025804a0b2c6ec84e318e509ce08a901e813f027c53f404d813e0132087c09f021d09c604f843c84df027c7444265813e3d9a131c09f1435097e04f873684b7027c14e4257813e566a11fc09f047d095604f8a2e849b027c4d64249813e1972120c09f04dd08f604f8b788473027c4cb4237813e2c1a117c09f13d508b604f8a008443027c570421f813e281210ac09f12fd084604f8a20841b027c2ab420b813e26fa104c09f1291081604f89fa8407027c57c41f7813e1d0a0f9d06d1305075e04f899d130e25bc4e88e8d13a506e604f81b88327027c4a88967129e253474689648283404c0a441139eae044c339848702820014b3c411383263d5c24381132b0e075c56b41cf857657aa0aec36512a9011e2db901f0b7100b61ff8b0b008e27bc1b09213261a3d5c0b492170562057431396f72e0200b42c0814d039e14a40f9402d808e0d84909930d1eae05a490b82b10c4e5bdcb808233276a42d42c0802d03e5057604f816902b9011e1b0901d2ded00b620086710cd2151c3cc802d008e0534294970083e707cc0d480510b7907ce3678a8f159d073e98680350a060bbcb7b40c381861812022c9cf013e07cc4e889cd0f1a1a14022888b227a1ab43648955139618342b982e3133a059c4c389c507f209e2022c09f138607cc4e6804513a21a143c68009040615642b881f7138a26c41fc8169039e16844ce845b11a6272c3b183fd1f7e261c4aa8be3050213dc4b78939271e2722101c09f138601144e8868523463ec489d89cb130e255419683c30cd907ce04f89d10d8a1ed41c289cf138626c40fb938303e507de2ac8571225e27120f9c99d20fe1d9c4c3913b12aa10340f8c34910a107b604f89d0839f0d7c1b941bb813e059c83e95690182)) (q (ReplayFast.packedGroup 6 0xb241a6887510ee20c43fa925d00b2343a025c081027605543f8807e808f0b247ed4013851a0a5c10b800b003a001402580131baa38bc07d82c903b6011c18e885d10be20444178185000e4cf2023d1bf2b4a011a009c04b00262fc414d8299042e002c00e802f000a041402a80b500ae0b9c909813b01ae563cadb8bf3048a04f4018805f02be20a44158adb10c201fc16481db063901fe6a995711a15017e2c18daf16064b947e9876d01a2134a02bc28d005e0dba02ac04b00262fc414682170016007401780e9020a015416481db063a217442f8811105e061400392fb267a35f202acddb1aa6366404080fe80970a3410b800b003a00bc002836f05ce484c18093970c96012c082805501e2366202ac2c9063a217c403882f00ad012e7178e3d1b1e2e24380925c80270a34017801324260dba023c01d008e38ba01ece0f1aa61c546cc401385360a64146821700160074017800506de0b9c02a803d279e01d4009800f00964e3412186a3075e03b406b958f029a00c407a865f25ca017c7178d071cc239b40ed889880bf331402f82c903b60c740fe885f039a55ec209405f9bb62df4707405585ce4e5c1808055020a2f1c325831d10be201c41780571b324c847074057830a497400393db1b3501566c78e0d00ae38ba01ec03d008f0b244b7403d9c5e376c6a98bd71c1d002e02a8d19013a0014728801d005e041c63f8d5d0102055441388291022207c403800b1bda01fc14d823300d600f474580df1b5604ec0a38e1500f62c040238ff100bd01fe0058ded000a394408380551a3231fc6ae808102aa20a44038827103e204403f8f170116385458085670ca1022e09d94a91b5501fe0058ded000a394408380551a3231fc6ae808102aa20a44038827103e204400e802f008e385409d8dab085a4bfc250824d02621602023cb011fae194201ec00b1bda0014728810700aa346463f8d5d010205544148807013a007414b82331d16037c6d58273022a3c34a4884511e11002e0028e51020e015468c8c7f1aba02040aa8829100e323c00e800b007a4124a11943f06b617ec9508e15013e36aa01ec00b000a394408380551a3231fc6ae808102aa20b44158f17007a271c0e485891e1a3c5436b8439053e303201ecf17022200147288c7f1aba0204083803d015601fc2a88063029e011ca4f8fb903ce3c0c78c808b1d6102ae088809d000a0a5c11990a3163a3a2c0e38f091cfa3c6203fd5a9001e4aa422a8f08807b0444002829b03ba5bac7ec95a88017015468c8c8f000a3944788800b1e2e16344e382010b76454c572400b800a394408380551a3231fc6ae808102aa20a44038827106e207c444802f00fe3854584803d048e002c193835b024247d40558daa80173854728801d06de0b9c1808eb10016051c6d58f57013f0fec13282331d15002e0a5807b021a02cca288fb9294a128478c800b1e1101fe78880051ca2041c02a8d1918fe35740408155105622b400e813b027e36ac78a8cc70b260b3c03f8e8b0466093203fc0bb06b641bc8fa8c59094236ac78483cf01b1015603f80051ca2041c0438c8f003a3ffc4148adb03e2085c04f8ded00aa0d6c182826515a23d5c98694110be6040202ac09f1bda015400291f5019207840a4409f800a39440838fff104e207c017809f05ce03246ae809717e2099c7a980751c2a0c9c01b9374819300740028e51010e041c7ff882915b607c41138217104e1fec03f8583191a3224017835100f2526caad8f0d08160fd41238fed03da393c1b78929069600ecb928980813f00740028e51010e041c7ff882915b607c41118e8b03d6209c408807f0b06015401780ff01ba2dd4ad38dab0002128470a805b00da04f413980c880ff00147288107010e015400e815f104e20a44088adb03e2085c1118e8b03d603cc6f689c700fe0b9c1b0835b023203740ac819b04ca04f4000930d00b62734064847d216901fe04f80051ca2021c083815f10522b6c02a802f138e0bd40a68f1517e23574a4d840b019204ac05293bd00fe07b204fc0f31bda00740028e51010e041c0af882915b607c41118e8b03d6201c02a802f1e2e271c558812304e604240b6926d037612840c0809e8247394400e8dab02a210b497f854709420d2c04f40f3803a00147288087020e057c4148adb03e2088c74581eb042e20b4017814123ea068c0d491c9024654748c98eb1002a4bf407981d9138d03ce0798c8f18b213142658f090e4e450c2ed8f188353041c1b78f53048e43146ae4141803a00147288087020e057c4148adb03e2088c745821700aa323c1ad81f70336271c64780b3021a0bf400e80051ca2021c0f882231d1607ac02a8231029a050405f865f035226548bd4231a8a2323c086813d008e1314135419b9eae098ca8e819b029107de08885fb1eae098ca8e8141033705442a389a2820f323c083819b1a8a3c442fd91f482b3085c00e80050da223640ac41f19ff2016470a803903c32fc46ae417d83d605f20e7c67d0ce619ac21a8a5482d7109c7f8415792a226bc49a86bf0502055c0b58960807f00fc3d141c99e2e163c72841bb9ca2331470a8e5128c637b20b3d1f51b1d055e49a89ab2d02080a09ac42f2b51042e11c899924ae2622084c13d04e605b2080d2c91e2d03f67288e6f199a39d2061c10702ae) (q (ReplayFast.packedGroup 6 0xf2400e8e2f059203bc086803503de39d407e83d1097e399a019ce2f03b6007416482230066217c18e832505ce01fc0068a48804b0014007802524260b7416d82b52dea00fc8fa91be807f0014007802524260b7415a872505b6575c0058e2f03b600741648013126603541118d07013a00f40f78fb91fa2087401a8e6d00820fc46a88e6f010a528201ec00f000a0074909801305ba0acc16d8e2f12660ad4b7a8e3d2652002c0ed82c9005e0d4473a8bb3007a0c748fa9210807b05c442e885f106e20bc0d981af11261aec562822103a22b8a012c01d0026012c005801d000a003c71782c9002600bc1a8827f004a08445118a1300fe1d4c193806500be006450f86850882181c3c3802f000a0dbc149829104c2364c8e991be804b002c002800f1c5e00741648215004a0074002800f1c5e088c683800b059230cc0098c7f1aa20214736826506ba015c04591bf12d1009600e8349000a003c71782231a0e089400582c903b6004c017835104fe00f412480c70ea60094b73836f145a098422091bf0c0e47d46c080fc807b00140078e2f003a088c683800b0592076c017835104fe0d7401291911302007471782c90432076c1118d07004a39c43d08225186230b44b9803d0ea625348368f8f124e144428690c705d23c7201ed42117ba059c9084025827e051c70686771b1d003e005801d004a0b2402a806f007a076c0828013005e0d4413f8155105220ac4178861063a0c943b7874d1302085449882650f1e1a4c395821906ba253405d86bf20da0694a0682e91252249c492800f0b7e173c86388e70fb604c401f851112e5015601e82dd056600bc02a836e801f0074009800f06ba099402ac06f001600940ed810505b642341e480d52281003e01e802f06de4c64047803d005e0dbc193806f0016007401282c9000a003c0a4805523ea0cd40558e10801f00bc01e836f0016007401282c9001e004cad49091047a01bc0ed810506a209fc0aa898112d225344988973105220ac836882f10c224a419283f90a421dbca0680ba801f018c002800b004a00f4037802f06de0c9c00e82c9006e01540078e11014e02ae9478dc8814f1e6c037803d0016007401282c9002600148fa805716e235fc2098c7280c7002c00e80250592001401e806f005e0dbc193803700aa018c0828155130208544b68827103e417c0924055803a052402a91f5044633f468793d919fd023e01e802f06de0c9c037800b003a0094002809718fe01d401b80550446343c67f814927b247d40bb406fa38201ba045d42903ce30a446093b480df020401e8013003a00bc037836f021e099413095d705b60354075809480df001469680131ab250a40408bc100fa00f4005801d004a0b24017835d00ae53bc69f8d7500de04bc6a08d55012a102495e881880df2f0419c833711820b74567851f12d236a404a405786ba50a48fa804706722154460851e808f0014047814b15ca029c56792e2807b002c012801d0592004c017836106b6484c11f4033905e2b6c16482231fba0162012c013003a022c0238013001600740178351000a09fc059864b1cf2009414a835d04ce015c6a980ab00de376c08680ac804b02cc73c800b0c96011c009801d005e00141b78057019e00cc80e80251bb60bc411c834b12d100960028057016639e40058105003a47d46cc803d281e3a7c0128162819f0d4413f851f00de354c04b8bf100ea383c00793d901d6376a037c06f0156376c8fa8855007902ae08282f10472264c4cc8e870d261d1c055908c8167011c6238c4b00160414009801d06a209fc0d281e704c22c3405992fd17e2354c06793b50546342c0528039044e086c74e80730d82113447240cf84c2172c0d280470016007401783510032033c4be834b03c9033e13f80bb8ca602ec18980c9869608e205dc94d219a1afc06440b384c2172c0d2804700160414009801d005e0d4413f8249018e1d4c0598019017601944a886bf2c7203260fa9016817708dc4be40b383ce069413f8abd276a0a8c6a98d0b014a00e410d8e9d00e6114c78e405f84aa25f2023c05f03ce0984ad28047064e004c132801c80bf011c1938013003a017c05940578102015c63f8d52816739e4005801312660bc46ed8047064e004c00e91f5015b0b6c13240478026002c00e802f008e39e404f893305e2376c056835d23ea0b6c6cc82cb142902b649982f11bb600741b7931923ea36641658930813f004c00e808b86b6017e9098264808f004c00e81e704c25694023804b86b60992023c1e704c256940d2800b020a004c00e802f06a200144998b0d002a011c6cc805f013e4bf45f8804b0115027ea9b8a1480bf006428f80d6808f0b2c0a18a0f144602a4056906d0ea64322009c00b003a00bc002827f042e0a5c14d8013064e0d6c02f807f011604140408047013e04bc0258d9905962f1443a8809019d027e0408105003a0d443258e79013e0b2c6cc91f51bb60bc474382391326266484687470d0a02ae30c8440813f0c9c10b801d069a21cc4149304808f007416481db069a21d443088310cde0c94023818b24ba0f243b7861702de173c32496f51d9d022e00e8d5305920d3443a8831008e49740b796f51aa901fe00e8e2f05920d3443a8831008e49740b796f51c79017e146823a80af38bc0438d0a80ab) (ReplayFast.packedGroup 6 0x2fc469f4019803e008c00c901d1a7d0066002801f1baa008467e8087001648440aa882915b600946ef81d5023e0f245fb8bfb0046007401c8073293648ac1289691081611744488e01014a53bc5a684831c16006402283d729ca07b2012c005003e37540108cfd010e2ff4011800b2422003c0b9932d272a0b9c1628155105220ac56d8861063a078c70594ef02061c8c2fb8e011bf6281c20c949b1a7d007e011800f000a0094019801f007e4cb49ca947d1fd60c0c05082e716fa53d40fc800f03d600bc0028b7509424c3402080a5054649249274041a6862b3c2818145138e01b4209403f801600cc0ea81e3003e00940118021001e3b3c68794ef1d8a00fc6aa95ab007220a456d946900b61a0c760403f801600cc0ea802303c63b3c631800f03d6025c15195070dbe281a019c025004200140059211001e00cc8738feb04f600fc1788d0f010e318462e800f03d6007400295ab023e209c41483c90ff62b6c0208d550072556ca4d805924561b041fa821b0cc21f7c429404181aa0d9a01fc00f0066439c1628025004200140059211063a2174430881110560eb4ad58fff1a5a2fc467f4033804a008c01080050016484400781eb003a00cc28f8acf05460d9c03e80a5008256ac4158861007e0c72020d21105ce0bc49968d0f1d8a355403c8f51195a3b042ee8ece806700940118021000a002c908800f03d60074150803305ce0bc49968d0f010e56ac08f88290792201c01a95971b36045476483d907ba3b14a778ece806700940118021000a002c90880331a5a45ac00e803f807e0d6c126403f819224ca019c2a1001e002c5f88033063a0b14a01951c80672174430881110560eb47ff8cfe804b008c0108005001648440078013203a0014007800b1a5a009401981e303aa39d471e81730ba2461a019c0051a0e34b40128e6d1aa200e4007800b003a02dc6c780331cea00fc1e683d31cce39841c492b8807f1f8ca108adb058a51a41438e60806700147368d071aa200e4696800f0016181c1ed8b19201e50843f99159058a526ca3480512a3a102c7308acf2389009600781eb0016007400280a529de0a8c73a81e3016e363c0288e6f22b20f74807402380420014005800f003a091c149829506ba09841b08267004a00cc0118013021d008e6969211004602546aa80c703aa0b1418e81fd02b621742c188370d023f4c0da83b51ad100ce9088032804b00140108267048e002c90880250067375469f8cfd007201ca012c0050042099c696836104c20d7414a8293048e002c908800f03d6007401280131a0e38f46a88e6d1326031c67781d5058a565ca108d8f079205ea012c023012a35546b68993018e0754162942108da07f2011c10f00e60bc401c8d0e804300140059211003a0084011824706ba09a412e826104ce00cc04a8081004a00fc1788b09049a01cc7088001027647446cd403f800a48446ef8e0103aa2ff4040815500e620b401b9497026a37ea012d211007e2ff4012403f85e2318c012c073006e2afa011c021001e002c00e817d279e004401182e7265a025401282890079009604082e70032001401282f11d8a56ac414882b100e565c6cd805102f23b242cb89f3062a06f2012c0052422377c70081d5004a1bec2ca80511c0e35f409f82cb23be3722012ce012686173c368815f1ea220ac6fd88830bba382c1ed861d200e3522011c00f02fa4f3c0088021000a002c00e80231a7e2ff4040803d268651f46ef81d5004a07f416282cb1de635f40289153138d009670080050df616540288e071afa04fc16587cd25f5008e007817d0042002c0088023008604ec01294ef007a527c3869682804b0014908934328fa356407f95ab16ea366c6e0882d09420754a4b8dbd1f4a28fa011c17d004a00f46ac8b7d004603fc0288d7e804735645be8e1f02fa1b440028023058a38842098ef30816030a01ed4ef027100965e08bd7181d008e6ac934316fa51f4708841300d1004600290e704f64cc402880111a9e454c0a380d5138e49246d74021800a002c908800f1baa004c019817d279e00946a8802302763834057933d1032219401090e71fd60b1471e81d506390086005933d102e003c002802128be45642ee94ef1cc21e147364023801e05f4005801d000a008a019c01d06ba0d840874025800a003c005801d02fa4f3c02880239b1e340405487550043078c0ea8e751c7a1884a3e401385ce31548df400f8016007401780050026003c6198e2f0592076c0128021004600cc683803d1b1e027c020803f1baa02a497d91bf03ce09845868c290396022c9da80110d8639b409a83d31cc10106002800f005e002c00980250042008c0198d07013a007471782c9186639bc07e83d907aa0f3c7368e611cce50a4a7781cf0dba013c0b5403f813e002c002800f007a00bc00980250042008c0198d07013a0f246198111281e450401a804703de39b41ed8e74807b004c00e803d00960014007802f0016004c0128021004600cc683809d079230cc01f8041237e079c1308b0d1852072c0458da9276a00443618e6d022a04d45254041800a003c005801d1c5e0b244b4803d800a003c017800b0026009401080230066341c04e83c924260b7415a96f5007e46fc01e80d51d8500fe002800f005e002c00980250042008c0198d07013a)))) (q (q (ReplayFast.packedGroup 6 0x271c0f6801112de00d4a6c8733004e1e9c4898f87005a00bc01080150aca213cb928963146e173201ac21703da25bc39989c7005e00d4027899a806b00bc0f6896f0e6600444e380270f4e244c7c3802d0162254483689830aca213c4d585b50005009e016802f03da25bc39989c7049a0d2c1a3804f133616d403586a92cce001401385c322ce0b949cd8034809f094c0f64011805e25bc0f681bf03da271c29e802d005e25bc008899d1d1a013c4c28a3712a65a7c5df89bd0d0a000a027c02f002226740f6896f0f6e478c0eb895504565a7c40e8003139d0046017899d02c200b44b7825b055207b4399893911da3e7403b822912aa046c4e486cb002100b6020802f03da25bc39989c713961d3c0278265005a019c49e402d938e07b44b789cb0e9e013c017826500be018c03282a90e660164016811b00ee24e2016c9c703da14f4016893700cf1a4c5c84065855249fc4aa4063805e267202fc02f009e09944e581ed12de1ccc4e387a712263e1c0f4405d892a5ab49ae404f93961d3c01781ed12de1ccc4e3899d068e0aa493f873b06a20164027895480b307b41a3874f0e660162020c02f12de01044e3404b8c0e0702024c1ed21fe273a020c1ed037e242a017c96f138e07b43db8041005e3d2c024890b069624e2024c6bd03da1ccc49e869306962e44a5a87530e9e27a44c580490006097c2318b38805f271c02591b70082262c0f68539236e417c82e802f1309012e02081ed12de1ccc4e387b70ea63d2c35e87b9124a1f6c89b805d048205944da40438f6e4a2cb534041938e4c940f6896f0e6659ac8508131212224542ac80410086261457789370d264962021c1ed0e6644dc4898f87130e41b44aa4041938e07b4399821704a6427c00083512cae1c6c3898207232204c448a85230ab24244850966b264a07b439987b7130a254c83691ad24b224a44938043009615fc020868b11ba216401189b91376065415390f1137a181c6c9877e80b707b448589c680b31a145c8405792b200a44f1400f8da2003a02ac1171399014e06089cc80a3044c4e6404facee2732026c6d10359012e03389cc802b00544e64047819a273201dc03b1399011604989cc808755844e640418faa273201fc1c5139900f68f989cc8073229c4e6403784b2273201ac601139900ce03889cc80635a4c4e6402fad7e2732016d68f139900a6b0689cc804f23e44e640258c522732011c6c31399008634e89cc80331bfc0c74015800a4062009c6f7030500463508846801f03141af80010eb6063424a85752c962c6c8d184d7170e049c1be400badee0004b82400782c25b12002c027000300bc1a88005003a003c000800b06b6001c0e1945104ca06e414c829b046602240a481510062044408d85350cbe271c0f6801104de1a9428e40118cbe14942a5848b1e15001e005835b06c2000400781eb003a00bc1a880e7000e02741198c7f02fa004401a8265003e5bbca978a5d003208b4105822f0412333c101400780160004073830505fa0d6c1b0800f000e07ac00e802f06a2001413f801304ca06e414c829b214607b401089cf0266032c05e8d9308424e5c38680bf009a1e1c96b801480431d1c010897b12d6253434281a7088225e430383bb0c0500861a389a901224c4c4d389a5077618943014013803a002c1ad801303da006600c8938803f252c57d81ec8027002c0fc800f03d600bc1a8827f05320a6ca92813313a6273c01682052626087a005c001003a00bc005940f00260cdc1c885c703560a348be801986922672009c0010016503c00291f5001e00bc16f8013051a08cc1b7805300ba595c152820c802700040058855005200c400291f5281e003c0f5801d04ca233c3cd835d0546067400c805300262304a77809a80270004002800f0016503c00e82650f360d7400c805323ea07ac42a8029054606744e380131e15006609f803d00f5002e00091f5001e007400281490466002c16f826525fa5472005c005000247d40a5800f029208cc00582a5138e07ac00e802f06a2464c2e391c92dce45f40878a8d0356273c344802b0e560be44e94015934615ec94e84c50e4d004e017836f02620bd42be400b82222dc4604800a800f0984003400b802a5472003c3012659000600f800f003208cc14d828d042e0014005921103d6007401780211a5a000461980131a0e354401c80590fe6202440a959701c6363c25080071cea008c8b68ead28e60e3c547402387e20682003c1e3163249ac73682731cdd00061198217003a56ac41388291056204441b8adb100e2184acb8023004a00045d48cf9016a00cc5ba933d0942001c01b8d0f02e64cb417d8303007e078c69b929d0bee0e4c393403fa11a3a1c18e84df058a563c6984037894207540d9908d0bd60ed41e483c51a5500ce17382f1265a343a000c82915b6209c4088059000200e499e82e7265a0252012ccff2ae23502011d3d916fa3fe40114021801e006411a8233004200940438cc5175209b2012c00f003208cc00280211d3608d4619826d1cd900865f8801f001e00641198299051a085c00580050042004c6838e0d015e3fe485e933c8043008467f93d916fa008e2498d0e804356ac4148adb00b200dc03a401f801e00641198217000a002c9088dd519fa021c0aa882915b601649f380391b92) (ReplayFast.packedGroup 5 0x271c0068011003200f44e7401983da270c49c85630692038200ac1ed0026006400a80230e622722011c1ed176224e200cc0110026003400bc017139d005600881ed0026271c0028021234e1edc00083550afe5c94ab689250a6a1f6c8d589c88027004c4ce8011093e261a009c0010022271c0f6899d23fa4c944aa86bf20da24a449288e10fb646ac4e4920f1272480c3959091139e26c40d880448003271402d80130022271c0f680010692005200bc05523f5005612f81ed130e271449c8355116e1ef44d88925271e1f6c09b4001933a00448fe8955002600448fe801526324cb4a6291f5056627143e289c703da14e43b787b7008a22d4244811b11c247acab292fd06820d4400082130f7a2cb4492857b0fb632e400b8ecb1c0a3b9478980b903a603ec057945e802f0044022820d127227244db8607036d00560098011138e07b43db80151342262c01589e923fa00ec002895920da24943ed801713ca00cc12f8198802f07b48fe895920da24943ed872b056623f44f1920f127a097c90140158022271c3db91ff03da267400a95652352046c1a891e8802b47f43db91ff03da261c4aa8939139e0d64349872b0239004e008849f133a00540cf8013122607ec4aa40158022127c0f680150ec2005c90680d2802b271c00881ed04be0d240cf82b1002a27a449e89590e8e3ecc041966c802b00443e289cf056207b43958747235e00647c9851912aa24e40c48fb30d162722009c9c703da271429c87c504ea249404c401183da1edc4b78733005e01040168011002609bc4d081750f4e53647a5891b12b21f9c51b92c5127a181c49089e300ae188c0244013802200b401781ed12de1ccc4e380270f4e244c7c380150026008c0128003005253644b18747008500a65c989aa804b1edc0f6819329b207ca011c9c712de00bc0168011004e005400981ed0e66008c49a8693004a260c3a98b90804b07b496280290095008e4e3896f005e00b40088027002a004c0f687330f4e244c7c3891b0fce3a342b286bd109e1ee401180030052251c13b89f88047008c00287b703da24cc8ff80db004a00e44c2401383da1ccc3d3891b11c21edc34292570026267c74694d90216255c96286070a25004e0f686850e661e9c48e87dd12263e1c48d88e10ed21594b92970d12ee118c0ff8b9120ce012426c86070b3a1dfc0a98739006a4b144c189330026263a01ac3510f6e07b40ab94d9125e004c4ae401583da25bc3998011138e009c3d3802d0f6e00d474694d9002a495c02c85b5009d01660858a3712ad013e35881ed0d0a244c7c3891b11c21594b92817f06a226141078952802b)) (q (ReplayFast.packedGroup 4 0x3405181ed0006273c39589c70d0a26744e1815d0a2e13744e4898713624e3c15585791271001e0068003138e001c00889c50eca07e48cb8a9d0aea017415a83bd274900464e781ed02d200443a689cb032241144ac853501f100460f6898b132203e429a9044800f07b400189cf0e56271c2848539000e244c8278647001a1d940f68003139e1cac0fc89c7091a297c15a80110d92065c1b291850766115a008c00d0006273c4e381ed0a721cac0b49045030e257a001c00100061eb44e9400f81462672001c0030ebe271c0f68685001a47e45d984d904be27143038656801b00044e940038002003c4e940018006004c00889c703da00341a489390002261ca9289c9003604a2000c1ed002600341a48003002224e400089c7210a24a449288e110d21f6c00a825b136246ac99a95c3139100562a591e3011a23a44aa400d8002003424a801114ba000c00981ed130e03dc072811b04e100364e381ed0026000c34288d50d62004400689c3177a1cc44aa96bb139100364e38013000600444e186b103da1a142b194b5139e070c49c801903a204b44c340038026000400889c703da003400a8017130e000c4e7893913861cac34988ed06922ef44aa86b703be272a00bc011001a01444c3401594ba261a006c013001a004400b80150026) (q (ReplayFast.packedGroup 2 0x34051896f03da06fc00e40018002001c001800500a626ba002c327000e000c0028001138e07b400e801f0042469c0308031138214f400496bb006e22fc4fe860722c9002600e801f00420014004896706de00fc12590c106f1001e0078003000a07b402389f10039000e0038003009a00348548351000e) (ReplayFast.packedGroup 0 0x5800d00020d8c06240018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33596 : (runProg 6 (evenMask 217) (s33596,get4 s33596 0) p33596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6231 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6447 := (m.poolC false [18, 63] [60] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h79 h92 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4081 u15 15) u42 42) u79 79) u106 106)
  have u66 := (R (R (R (R Z4082 u15 15) u42 42) u79 79) u106 106)
  have u3 := (R (R (R (R Z4083 u15 15) u42 42) u79 79) u106 106)
  have u67 := (R (R (R (R Z4084 u15 15) u42 42) u79 79) u106 106)
  have u39 := (R (R (R (R (R Z5002 u15 15) u42 42) u79 79) u103 103) u106 106)
  have good : Claims4 f s33596 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1043 53),(R (R Z5049 u15 15) u79 79),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1905 117),Z6246,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2662,(R (R Z7282 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u4 Z339 4),Z3633,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1186,(R (R Z5317 u42 42) u106 106),Z1186,Z1186⟩,⟨(R Z2077 u103 103),(R Z6514 u92 92),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2753,(R (R Z7511 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z560 4),Z3841,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1384,Z5564,Z1384,Z1384⟩,⟨(R Z2291 u106 106),(R Z6782 u92 92),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z2921 57),(R (R (R Z7704 u64 64) u92 92) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z877,(R (R Z4951 u15 15) u79 79),Z877,Z877⟩,⟨(R u1 Z1663 1),Z5845,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2453 u79 79) u103 103),Z7068,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3443,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,Z5086,Z1090,Z1090⟩,⟨Z1947,Z6326,Z1947,Z1947⟩,⟨Z2693,(R (R Z7391 u64 64) u128 128),Z2693,Z2693⟩⟩,⟨⟨(R u68 Z377 68),Z3690,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1228 96),(R (R Z5377 u42 42) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2189,(R (R Z6598 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u117 Z2785 117),(R (R Z7563 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z3880,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1418,Z5693,Z1418,Z1418⟩,⟨Z2321,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2321,Z2321⟩,⟨(R u121 Z2942 121),(R (R (R Z7740 u64 64) u94 94) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z915 u66 66),(R (R Z4971 u15 15) u79 79),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1739,Z6018,Z1739,Z1739⟩,⟨Z2482,(R Z7119 u92 92),Z2482,Z2482⟩,Z3177⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3530,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1126 u94 94),(R (R Z5152 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1971,Z6382,Z1971,Z1971⟩,⟨Z2714,(R (R Z7433 u64 64) u128 128),Z2714,Z2714⟩⟩,⟨⟨(R u65 Z430 65),Z3756,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R (R Z5421 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6654,Z2225,Z2225⟩,⟨(R u53 (R u39 Z2822 39) 53),(R (R Z7611 u64 64) u128 128),(R u53 (R u39 Z2822 39) 53),(R u53 (R u39 Z2822 39) 53)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4915 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1498 u94 94),(R (R Z5765 u42 42) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2371 u14 14) u42 42),(R (R Z6931 u64 64) u128 128),(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,⟨(R u121 Z2981 121),(R (R Z7790 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z958,(R (R Z5001 u15 15) u79 79),Z958,Z958⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z6100 u64 64) u128 128),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7162 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3237⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3583,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1160,Z5207,Z1160,Z1160⟩,⟨(R u39 Z2033 39),(R (R Z6447 u64 64) u128 128),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u53 Z2736 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z517 u3 3),Z3799,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1338 u92 92),Z5506,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2252,(R (R Z6708 u64 64) u128 128),Z2252,Z2252⟩,⟨Z2895,(R (R Z7677 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z4933 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1584 96),(R (R Z5786 u42 42) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u39 Z2406 39),(R Z6998 u94 94),(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨(R u121 Z3029 121),(R (R Z7831 u64 64) u128 128),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5029 u15 15) u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1851 68),Z6178,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2607,(R (R Z7237 u64 64) u128 128),Z2607,Z2607⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1059 117),(R (R Z5054 u15 15) u79 79),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1919 u103 103),Z6284,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2667,(R (R Z7291 u64 64) u128 128),Z2667,Z2667⟩⟩,⟨⟨(R u4 Z346 4),Z3642,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),Z5333,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2081 u103 103),(R (R (R Z6529 u64 64) u92 92) u128 128),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2757 53),(R Z7520 u92 92),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3860,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1389 u92 92),Z5586,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,Z6803,Z2295,Z2295⟩,⟨(R u57 Z2929 57),(R (R (R Z7717 u64 64) u92 92) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z888 u2 2),(R (R Z4957 u15 15) u79 79),(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u65 Z1689 65),Z5966,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2458,Z7076,Z2458,Z2458⟩,(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3470,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1098,(R (R Z5105 u42 42) u106 106),Z1098,Z1098⟩,⟨Z1952,Z6340,Z1952,Z1952⟩,⟨Z2697,(R Z7400 u92 92),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),Z3725,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),Z5391,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,Z6614,Z2198,Z2198⟩,⟨(R u117 Z2789 117),Z7576,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z631 78),Z3884,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1450,Z5698,Z1450,Z1450⟩,⟨Z2336,Z6867,Z2336,Z2336⟩,⟨Z2946,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z926,(R (R Z4975 u15 15) u79 79),Z926,Z926⟩,⟨(R (R Z1760 u66 66) u106 106),(R (R Z6028 u64 64) u128 128),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨Z2489,(R Z7126 u92 92),Z2489,Z2489⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3538,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1132,(R (R Z5156 u42 42) u106 106),Z1132,Z1132⟩,⟨Z1975,(R (R Z6398 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2718,(R Z7438 u92 92),Z2718,Z2718⟩⟩,⟨⟨(R (R Z461 u2 2) u14 14),Z3762,(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1299,Z5430,Z1299,Z1299⟩,⟨Z2233,Z6666,Z2233,Z2233⟩,⟨(R u117 Z2843 117),(R (R Z7626 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4919 u15 15) u79 79),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1509,(R (R Z5770 u42 42) u106 106),Z1509,Z1509⟩,⟨Z2382,(R Z6936 u94 94),Z2382,Z2382⟩,⟨(R u57 Z3001 57),Z7797,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z967 u67 67),(R (R (R (R Z5015 u15 15) u42 42) u79 79) u106 106),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1818,Z6122,Z1818,Z1818⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7187 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u78 Z269 78),Z3591,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1164,(R (R Z5248 u42 42) u106 106),Z1164,Z1164⟩,⟨Z2044,Z6466,Z2044,Z2044⟩,⟨(R u117 Z2740 117),Z7476,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z535,Z3806,Z535,Z535⟩,⟨Z1343,Z5526,Z1343,Z1343⟩,⟨(R Z2266 u42 42),(R Z6721 u94 94),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z2904,(R (R Z7686 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z4937 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1592,Z5795,Z1592,Z1592⟩,⟨Z2413,(R (R Z7021 u64 64) u128 128),Z2413,Z2413⟩,⟨(R u121 Z3039 121),(R (R Z7839 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z5033 u15 15) u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1859 68),Z6206,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2611,(R Z7243 u92 92),Z2611,Z2611⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3422,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1067 117),(R (R Z5063 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1929,Z6294,Z1929,Z1929⟩,⟨Z2677,(R (R Z7331 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R u4 Z353 4),Z3671,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1213 96),(R (R Z5353 u42 42) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u57 Z2100 57),(R Z6538 u94 94),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2761 53),(R Z7527 u94 94),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3868,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1393,(R (R Z5666 u42 42) u106 106),Z1393,Z1393⟩,⟨Z2300,(R Z6819 u94 94),Z2300,Z2300⟩,⟨(R u121 Z2933 121),(R (R (R Z7726 u64 64) u92 92) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z899,(R (R Z4961 u15 15) u79 79),Z899,Z899⟩,⟨(R u65 Z1700 65),Z5982,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2465,(R Z7084 u92 92),Z2465,Z2465⟩,(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3491,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1108,Z5114,Z1108,Z1108⟩,⟨Z1961,(R (R Z6347 u64 64) u128 128),Z1961,Z1961⟩,⟨Z2703,(R Z7412 u92 92),Z2703,Z2703⟩⟩,⟨⟨(R u1 Z405 1),Z3730,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1265 121),Z5403,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2216,Z6630,Z2216,Z2216⟩,⟨(R u53 Z2808 53),(R (R (R Z7587 u64 64) u92 92) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4905 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1472,(R (R Z5755 u42 42) u106 106),Z1472,Z1472⟩,⟨Z2346,(R (R Z6877 u64 64) u128 128),Z2346,Z2346⟩,⟨(R u57 Z2951 57),(R (R (R Z7762 u64 64) u94 94) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z940 u3 3),(R (R (R (R Z4992 u15 15) u42 42) u79 79) u106 106),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z1764 u66 66) u106 106),Z6046,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨Z2498,(R Z7132 u94 94),Z2498,Z2498⟩,(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3547,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1141,Z5179,Z1141,Z1141⟩,⟨(R u39 Z1984 39),Z6418,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u53 Z2725 53),(R (R (R Z7443 u64 64) u92 92) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z467 78),Z3778,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1310,(R (R Z5465 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2238,Z6678,Z2238,Z2238⟩,⟨Z2859,(R Z7641 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4923 u15 15) u79 79),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1553,(R (R Z5775 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u78 Z2389 78),(R (R Z6945 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨(R u57 Z3011 57),(R (R Z7814 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z973 4),(R (R (R (R Z5019 u15 15) u42 42) u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1828 4),Z6146,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2576,Z7197,Z2576,Z2576⟩,Z3317⟩⟩,⟨⟨⟨(R u39 Z291 39),Z3596,(R u39 Z291 39),(R u39 Z291 39)⟩,⟨Z1175,(R (R Z5269 u42 42) u106 106),Z1175,Z1175⟩,⟨Z2056,Z6484,Z2056,Z2056⟩,⟨(R u117 Z2744 117),(R (R Z7485 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z3827,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1349,(R (R Z5544 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2274,Z6726,Z2274,Z2274⟩,⟨(R Z2909 u128 128),(R (R Z7691 u92 92) u94 94),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4943 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1640 96),Z5816,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2430,(R (R Z7033 u64 64) u128 128),Z2430,Z2430⟩,⟨Z3072,(R (R Z7847 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R Z1018 u92 92),(R (R Z5037 u15 15) u79 79),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u68 Z1864 68),Z6222,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2635,(R Z7253 u94 94),Z2635,Z2635⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3428,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1081,(R (R Z5078 u42 42) u106 106),Z1081,Z1081⟩,⟨Z1937,(R Z6310 u94 94),Z1937,Z1937⟩,⟨Z2683,(R Z7359 u94 94),Z2683,Z2683⟩⟩,⟨⟨(R u68 Z367 68),Z3680,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1222 96),(R (R Z5373 u42 42) u106 106),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 Z2125 121),(R Z6554 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2781 117),(R (R Z7551 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z595 u92 92),Z3876,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1409,(R (R Z5671 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2313,(R (R (R Z6838 u64 64) u92 92) u128 128),Z2313,Z2313⟩,⟨(R u121 Z2937 121),(R (R (R Z7732 u64 64) u92 92) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z908,(R (R Z4965 u15 15) u79 79),Z908,Z908⟩,⟨(R (R Z1734 u2 2) u42 42),Z6002,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨(R Z2475 u64 64),(R (R Z7094 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3501,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1121,(R (R Z5148 u42 42) u106 106),Z1121,Z1121⟩,⟨Z1965,(R Z6362 u94 94),Z1965,Z1965⟩,⟨Z2707,Z7420,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z422 65),Z3737,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1274 121),Z5408,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2221,Z6644,Z2221,Z2221⟩,⟨(R u53 (R u39 Z2818 39) 53),Z7599,(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R u78 Z682 78),(R (R (R (R Z4911 u15 15) u42 42) u79 79) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1487,(R (R Z5761 u42 42) u106 106),Z1487,Z1487⟩,⟨Z2351,Z6886,Z2351,Z2351⟩,⟨(R u121 Z2974 121),(R (R (R Z7768 u64 64) u94 94) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z950,(R (R Z4996 u15 15) u79 79),Z950,Z950⟩,⟨(R Z1789 u3 3),Z6078,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R Z2504 u128 128),Z7140,(R Z2504 u128 128),(R Z2504 u128 128)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3575,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨Z1155,Z5194,Z1155,Z1155⟩,⟨(R u39 Z2001 39),Z6440,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u53 Z2729 53),Z7462,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z493,Z3786,Z493,Z493⟩,⟨Z1334,Z5478,Z1334,Z1334⟩,⟨Z2242,Z6694,Z2242,Z2242⟩,⟨Z2882,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z4929 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨Z1571,(R (R Z5780 u42 42) u106 106),Z1571,Z1571⟩,⟨Z2401,Z6976,Z2401,Z2401⟩,⟨(R u57 Z3015 57),Z7823,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5025 u15 15) u79 79),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z6162,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2599,(R Z7205 u94 94),Z2599,Z2599⟩,Z3325⟩⟩,⟨⟨⟨(R (R Z330 u67 67) u103 103),Z3603,(R (R Z330 u67 67) u103 103),(R (R Z330 u67 67) u103 103)⟩,⟨Z1179,(R (R Z5273 u42 42) u106 106),Z1179,Z1179⟩,⟨Z2071,(R (R Z6494 u92 92) u94 94),Z2071,Z2071⟩,⟨(R u117 Z2749 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3833,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1367,(R (R Z5549 u42 42) u106 106),Z1367,Z1367⟩,⟨Z2285,(R (R Z6747 u64 64) u128 128),Z2285,Z2285⟩,⟨(R u57 Z2916 57),(R (R Z7695 u92 92) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4947 u15 15) u79 79),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5837,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z7042 u92 92),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨(R Z3077 u64 64),(R (R Z7852 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u53 Z1036 53),(R (R Z5044 u15 15) u79 79),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 (R u39 Z1885 39) 53),(R (R Z6230 u64 64) u128 128),(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2649,(R (R Z7264 u64 64) u128 128),Z2649,Z2649⟩,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3390,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),(R (R Z5051 u15 15) u79 79),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1907 117),(R Z6254 u94 94),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2663,(R (R Z7286 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u4 Z340 4),Z3635,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1192,Z5322,Z1192,Z1192⟩,⟨(R Z2078 u103 103),(R Z6518 u92 92),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2754 53),(R (R Z7512 u92 92) u94 94),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3854,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1385,Z5570,Z1385,Z1385⟩,⟨(R Z2292 u106 106),Z6787,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z2922 57),(R (R (R Z7711 u64 64) u92 92) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z882,(R (R Z4952 u15 15) u79 79),Z882,Z882⟩,⟨(R u1 Z1666 1),Z5954,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,(R Z7071 u92 92),Z2454,Z2454⟩,(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3445,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1093,Z5087,Z1093,Z1093⟩,⟨Z1948,Z6330,Z1948,Z1948⟩,⟨Z2694,(R (R Z7394 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R u68 Z378 68),Z3692,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1231,(R (R Z5378 u42 42) u106 106),Z1231,Z1231⟩,⟨Z2191,(R (R Z6600 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u117 Z2786 117),(R (R Z7565 u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z3881,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1419 u32 32),Z5694,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2323,(R (R Z6855 u64 64) u128 128),Z2323,Z2323⟩,⟨(R u121 Z2943 121),(R Z7745 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z916 u66 66),(R (R Z4972 u15 15) u79 79),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1741,Z6020,Z1741,Z1741⟩,⟨Z2484,(R Z7122 u92 92),Z2484,Z2484⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3531,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1127 u94 94),(R (R Z5153 u42 42) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1972,Z6386,Z1972,Z1972⟩,⟨Z2715,(R (R Z7434 u92 92) u94 94),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z431 65),Z3758,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1282,Z5423,Z1282,Z1282⟩,⟨Z2226,Z6658,Z2226,Z2226⟩,⟨(R u117 Z2833 117),Z7620,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4916 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1499,(R (R Z5766 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2376,Z6933,Z2376,Z2376⟩,⟨(R Z2998 u106 106),(R (R Z7793 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z961,(R (R (R (R Z5012 u15 15) u42 42) u79 79) u106 106),Z961,Z961⟩,⟨(R Z1815 u67 67),Z6102,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z7169 u64 64) u128 128),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3256⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3585,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1161,Z5220,Z1161,Z1161⟩,⟨(R u39 Z2038 39),(R (R Z6448 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u117 Z2737 117),Z7468,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),Z3801,(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R Z1339 u94 94),Z5507,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2259,(R (R Z6710 u64 64) u128 128),Z2259,Z2259⟩,⟨Z2897,(R (R Z7681 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4934 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1586 96),(R (R Z5788 u42 42) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2407,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2407,Z2407⟩,⟨(R u121 Z3036 121),(R (R Z7832 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5030 u15 15) u79 79),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1853 68),Z6186,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2608,(R (R Z7238 u92 92) u94 94),Z2608,Z2608⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1062 117),(R (R Z5055 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z6286,Z1924,Z1924⟩,⟨Z2668,(R (R Z7292 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u4 Z347 4),Z3644,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),Z5334,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2082,(R (R (R Z6530 u64 64) u92 92) u128 128),Z2082,Z2082⟩,⟨(R u53 Z2758 53),(R (R (R Z7521 u64 64) u92 92) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z569,Z3861,Z569,Z569⟩,⟨(R Z1390 u92 92),(R (R Z5663 u42 42) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2296,(R (R Z6805 u64 64) u128 128),Z2296,Z2296⟩,⟨(R u121 Z2930 121),(R Z7720 u92 92),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z890 u2 2),(R (R Z4958 u15 15) u79 79),(R Z890 u2 2),(R Z890 u2 2)⟩,⟨(R u65 Z1692 65),Z5970,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z7077,Z2459,Z2459⟩,Z3105⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3471,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,Z5108,Z1101,Z1101⟩,⟨Z1954,Z6342,Z1954,Z1954⟩,⟨Z2698,(R Z7401 u94 94),Z2698,Z2698⟩⟩,⟨⟨(R u1 Z392 1),Z3726,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),Z5393,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2207,Z6622,Z2207,Z2207⟩,⟨Z2805,(R (R Z7577 u64 64) u128 128),Z2805,Z2805⟩⟩,⟨⟨(R u78 Z632 78),Z3885,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1455,Z5699,Z1455,Z1455⟩,⟨Z2342,(R (R Z6868 u64 64) u128 128),Z2342,Z2342⟩,⟨(R u57 Z2947 57),(R Z7756 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z928,(R (R Z4976 u15 15) u79 79),Z928,Z928⟩,⟨(R Z1761 u66 66),Z6030,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2491,(R (R (R Z7127 u64 64) u92 92) u128 128),Z2491,Z2491⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3539,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1134,Z5166,Z1134,Z1134⟩,⟨Z1976,(R (R Z6399 u64 64) u128 128),Z1976,Z1976⟩,⟨(R u53 Z2721 53),(R Z7439 u92 92),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),Z3763,(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨Z1300,(R (R Z5444 u42 42) u106 106),Z1300,Z1300⟩,⟨Z2234,(R (R Z6670 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u117 Z2845 117),Z7627,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4920 u15 15) u79 79),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1518,(R (R Z5771 u42 42) u106 106),Z1518,Z1518⟩,⟨(R u78 Z2383 78),Z6940,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u57 Z3002 57),Z7801,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z968 u67 67),(R (R (R (R Z5016 u15 15) u42 42) u79 79) u106 106),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨(R u4 Z1822 4),(R Z6126 u92 92),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7191 u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3593,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1165,Z5252,Z1165,Z1165⟩,⟨Z2046,Z6470,Z2046,Z2046⟩,⟨(R u117 Z2741 117),Z7477,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z3809,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1346,Z5528,Z1346,Z1346⟩,⟨Z2267,Z6723,Z2267,Z2267⟩,⟨(R Z2906 u128 128),(R (R Z7687 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4938 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1594,Z5800,Z1594,Z1594⟩,⟨(R u39 Z2415 39),Z7023,(R u39 Z2415 39),(R u39 Z2415 39)⟩,⟨(R u121 Z3040 121),(R (R Z7841 u64 64) u128 128),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z5034 u15 15) u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1860 68),Z6210,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,(R Z7245 u92 92),Z2613,Z2613⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1069 117),Z5073,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1931,Z6298,Z1931,Z1931⟩,⟨Z2678,(R (R Z7342 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z361 68),Z3672,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1216 96),Z5356,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2102 57),(R Z6542 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2762 53),(R Z7528 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3873,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1398,(R (R Z5667 u42 42) u106 106),Z1398,Z1398⟩,⟨Z2302,Z6826,Z2302,Z2302⟩,⟨(R u121 Z2934 121),(R Z7727 u92 92),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z901,(R (R Z4962 u15 15) u79 79),Z901,Z901⟩,⟨(R u65 Z1703 65),(R Z5986 u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2467,Z7086,Z2467,Z2467⟩,(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3493,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1114,(R (R Z5128 u42 42) u106 106),Z1114,Z1114⟩,⟨Z1962,(R (R Z6348 u64 64) u128 128),Z1962,Z1962⟩,⟨Z2704,Z7415,Z2704,Z2704⟩⟩,⟨⟨(R u65 Z415 65),Z3732,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1268 121),Z5404,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z6634,Z2217,Z2217⟩,⟨(R u53 (R u39 Z2809 39) 53),(R Z7592 u94 94),(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4906 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1473,(R (R Z5757 u42 42) u106 106),Z1473,Z1473⟩,⟨Z2347,(R (R Z6880 u64 64) u128 128),Z2347,Z2347⟩,⟨(R u57 Z2953 57),(R (R (R Z7765 u64 64) u94 94) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z941 u3 3),(R (R Z4993 u15 15) u79 79),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R Z2501 u128 128),(R Z7133 u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨⟨Z225,Z3548,Z225,Z225⟩,⟨Z1143,Z5183,Z1143,Z1143⟩,⟨(R u39 Z1986 39),Z6426,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u53 Z2726 53),(R Z7446 u94 94),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u78 Z472 78),Z3780,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1312,(R (R Z5469 u42 42) u106 106),Z1312,Z1312⟩,⟨Z2239,Z6682,Z2239,Z2239⟩,⟨Z2878,(R (R (R Z7642 u64 64) u92 92) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z758,(R (R Z4925 u15 15) u79 79),Z758,Z758⟩,⟨Z1564,(R (R Z5776 u42 42) u106 106),Z1564,Z1564⟩,⟨(R u78 Z2390 78),(R (R Z6958 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u57 Z3012 57),Z7819,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z976 4),(R (R (R (R Z5020 u15 15) u42 42) u79 79) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z6150,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2581,Z7199,Z2581,Z2581⟩,Z3319⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z3599,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨Z1176,(R (R Z5270 u42 42) u106 106),Z1176,Z1176⟩,⟨Z2067,Z6486,Z2067,Z2067⟩,⟨(R u117 Z2745 117),(R (R Z7487 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z3828,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1358,(R (R Z5545 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2275,Z6727,Z2275,Z2275⟩,⟨(R Z2910 u128 128),(R (R Z7692 u92 92) u94 94),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4944 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z5817,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨Z2433,(R (R Z7035 u64 64) u128 128),Z2433,Z2433⟩,⟨(R Z3073 u64 64),(R (R Z7848 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z1023,(R (R Z5039 u15 15) u79 79),Z1023,Z1023⟩,⟨Z1871,Z6224,Z1871,Z1871⟩,⟨Z2639,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2639,Z2639⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3430,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1084,Z5081,Z1084,Z1084⟩,⟨Z1939,Z6314,Z1939,Z1939⟩,⟨Z2684,(R (R (R Z7361 u64 64) u94 94) u128 128),Z2684,Z2684⟩⟩,⟨⟨(R u68 Z371 68),Z3683,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 Z1223 96),(R (R Z5374 u42 42) u106 106),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u121 Z2126 121),(R Z6562 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2782 117),Z7554,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z599,Z3877,Z599,Z599⟩,⟨Z1410,Z5675,Z1410,Z1410⟩,⟨Z2316,(R Z6839 u94 94),Z2316,Z2316⟩,⟨(R u121 Z2938 121),(R Z7733 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z911 u66 66),(R (R Z4967 u15 15) u79 79),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1735 u2 2),Z6006,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨(R Z2477 u64 64),(R (R Z7106 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3503,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1123 u94 94),(R (R Z5149 u42 42) u106 106),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1966,Z6370,Z1966,Z1966⟩,⟨Z2709,Z7421,Z2709,Z2709⟩⟩,⟨⟨(R u65 Z424 65),Z3738,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z5409,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2222,Z6646,Z2222,Z2222⟩,⟨(R u53 Z2819 53),Z7600,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4912 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1495 u94 94),(R (R Z5762 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2356,(R (R Z6900 u64 64) u128 128),Z2356,Z2356⟩,⟨(R u121 Z2976 121),(R (R Z7775 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z952,(R (R Z4997 u15 15) u79 79),Z952,Z952⟩,⟨Z1799,Z6082,Z1799,Z1799⟩,⟨(R Z2505 u128 128),(R (R Z7144 u64 64) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3577,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1156,(R (R Z5198 u42 42) u106 106),Z1156,Z1156⟩,⟨Z2030,Z6442,Z2030,Z2030⟩,⟨(R u53 Z2731 53),Z7463,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z509,Z3787,Z509,Z509⟩,⟨(R (R Z1335 u92 92) u94 94),Z5492,(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,⟨Z2247,(R (R Z6698 u64 64) u128 128),Z2247,Z2247⟩,⟨(R Z2883 u64 64),(R (R Z7659 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z4930 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1580 96),(R (R Z5781 u42 42) u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2402,(R (R Z6981 u64 64) u128 128),Z2402,Z2402⟩,⟨(R u121 Z3026 121),(R (R Z7826 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5026 u15 15) u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1837 4),(R (R Z6166 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2601,(R (R Z7214 u64 64) u128 128),Z2601,Z2601⟩,Z3331⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),Z3613,(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨Z1180,(R (R Z5274 u42 42) u106 106),Z1180,Z1180⟩,⟨Z2072,(R Z6498 u92 92),Z2072,Z2072⟩,⟨(R u117 Z2750 117),(R Z7501 u92 92),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3835,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1378,(R (R Z5550 u42 42) u106 106),Z1378,Z1378⟩,⟨Z2287,Z6759,Z2287,Z2287⟩,⟨(R u57 Z2917 57),(R (R (R (R Z7696 u64 64) u92 92) u94 94) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4948 u15 15) u79 79),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z5838,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨(R Z2450 u79 79),(R Z7043 u94 94),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3086⟩,⟨⟨(R u53 Z1038 53),(R (R Z5045 u15 15) u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),(R (R Z6231 u64 64) u128 128),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2658,(R (R Z7271 u64 64) u128 128),Z2658,Z2658⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3412,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1056 117),(R (R Z5052 u15 15) u79 79),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z6270,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2665,Z7287,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z341 4),Z3637,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1195,Z5326,Z1195,Z1195⟩,⟨(R Z2079 u103 103),(R Z6524 u92 92),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2755 53),(R Z7513 u92 92),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3858,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1386,Z5573,Z1386,Z1386⟩,⟨Z2293,Z6790,Z2293,Z2293⟩,⟨(R u57 Z2926 57),(R Z7713 u92 92),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z885 u2 2),(R (R Z4954 u15 15) u79 79),(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u1 Z1668 1),Z5958,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2455,(R Z7072 u94 94),Z2455,Z2455⟩,(R Z3102 u92 92)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3446,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1094,(R (R Z5092 u42 42) u106 106),Z1094,Z1094⟩,⟨Z1950,Z6334,Z1950,Z1950⟩,⟨Z2695,(R (R Z7396 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R u68 Z379 68),Z3696,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1235,(R (R Z5379 u42 42) u106 106),Z1235,Z1235⟩,⟨Z2194,Z6602,Z2194,Z2194⟩,⟨(R u117 Z2787 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z3882,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R Z1420 u32 32),Z5695,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2325,(R (R Z6862 u64 64) u128 128),Z2325,Z2325⟩,⟨(R u121 Z2944 121),(R (R (R Z7747 u64 64) u94 94) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z917,(R (R Z4973 u15 15) u79 79),Z917,Z917⟩,⟨Z1744,Z6022,Z1744,Z1744⟩,⟨Z2485,(R Z7123 u92 92),Z2485,Z2485⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3534,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1128 u94 94),(R (R Z5154 u42 42) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1973,Z6394,Z1973,Z1973⟩,⟨Z2716,(R Z7436 u92 92),Z2716,Z2716⟩⟩,⟨⟨Z436,Z3759,Z436,Z436⟩,⟨Z1288,Z5428,Z1288,Z1288⟩,⟨Z2228,Z6662,Z2228,Z2228⟩,⟨(R u117 Z2834 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4917 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1505,(R (R Z5768 u42 42) u106 106),Z1505,Z1505⟩,⟨Z2377,Z6934,Z2377,Z2377⟩,⟨Z2999,(R (R Z7795 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R Z964 u67 67),(R (R (R (R Z5013 u15 15) u42 42) u79 79) u106 106),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨(R (R Z1816 u67 67) u103 103),Z6110,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7171 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3257⟩⟩,⟨⟨⟨Z264,Z3586,Z264,Z264⟩,⟨Z1162,Z5221,Z1162,Z1162⟩,⟨(R u39 Z2040 39),(R Z6450 u92 92),(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R u117 Z2738 117),Z7472,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z523,Z3803,Z523,Z523⟩,⟨(R (R Z1340 u92 92) u94 94),Z5508,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2261,Z6716,Z2261,Z2261⟩,⟨Z2898,Z7682,Z2898,Z2898⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z4935 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1588 96),Z5789,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u39 Z2409 39),(R (R Z7008 u64 64) u128 128),(R u39 Z2409 39),(R u39 Z2409 39)⟩,⟨(R u121 Z3037 121),(R (R Z7836 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z5031 u15 15) u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),(R Z6190 u92 92),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2609,(R Z7241 u92 92),Z2609,Z2609⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3418,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R u117 Z1064 117),(R (R Z5056 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1926,(R (R Z6290 u64 64) u128 128),Z1926,Z1926⟩,⟨Z2671,(R (R Z7306 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u4 Z351 4),Z3647,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1210 96),Z5336,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2083,(R (R (R Z6531 u64 64) u92 92) u128 128),Z2083,Z2083⟩,⟨(R u53 Z2759 53),(R Z7522 u94 94),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3862,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1391 u92 92),(R (R Z5664 u42 42) u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2297,Z6813,Z2297,Z2297⟩,⟨(R u121 Z2931 121),(R (R (R Z7722 u64 64) u92 92) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z895,(R (R Z4959 u15 15) u79 79),Z895,Z895⟩,⟨(R u65 Z1694 65),Z5974,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z7079,Z2461,Z2461⟩,(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3472,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1103,Z5111,Z1103,Z1103⟩,⟨Z1955,(R (R Z6345 u64 64) u128 128),Z1955,Z1955⟩,⟨Z2699,Z7408,Z2699,Z2699⟩⟩,⟨⟨(R u1 Z395 1),Z3727,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1250 57),Z5399,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2210,(R (R Z6626 u64 64) u128 128),Z2210,Z2210⟩,⟨Z2806,(R Z7582 u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u78 Z633 78),Z3886,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1469,(R (R Z5753 u42 42) u106 106),Z1469,Z1469⟩,⟨Z2344,(R (R Z6873 u64 64) u128 128),Z2344,Z2344⟩,⟨(R u57 Z2948 57),(R (R (R Z7758 u64 64) u94 94) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z935,(R (R Z4977 u15 15) u79 79),Z935,Z935⟩,⟨(R (R Z1762 u66 66) u106 106),Z6034,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨Z2493,(R Z7128 u94 94),Z2493,Z2493⟩,(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3540,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1135,Z5168,Z1135,Z1135⟩,⟨(R u39 Z1981 39),Z6402,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u53 Z2722 53),(R Z7441 u92 92),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z464 u2 2) u42 42),Z3775,(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨Z1302,Z5448,Z1302,Z1302⟩,⟨Z2236,(R (R Z6672 u64 64) u128 128),Z2236,Z2236⟩,⟨(R u117 Z2847 117),(R (R Z7631 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4921 u15 15) u79 79),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5772 u42 42) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u78 Z2384 78),Z6941,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u57 Z3003 57),Z7806,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z969 u67 67),(R (R (R (R Z5017 u15 15) u42 42) u79 79) u106 106),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u4 Z1825 4),(R Z6130 u94 94),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7194,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3594,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1169,Z5254,Z1169,Z1169⟩,⟨Z2047,Z6474,Z2047,Z2047⟩,⟨(R u117 Z2742 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z3823,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1347,(R (R Z5542 u42 42) u106 106),Z1347,Z1347⟩,⟨(R Z2268 u42 42),Z6724,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z2907 u128 128),(R (R Z7688 u92 92) u94 94),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4940 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1597,Z5801,Z1597,Z1597⟩,⟨(R u39 Z2418 39),(R (R Z7026 u64 64) u128 128),(R u39 Z2418 39),(R u39 Z2418 39)⟩,⟨(R u121 Z3041 121),(R (R Z7842 u64 64) u128 128),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z5035 u15 15) u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1862 68),Z6214,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2623,(R (R (R Z7247 u64 64) u92 92) u128 128),Z2623,Z2623⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1070,Z5074,Z1070,Z1070⟩,⟨Z1933,Z6302,Z1933,Z1933⟩,⟨Z2679,(R (R (R Z7352 u64 64) u92 92) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u68 Z365 68),Z3675,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1217 96),Z5357,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u121 Z2121 121),(R Z6546 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2763 53),(R (R (R Z7530 u64 64) u94 94) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3874,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1403,(R (R Z5668 u42 42) u106 106),Z1403,Z1403⟩,⟨Z2304,(R (R Z6828 u64 64) u128 128),Z2304,Z2304⟩,⟨(R u121 Z2935 121),(R (R (R Z7729 u64 64) u92 92) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z903,(R (R Z4963 u15 15) u79 79),Z903,Z903⟩,⟨Z1706,(R Z5990 u94 94),Z1706,Z1706⟩,⟨Z2469,Z7089,Z2469,Z2469⟩,(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3495,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1115,Z5130,Z1115,Z1115⟩,⟨Z1963,Z6350,Z1963,Z1963⟩,⟨Z2705,Z7417,Z2705,Z2705⟩⟩,⟨⟨(R u65 Z418 65),Z3733,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),Z5405,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z6638,Z2219,Z2219⟩,⟨(R u53 Z2810 53),(R Z7594 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4907 u15 15) u79 79),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1484,(R (R Z5758 u42 42) u106 106),Z1484,Z1484⟩,⟨Z2348,(R (R Z6882 u64 64) u128 128),Z2348,Z2348⟩,⟨(R u57 Z2955 57),(R Z7766 u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z4994 u15 15) u79 79),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1773,(R Z6062 u94 94),Z1773,Z1773⟩,⟨Z2502,(R Z7134 u94 94),Z2502,Z2502⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z228,Z3550,Z228,Z228⟩,⟨Z1146,Z5190,Z1146,Z1146⟩,⟨(R u39 Z1995 39),Z6430,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u53 Z2727 53),(R (R (R Z7452 u64 64) u94 94) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3783,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1313,(R (R Z5470 u42 42) u106 106),Z1313,Z1313⟩,⟨Z2240,(R (R Z6686 u64 64) u128 128),Z2240,Z2240⟩,⟨(R Z2880 u64 64),(R Z7648 u94 94),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R (R Z4927 u15 15) u42 42) u79 79) u106 106),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z1566,(R (R Z5777 u42 42) u106 106),Z1566,Z1566⟩,⟨(R u78 Z2394 78),(R (R Z6970 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨(R u57 Z3013 57),Z7821,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5021 u15 15) u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z6154,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2582,(R (R Z7201 u64 64) u128 128),Z2582,Z2582⟩,Z3321⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3601,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1177,(R (R Z5271 u42 42) u106 106),Z1177,Z1177⟩,⟨Z2068,(R (R Z6490 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u117 Z2747 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z546,Z3829,Z546,Z546⟩,⟨Z1363,(R (R Z5547 u42 42) u106 106),Z1363,Z1363⟩,⟨Z2276,(R (R Z6730 u64 64) u128 128),Z2276,Z2276⟩,⟨(R Z2911 u128 128),(R (R Z7693 u92 92) u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4945 u15 15) u79 79),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z5821,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,⟨Z2439,(R (R Z7036 u64 64) u128 128),Z2439,Z2439⟩,⟨(R Z3074 u64 64),(R (R Z7850 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z5040 u15 15) u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6226,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨Z2645,Z7259,Z2645,Z2645⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3432,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,Z5082,Z1087,Z1087⟩,⟨Z1942,Z6318,Z1942,Z1942⟩,⟨Z2689,(R (R Z7369 u64 64) u128 128),Z2689,Z2689⟩⟩,⟨⟨(R u68 Z372 68),Z3684,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1224,(R (R Z5375 u42 42) u106 106),Z1224,Z1224⟩,⟨(R u121 Z2128 121),(R (R (R Z6566 u64 64) u94 94) u128 128),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2783 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z618,Z3878,Z618,Z618⟩,⟨(R Z1415 u32 32),Z5676,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2318,(R Z6844 u94 94),Z2318,Z2318⟩,⟨(R u121 Z2940 121),(R Z7735 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z913 u66 66),(R (R (R (R Z4969 u15 15) u42 42) u79 79) u106 106),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R (R Z1736 u2 2) u42 42),Z6010,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨(R Z2478 u64 64),(R (R Z7117 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3505,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1124 u94 94),(R (R Z5150 u42 42) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1968,Z6374,Z1968,Z1968⟩,⟨Z2710,(R (R Z7422 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R u65 Z427 65),Z3739,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),Z5412,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2223,(R (R Z6650 u64 64) u128 128),Z2223,Z2223⟩,⟨(R u53 (R u39 Z2820 39) 53),(R (R Z7604 u64 64) u128 128),(R u53 (R u39 Z2820 39) 53),(R u53 (R u39 Z2820 39) 53)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4913 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1496 u94 94),(R (R Z5763 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2362,Z6902,Z2362,Z2362⟩,⟨(R u121 Z2977 121),(R (R Z7781 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z954,(R (R Z4999 u15 15) u79 79),Z954,Z954⟩,⟨Z1805,Z6086,Z1805,Z1805⟩,⟨(R Z2506 u128 128),(R (R Z7151 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R Z251 u2 2),Z3581,(R Z251 u2 2),(R Z251 u2 2)⟩,⟨Z1157,Z5201,Z1157,Z1157⟩,⟨(R u39 Z2031 39),(R (R Z6445 u64 64) u128 128),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u53 Z2732 53),Z7465,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z3789,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5496,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2248,(R (R Z6700 u64 64) u128 128),Z2248,Z2248⟩,⟨Z2891,(R (R Z7666 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z4931 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1581 96),(R (R Z5783 u42 42) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u39 Z2403 39),(R (R (R Z6991 u64 64) u92 92) u128 128),(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨(R u121 Z3027 121),Z7827,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5027 u15 15) u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1838 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2602,Z7221,Z2602,Z2602⟩,Z3337⟩⟩,⟨⟨⟨Z334,Z3620,Z334,Z334⟩,⟨Z1181,(R (R Z5275 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2073,(R Z6502 u92 92),Z2073,Z2073⟩,⟨(R u117 Z2751 117),Z7509,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3837,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1379,Z5560,Z1379,Z1379⟩,⟨(R Z2289 u106 106),(R (R Z6763 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2918 57),(R Z7699 u92 92),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z859,(R (R Z4949 u15 15) u79 79),Z859,Z859⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z5839,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7052 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3092⟩,⟨⟨(R u53 Z1039 53),(R (R Z5046 u15 15) u79 79),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1891 53),(R (R Z6232 u64 64) u128 128),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2660,(R (R Z7277 u64 64) u128 128),Z2660,Z2660⟩,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1058 117),(R (R Z5053 u15 15) u79 79),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z6274,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2666,(R (R Z7289 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u4 Z345 4),Z3641,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1203 u32 32),(R (R Z5330 u42 42) u106 106),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2080 u103 103),(R Z6526 u92 92),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2756 53),(R Z7516 u92 92),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3859,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1388 u92 92),Z5584,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2294 u106 106),(R (R Z6792 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z2927 57),(R Z7715 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z887 u2 2),(R (R (R (R Z4956 u15 15) u42 42) u79 79) u106 106),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u1 Z1677 1),Z5962,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2456,Z7075,Z2456,Z2456⟩,(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3469,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1096,Z5094,Z1096,Z1096⟩,⟨Z1951,Z6338,Z1951,Z1951⟩,⟨Z2696,(R (R Z7397 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨Z387,Z3719,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R Z5380 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6606,Z2196,Z2196⟩,⟨(R u117 Z2788 117),(R Z7567 u92 92),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z3883,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1447,Z5696,Z1447,Z1447⟩,⟨Z2334,Z6864,Z2334,Z2334⟩,⟨(R u121 Z2945 121),(R Z7748 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z924,(R (R Z4974 u15 15) u79 79),Z924,Z924⟩,⟨Z1750,(R (R Z6026 u64 64) u128 128),Z1750,Z1750⟩,⟨Z2487,(R Z7125 u92 92),Z2487,Z2487⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3536,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,(R (R Z5155 u42 42) u106 106),Z1129,Z1129⟩,⟨Z1974,(R (R Z6397 u64 64) u128 128),Z1974,Z1974⟩,⟨Z2717,(R Z7437 u92 92),Z2717,Z2717⟩⟩,⟨⟨Z440,Z3761,Z440,Z440⟩,⟨Z1289,Z5429,Z1289,Z1289⟩,⟨Z2230,Z6664,Z2230,Z2230⟩,⟨(R u117 Z2836 117),Z7625,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4918 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1507,(R (R Z5769 u42 42) u106 106),Z1507,Z1507⟩,⟨(R u78 Z2378 78),(R Z6935 u92 92),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u57 Z3000 57),(R (R Z7796 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z966 u67 67),(R (R (R (R Z5014 u15 15) u42 42) u79 79) u106 106),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6114,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7172 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u78 Z268 78),Z3589,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1163,(R (R Z5225 u42 42) u106 106),Z1163,Z1163⟩,⟨Z2042,(R Z6454 u94 94),Z2042,Z2042⟩,⟨(R u117 Z2739 117),(R (R Z7473 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z529,Z3805,Z529,Z529⟩,⟨Z1341,(R (R Z5522 u42 42) u106 106),Z1341,Z1341⟩,⟨(R Z2264 u42 42),Z6718,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z2901,(R (R Z7684 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u78 Z799 78),(R (R Z4936 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1590,Z5794,Z1590,Z1590⟩,⟨(R u39 Z2412 39),Z7018,(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R u121 Z3038 121),Z7837,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5032 u15 15) u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),(R Z6194 u94 94),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2610,(R Z7242 u92 92),Z2610,Z2610⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1065 117),Z5057,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1928,(R (R Z6292 u64 64) u128 128),Z1928,Z1928⟩,⟨Z2674,(R (R Z7319 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u4 Z352 4),Z3651,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1212,Z5339,Z1212,Z1212⟩,⟨(R u57 Z2095 57),(R (R (R Z6532 u64 64) u92 92) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2760 53),(R Z7525 u94 94),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3866,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1392 u92 92),(R (R Z5665 u42 42) u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2299,(R (R Z6817 u64 64) u128 128),Z2299,Z2299⟩,⟨(R u121 Z2932 121),(R Z7724 u92 92),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z897,(R (R Z4960 u15 15) u79 79),Z897,Z897⟩,⟨(R u65 Z1698 65),Z5978,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,(R (R Z7081 u64 64) u128 128),Z2463,Z2463⟩,(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3489,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1105,Z5112,Z1105,Z1105⟩,⟨Z1957,(R (R Z6346 u64 64) u128 128),Z1957,Z1957⟩,⟨Z2701,(R (R Z7410 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u1 Z398 1),Z3729,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1251 57),Z5401,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2212,(R (R Z6628 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u53 Z2807 53),(R Z7586 u92 92),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4904 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1470,(R (R Z5754 u42 42) u106 106),Z1470,Z1470⟩,⟨Z2345,Z6876,Z2345,Z2345⟩,⟨(R u57 Z2950 57),(R Z7759 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z4978 u15 15) u79 79),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6042,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨Z2495,(R Z7131 u94 94),Z2495,Z2495⟩,(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3543,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1137,Z5176,Z1137,Z1137⟩,⟨(R u39 Z1982 39),(R Z6406 u92 92),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u53 Z2724 53),(R Z7442 u92 92),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),Z3776,(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨Z1305,Z5450,Z1305,Z1305⟩,⟨Z2237,Z6674,Z2237,Z2237⟩,⟨(R Z2857 u103 103),(R (R Z7632 u64 64) u128 128),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4922 u15 15) u79 79),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5774 u42 42) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2388,Z6943,Z2388,Z2388⟩,⟨(R u57 Z3010 57),(R (R Z7807 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z970,(R (R (R (R Z5018 u15 15) u42 42) u79 79) u106 106),Z970,Z970⟩,⟨(R u4 Z1827 4),Z6142,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2560,Z7196,Z2560,Z2560⟩,Z3263⟩⟩,⟨⟨⟨Z281,Z3595,Z281,Z281⟩,⟨Z1172,(R (R Z5268 u42 42) u106 106),Z1172,Z1172⟩,⟨Z2050,Z6478,Z2050,Z2050⟩,⟨(R u117 Z2743 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z543 u67 67),Z3826,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1348,(R (R Z5543 u42 42) u106 106),Z1348,Z1348⟩,⟨Z2273,Z6725,Z2273,Z2273⟩,⟨Z2908,(R (R Z7690 u92 92) u94 94),Z2908,Z2908⟩⟩,⟨⟨Z811,(R (R (R (R Z4942 u15 15) u42 42) u79 79) u106 106),Z811,Z811⟩,⟨(R Z1605 u79 79),Z5807,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2428,Z7031,Z2428,Z2428⟩,⟨Z3052,(R (R Z7845 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z1015 68),(R (R Z5036 u15 15) u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1863 68),Z6218,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2634,(R Z7252 u94 94),Z2634,Z2634⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5076,Z1076,Z1076⟩,⟨Z1935,(R Z6306 u92 92),Z1935,Z1935⟩,⟨Z2680,(R Z7358 u94 94),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z366 68),Z3677,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 Z1219 96),Z5359,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2123 121),(R Z6550 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2780 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z590 68),Z3875,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1404,(R (R Z5670 u42 42) u106 106),Z1404,Z1404⟩,⟨Z2308,(R Z6834 u92 92),Z2308,Z2308⟩,⟨(R u121 Z2936 121),(R (R (R Z7731 u64 64) u92 92) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z905,(R (R Z4964 u15 15) u79 79),Z905,Z905⟩,⟨Z1712,Z5994,Z1712,Z1712⟩,⟨Z2472,Z7093,Z2472,Z2472⟩,(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨⟨Z175,Z3498,Z175,Z175⟩,⟨Z1118,Z5136,Z1118,Z1118⟩,⟨Z1964,(R Z6358 u92 92),Z1964,Z1964⟩,⟨Z2706,Z7418,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z421 65),Z3735,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),Z5406,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2220,Z6642,Z2220,Z2220⟩,⟨(R u53 Z2817 53),(R (R (R Z7596 u64 64) u94 94) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4909 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1485,(R (R Z5759 u42 42) u106 106),Z1485,Z1485⟩,⟨Z2350,(R (R Z6883 u64 64) u128 128),Z2350,Z2350⟩,⟨(R u121 Z2973 121),(R (R (R Z7767 u64 64) u94 94) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z948,(R (R Z4995 u15 15) u79 79),Z948,Z948⟩,⟨(R u39 Z1782 39),Z6074,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R Z2503 u128 128),(R (R (R Z7136 u64 64) u94 94) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3211⟩⟩,⟨⟨⟨Z244,Z3566,Z244,Z244⟩,⟨Z1151,Z5192,Z1151,Z1151⟩,⟨(R u39 Z1998 39),Z6434,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u53 Z2728 53),Z7461,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z3784,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨Z1322,(R (R Z5471 u42 42) u106 106),Z1322,Z1322⟩,⟨Z2241,Z6690,Z2241,Z2241⟩,⟨(R Z2881 u64 64),(R Z7649 u94 94),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z4928 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1568,(R (R Z5779 u42 42) u106 106),Z1568,Z1568⟩,⟨(R Z2395 u106 106),(R Z6972 u94 94),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u57 Z3014 57),(R (R Z7822 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5022 u15 15) u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z6160,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2585,(R Z7204 u92 92),Z2585,Z2585⟩,Z3323⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z3602,(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨Z1178,(R (R Z5272 u42 42) u106 106),Z1178,Z1178⟩,⟨Z2070,(R (R Z6492 u64 64) u128 128),Z2070,Z2070⟩,⟨(R u117 Z2748 117),Z7496,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3830,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,(R (R Z5548 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2278,(R Z6738 u94 94),Z2278,Z2278⟩,⟨(R u57 Z2914 57),(R (R Z7694 u92 92) u94 94),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4946 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z5822,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,⟨(R Z2448 u103 103),Z7038,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨(R Z3075 u64 64),(R (R Z7851 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z5041 u15 15) u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R (R Z6229 u64 64) u128 128),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2646,Z7260,Z2646,Z2646⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3441,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,Z5084,Z1088,Z1088⟩,⟨Z1945,Z6322,Z1945,Z1945⟩,⟨Z2691,(R (R Z7387 u64 64) u128 128),Z2691,Z2691⟩⟩,⟨⟨(R u68 Z373 68),Z3686,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1226 96),(R (R Z5376 u42 42) u106 106),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2131 u106 106),(R (R (R Z6568 u64 64) u94 94) u128 128),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2784 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,⟨(R Z1417 u32 32),Z5680,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨Z2319,(R Z6845 u94 94),Z2319,Z2319⟩,⟨(R u121 Z2941 121),(R Z7739 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z914 u66 66),(R (R Z4970 u15 15) u79 79),(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R (R Z1738 u2 2) u42 42),Z6014,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨Z2481,(R (R Z7118 u92 92) u94 94),Z2481,Z2481⟩,Z3175⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3506,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1125,(R (R Z5151 u42 42) u106 106),Z1125,Z1125⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨Z2713,Z7428,Z2713,Z2713⟩⟩,⟨⟨(R u65 Z428 65),Z3746,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),Z5417,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,(R (R Z6652 u64 64) u128 128),Z2224,Z2224⟩,⟨(R u53 Z2821 53),Z7607,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4914 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1497 u94 94),(R (R Z5764 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z6916 u64 64) u128 128),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 Z2979 121),(R (R Z7786 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z956,(R (R Z5000 u15 15) u79 79),Z956,Z956⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z6098 u64 64) u128 128),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7157 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3582,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨Z1158,Z5204,Z1158,Z1158⟩,⟨(R u39 Z2032 39),(R (R Z6446 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u53 Z2735 53),Z7466,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),Z3795,(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5500,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2250,(R (R Z6706 u64 64) u128 128),Z2250,Z2250⟩,⟨Z2892,(R (R Z7672 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4932 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1583 96),(R (R Z5784 u42 42) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2404,(R Z6995 u94 94),Z2404,Z2404⟩,⟨(R u121 Z3028 121),(R (R Z7829 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z5028 u15 15) u79 79),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1848 68),Z6174,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2606,(R (R Z7226 u64 64) u128 128),Z2606,Z2606⟩,Z3339⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3632,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1182,Z5296,Z1182,Z1182⟩,⟨Z2076,(R Z6510 u92 92),Z2076,Z2076⟩,⟨(R u117 Z2752 117),Z7510,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3839,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1381,Z5562,Z1381,Z1381⟩,⟨(R Z2290 u106 106),(R (R Z6778 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2920 57),(R Z7700 u92 92),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z864,(R (R Z4950 u15 15) u79 79),Z864,Z864⟩,⟨Z1659,Z5843,Z1659,Z1659⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z7067 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u53 Z1041 53),(R (R Z5047 u15 15) u79 79),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1903 117),Z6234,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2661,Z7280,Z2661,Z2661⟩,Z3386⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33596 ok33596)
