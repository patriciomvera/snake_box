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
private def s29391 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3178841) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 131953073193006) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085556937) (lf 137999715631140) (lf 123709085556937) (lf 123709085556937)) (lf 2056363)) (node (node (lf 3288473613) (lf 3473791) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 136903762043081) (lf 15235481688) (lf 136903762043081) (lf 136903762043081)) (lf 811059)) (node (node (lf 14563877013) (lf 138550948364346) (lf 14563877013) (lf 14563877013)) (node (lf 69823216705591) (lf 131956697071716) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 8560289130689348747284) (lf 140202833862871) (lf 140202833862871)) (lf 1007707)) (node (node (lf 99517413499043) (lf 9371765739143089799212) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 1022399588314824718) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 120957419880486) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3277079))) (node (node (node (lf 335897) (lf 3375457) (lf 335897) (lf 335897)) (node (lf 26941189316623) (lf 9372026949020989390894) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 1044959919260631078) (lf 6107586579) (lf 6107586579)) (lf 16175177933)) (node (node (lf 1204243) (lf 138550008840236) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 131953878499386) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 90169349013516) (lf 52232909905947) (lf 52232909905947)) (lf 8389599349)) (node (node (lf 120409073868947) (lf 1966192) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564833) (lf 9298140915524447191126) (lf 1564833) (lf 1564833)) (node (lf 53332555800609) (lf 120956346138646) (lf 53332555800609) (lf 53332555800609)) (lf 139105000063196)) (node (node (lf 10847144912193109426215) (lf 119858310889516) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 13758980291) (lf 1022421578950361108) (lf 13758980291) (lf 13758980291)) (node (lf 62129454227529) (lf 972881979022753852) (lf 62129454227529) (lf 62129454227529)) (lf 3162407))) (node (node (node (lf 11476770955) (lf 3441003) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 123157382692916) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 124807857881148) (lf 119311441748167) (lf 119311441748167)) (lf 1040495)) (node (node (lf 1243022086067363858) (lf 100067638165556) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 1499305) (lf 123158993305676) (lf 1499305) (lf 1499305)) (node (lf 9224371956382669815962) (lf 7674566188674247294990) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8121147479)) (node (node (lf 120957017735308) (lf 139652607492186) (lf 120957017735308) (lf 120957017735308)) (node (lf 1459221259681833026) (lf 8855473106447699329120) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 123709622460577) (lf 855771894291857440) (lf 123709622460577) (lf 123709622460577)) (lf 3195139)) (node (node (lf 3288670245) (lf 9372026947921477763116) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082885) (lf 1022439171270885398) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835899593) (lf 122058542137406) (lf 136904835899593) (lf 136904835899593)) (lf 3440955))) (node (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 16174686381) (lf 9150620987438333214772) (lf 16174686381) (lf 16174686381)) (node (lf 9076798002144061571222) (lf 15235317828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 132507057660081)) (node (node (lf 963870386017198226) (lf 123157516910646) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665754) (lf 123159664394326) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 120955809267726) (lf 16980386013) (lf 16980386013)) (lf 16577650871)) (node (node (lf 15100813457) (lf 139654889193596) (lf 15100813457) (lf 15100813457)) (node (lf 126457260597442) (lf 1022401787203895308) (lf 126457260597442) (lf 126457260597442)) (node (lf 57731139018789) (lf 7674593222366639472676) (lf 57731139018789) (lf 57731139018789)) (lf 3260685)) (node (node (lf 3154468899) (lf 7527109347266800336942) (lf 3154468899) (lf 3154468899)) (node (lf 5436399631) (lf 1022413883174158368) (lf 5436399631) (lf 5436399631)) (node (lf 909355) (lf 8191345275000580702288) (lf 909355) (lf 909355)) (lf 3293511)))) (node (node (node (node (lf 548883) (lf 3293529) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 9298140893534214635566) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 1022435873675477028) (lf 132505178579089) (lf 132505178579089)) (lf 7584194661)) (node (node (lf 5436219409) (lf 98967589650476) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 9371972910223507357750) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570696) (lf 15235514460) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 2007267)) (node (node (lf 1269787) (lf 119860458373196) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 131956831289446) (lf 12819325111) (lf 12819325111)) (node (lf 1144037465621479638) (lf 7969714098252183502870) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2056411)) (node (node (lf 810742502202319010) (lf 8412553061706957799468) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14564270277) (lf 124804099702798) (lf 14564270277) (lf 14564270277)) (node (lf 135805189808295) (lf 104465416306736) (lf 135805189808295) (lf 135805189808295)) (lf 3195163))) (node (node (node (lf 1646737) (lf 3514795) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 8855256909476329340980) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698569923) (lf 1022425978875985968) (lf 14698569923) (lf 14698569923)) (lf 15906676909)) (node (node (lf 5570256915) (lf 102266258800686) (lf 5570256915) (lf 5570256915)) (node (lf 11437512784544503578646) (lf 8855419042361449857082) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357895706) (lf 9395732492) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8389566517)) (node (node (lf 10805797005) (lf 123159664394326) (lf 10805797005) (lf 10805797005)) (node (lf 1597507) (lf 8855473100950141190230) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517664) (lf 96767358402586) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 14093884496544902529086)) (node (node (lf 127005338427555) (lf 131952938975276) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698504331) (lf 1022438071625023508) (lf 14698504331) (lf 14698504331)) (node (lf 108807751488355205487591464) (lf 13153894460) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440941))) (node (node (node (lf 13624270987) (lf 3408241) (lf 13624270987) (lf 13624270987)) (node (lf 62125695672337) (lf 138550545711156) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610110881943) (lf 124809468690492) (lf 122610110881943) (lf 122610110881943)) (lf 17114734831)) (node (node (lf 12147925139) (lf 119858847760436) (lf 12147925139) (lf 12147925139)) (node (lf 16711606425) (lf 138552156323916) (lf 16711606425) (lf 16711606425)) (node (lf 68725718605901) (lf 7674593210272011567118) (lf 68725718605901) (lf 68725718605901)) (lf 8523800631)) (node (node (lf 158331889188880) (lf 139653010145376) (lf 158331889188880) (lf 158331889188880)) (node (lf 112163609419970) (lf 9371981942711529554020) (lf 112163609419970) (lf 112163609419970)) (node (lf 1013431976714698912) (lf 108862389141536) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3416479)) (node (node (lf 11879653543) (lf 6862999539014284247086) (lf 11879653543) (lf 11879653543)) (node (lf 114912724033677) (lf 1022407285701640218) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579048063144) (lf 8560226106682844512324) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309885))) (node (node (node (lf 918828891648401546) (lf 3219847) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1466419) (lf 9372062981116543303732) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1022438074980466758) (lf 1777753) (lf 1777753)) (lf 8892402629997261095088)) (node (node (lf 2214797335) (lf 136351656640566) (lf 2214797335) (lf 2214797335)) (node (lf 1126004372998078618) (lf 125358956118106) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332690034775) (lf 7674521155976508391444) (lf 53332690034775) (lf 53332690034775)) (lf 1693419988264583272)) (node (node (lf 11476967587) (lf 8043564137036567134252) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1022413881831981068) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 104464611000356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211535)) (node (node (lf 11745468587) (lf 112161863598126) (lf 11745468587) (lf 11745468587)) (node (lf 12322920488879407054862) (lf 1022425977802244128) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 109412288176133264657432618) (lf 8191345279398627213400) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490125)))) (node (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907620) (lf 8855464071760653877294) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229187940496) (lf 15235055652) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 8389501029)) (node (node (lf 14026940559) (lf 1409068) (lf 14026940559) (lf 14026940559)) (node (lf 11363716796102272647188) (lf 112162668904506) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9150593986187843141784) (lf 15571116136) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2023651)) (node (node (lf 1270064574753816586) (lf 136353133035596) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 17114325175) (lf 136355548954736) (lf 17114325175) (lf 17114325175)) (node (lf 1843297) (lf 7674593214670058078230) (lf 1843297) (lf 1843297)) (lf 14020088513050675347548)) (node (node (lf 1026919682631073957) (lf 112161729380396) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15638143177) (lf 1022438071222370318) (lf 15638143177) (lf 15638143177)) (node (lf 9076843046387410583718) (lf 8191291214212866113584) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211553))) (node (node (node (lf 109962438312080) (lf 3457381) (lf 109962438312080) (lf 109962438312080)) (node (lf 131403519221903) (lf 8264979113515059462196) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106587207) (lf 1022439173015715888) (lf 48934106587207) (lf 48934106587207)) (lf 1957999)) (node (node (lf 14161191059) (lf 119858445107246) (lf 14161191059) (lf 14161191059)) (node (lf 12819292311) (lf 8855464078357723643962) (lf 12819292311) (lf 12819292311)) (node (lf 122610379350171) (lf 114358605185036) (lf 122610379350171) (lf 122610379350171)) (lf 16712114357)) (node (node (lf 14832328845) (lf 138552827412566) (lf 14832328845) (lf 14832328845)) (node (lf 13624713411) (lf 9371954915616207143002) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212113) (lf 127553684439066) (lf 123710025212113) (lf 123710025212113)) (lf 140204310257855)) (node (node (lf 1035923583082487970) (lf 8412697176895033917484) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 51132727140421) (lf 1022405086409916438) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608659625) (lf 13959299132) (lf 128108608659625) (lf 128108608659625)) (lf 3309873))) (node (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 9298167918430513791028) (lf 11879702701) (lf 11879702701)) (node (lf 122609976631495) (lf 2056252) (lf 122609976631495) (lf 122609976631495)) (lf 17114718383)) (node (node (lf 1252030384833749010) (lf 136351522422836) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 16711590057) (lf 8855446073854818779212) (lf 16711590057) (lf 16711590057)) (node (lf 123709890977997) (lf 96766553096206) (lf 123709890977997) (lf 123709890977997)) (lf 17114800375)) (node (node (lf 1297089471455625232) (lf 139653278580836) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 125358017413317) (lf 9372026979807314968678) (lf 125358017413317) (lf 125358017413317)) (node (lf 843875) (lf 114359947362336) (lf 843875) (lf 843875)) (lf 3211529)) (node (node (lf 1384613) (lf 8855247898978539700270) (lf 1384613) (lf 1384613)) (node (lf 130305886822541) (lf 1022421579353014298) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052578913616040) (lf 114362497499206) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3547567))) (node (node (node (lf 11678122127) (lf 3441021) (lf 11678122127) (lf 11678122127)) (node (lf 3691405347) (lf 8264979114614571089974) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769369) (lf 1022435876628267088) (lf 66526963769369) (lf 66526963769369)) (lf 974965)) (node (node (lf 5972959257) (lf 1523770) (lf 5972959257) (lf 5972959257)) (node (lf 33539064504365) (lf 138553095848026) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825498701911) (lf 96766955749396) (lf 69825498701911) (lf 69825498701911)) (lf 16712130777)) (node (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022431474018287628) (lf 7047028807) (lf 7047028807)) (node (lf 134705543946405) (lf 122056797306916) (lf 134705543946405) (lf 134705543946405)) (lf 3178773)) (node (node (lf 11745452195) (lf 8855355985369596788782) (lf 11745452195) (lf 11745452195)) (node (lf 6510223437) (lf 1022439171941974048) (lf 6510223437) (lf 6510223437)) (node (lf 1941707) (lf 127557845188696) (lf 1941707) (lf 1941707)) (lf 3457359)))) (node (node (node (node (lf 106663500726410) (lf 3195229) (lf 106663500726410) (lf 106663500726410)) (node (lf 1062946280693858444) (lf 8855473078959908634670) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8855446076609772716176) (lf 1022424878693253158) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8389500973)) (node (node (lf 11879587985) (lf 125355869110316) (lf 11879587985) (lf 11879587985)) (node (lf 12148056213) (lf 117660227125306) (lf 12148056213) (lf 12148056213)) (node (lf 52233044189211) (lf 82472767504396) (lf 52233044189211) (lf 52233044189211)) (lf 1859763)) (node (node (lf 14698111123) (lf 1785946) (lf 14698111123) (lf 14698111123)) (node (lf 140200551866543) (lf 139654620758136) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 7674701301061115166742) (lf 53332690018385) (lf 53332690018385)) (lf 114852565098911132447113276)) (node (node (lf 56628540203047) (lf 9150503889449974857772) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 1022407285298987028) (lf 6107537483) (lf 6107537483)) (node (lf 66527500755045) (lf 120958090969136) (lf 66527500755045) (lf 66527500755045)) (lf 3195173))) (node (node (node (lf 1812062219) (lf 3457383) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 112162266251316) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 11812167728) (lf 48934106488855) (lf 48934106488855)) (lf 7584210991)) (node (node (lf 12013756563) (lf 131953073193006) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 9372062984415078187066) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675210) (lf 127552744914956) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1135043461982748852)) (node (node (lf 14832279693) (lf 126458467762266) (lf 14832279693) (lf 14832279693)) (node (lf 8338874188302428700867) (lf 8486529217773582450784) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025113761) (lf 91270202834976) (lf 123710025113761) (lf 123710025113761)) (lf 1148555360443547838)) (node (node (lf 1384489) (lf 9371954890327439704108) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 1022425977131155478) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 15570108476) (lf 136904835915977) (lf 136904835915977)) (lf 3424567))) (node (node (node (lf 1207006484530044938) (lf 3539315) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 16174686383) (lf 9150611980239078457396) (lf 16174686383) (lf 16174686383)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (lf 13577312605488510992432)) (node (node (lf 118209782161559) (lf 112162400469046) (lf 118209782161559) (lf 118209782161559)) (node (lf 1531963) (lf 9298185946023162839116) (lf 1531963) (lf 1531963)) (node (lf 14832853197) (lf 104463134605326) (lf 14832853197) (lf 14832853197)) (lf 17114783959)) (node (node (lf 1319057) (lf 138554572243056) (lf 1319057) (lf 1319057)) (node (lf 118210990497987) (lf 9372081032898448162936) (lf 118210990497987) (lf 118210990497987)) (node (lf 1892579) (lf 8191345248612301635616) (lf 1892579) (lf 1892579)) (lf 3326217)) (node (node (lf 1908905) (lf 100067235512366) (lf 1908905) (lf 1908905)) (node (lf 8707854109071898132620) (lf 1044959918455324698) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 893003) (lf 127556637229126) (lf 893003) (lf 893003)) (lf 3260741))) (node (node (node (lf 2214731791) (lf 3359103) (lf 2214731791) (lf 2214731791)) (node (lf 12148170915) (lf 8412634131997808754742) (lf 12148170915) (lf 12148170915)) (node (lf 12691900407449987383320) (lf 15235416144) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 974947)) (node (node (lf 1253527) (lf 125356808634426) (lf 1253527) (lf 1253527)) (node (lf 1423171021246464044) (lf 136354475212896) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 8523604059) (lf 8191291198819703324692) (lf 8523604059) (lf 8523604059)) (lf 1121531563521933528)) (node (node (lf 55528894341157) (lf 6863008545114027376684) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1044959917515800588) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 104464745218086) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326229)) (node (node (lf 12550758539) (lf 119858445107246) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192781) (lf 16845635616) (lf 62128917192781) (lf 62128917192781)) (lf 1958091) (lf 3342673))))) (node (node (node (node (node (lf 286731) (lf 3211609) (lf 286731) (lf 286731)) (node (lf 33538393350157) (lf 138550143057966) (lf 33538393350157) (lf 33538393350157)) (node (lf 132505178579145) (lf 1022424878559035428) (lf 132505178579145) (lf 132505178579145)) (lf 1663147)) (node (node (lf 5435957261) (lf 3506559) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043033) (lf 16846094424) (lf 136903762043033) (lf 136903762043033)) (lf 111830139851395718072385586)) (node (node (lf 1319065) (lf 139650460008506) (lf 1319065) (lf 1319065)) (node (lf 69823216705583) (lf 136354743648356) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202699612375) (lf 122055723565076) (lf 140202699612375) (lf 140202699612375)) (lf 1007675)) (node (node (lf 125906229436579) (lf 7527109346167288709164) (lf 125906229436579) (lf 125906229436579)) (node (lf 14564270279) (lf 1022405085873045518) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 122056931524646) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326231))) (node (node (node (lf 1188989886728962064) (lf 3408225) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 34637904994319) (lf 9372080992216517935150) (lf 34637904994319) (lf 34637904994319)) (node (lf 14698602707) (lf 15235072038) (lf 14698602707) (lf 14698602707)) (lf 16175177901)) (node (node (lf 1543675923) (lf 139649520484396) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 136351925076026) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 7674638245168773726220) (lf 50033349713947) (lf 50033349713947)) (lf 8121131109)) (node (node (lf 120409073868939) (lf 2031736) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819243169) (lf 9371927891819419615318) (lf 12819243169) (lf 12819243169)) (node (lf 53332555735073) (lf 122055857782806) (lf 53332555735073) (lf 53332555735073)) (lf 1139548161054703836)) (node (node (lf 127005338443943) (lf 123156845821996) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698520779) (lf 1022425976996937748) (lf 14698520779) (lf 14698520779)) (node (lf 62129454227497) (lf 1044939574134423612) (lf 62129454227497) (lf 62129454227497)) (lf 3227943))) (node (node (node (lf 13624254603) (lf 3457387) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (node (lf 119311441748119) (lf 124808529051708) (lf 119311441748119) (lf 119311441748119)) (lf 8523735087)) (node (node (lf 151734215417874) (lf 102266661453876) (lf 151734215417874) (lf 151734215417874)) (node (lf 1499289) (lf 125358016593996) (lf 1499289) (lf 1499289)) (node (lf 1810525) (lf 7969714093854136991758) (lf 1810525) (lf 1810525)) (lf 8121147447)) (node (node (lf 120956615032972) (lf 125359358771296) (lf 120956615032972) (lf 120956615032972)) (node (lf 1459221259950293061) (lf 9371981940512506298464) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 1013431976714764496) (lf 936836688792485920) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227907)) (node (node (lf 7046766629) (lf 9372062976718496792620) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301387) (lf 1044959918186889238) (lf 121510062301387) (lf 121510062301387)) (node (lf 136905372803273) (lf 127556100358206) (lf 136905372803273) (lf 136905372803273)) (lf 3473723))) (node (node (node (lf 11611021453) (lf 3449251) (lf 11611021453) (lf 11611021453)) (node (lf 16174686377) (lf 9371981916323250487348) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 16845930564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 132506789224625)) (node (node (lf 117659959230615) (lf 125356540198966) (lf 117659959230615) (lf 117659959230615)) (node (lf 94905178115550791936065562) (lf 125358687682646) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980353229) (lf 122055320911886) (lf 16980353229) (lf 16980353229)) (lf 9372063017957162926262)) (node (node (lf 1335331) (lf 6641611587432091074604) (lf 1335331) (lf 1335331)) (node (lf 1035945575462789314) (lf 1022405085738827788) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 64328745918533) (lf 96768029491236) (lf 64328745918533) (lf 64328745918533)) (lf 3293453)) (node (node (lf 3959808043) (lf 102266258800686) (lf 3959808043) (lf 3959808043)) (node (lf 6376005647) (lf 124805307662368) (lf 6376005647) (lf 6376005647)) (node (lf 811083) (lf 120960238452816) (lf 811083) (lf 811083)) (lf 3342663)))) (node (node (node (node (lf 1161964990027153418) (lf 3342681) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 97318390243469) (lf 9298167915131978907694) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353737) (lf 1022438072698765348) (lf 132506252353737) (lf 132506252353737)) (lf 8389533805)) (node (node (lf 9731956877) (lf 100067101294636) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 9371981917422762115126) (lf 33538661720085) (lf 33538661720085)) (node (lf 1008925627905540248) (lf 16846127196) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 2007251)) (node (node (lf 50031738707987) (lf 123158993305676) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819325103) (lf 136354877866086) (lf 12819325103) (lf 12819325103)) (node (lf 139653010940122) (lf 87970996813846) (lf 139653010940122) (lf 139653010940122)) (lf 2056379)) (node (node (lf 1026915284316102818) (lf 8855274919476792344620) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 15638012101) (lf 1022425976594284558) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394310) (lf 107763951239216) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3244315))) (node (node (node (lf 1384601) (lf 3375461) (lf 1384601) (lf 1384601)) (node (lf 97318524510351) (lf 9297978767246163886132) (lf 97318524510351) (lf 97318524510351)) (node (lf 14698569875) (lf 1022431476434206768) (lf 14698569875) (lf 14698569875)) (lf 16980484301)) (node (node (lf 10134659219) (lf 112161863598126) (lf 10134659219) (lf 10134659219)) (node (lf 12282388647) (lf 9298140900131284402234) (lf 12282388647) (lf 12282388647)) (node (lf 104576584825607806998102042) (lf 104463000387596) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 7852564533)) (node (node (lf 14832378011) (lf 125358687682646) (lf 14832378011) (lf 14832378011)) (node (lf 4765294659) (lf 9372062999808240975958) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600452128) (lf 10335256602) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 14093884496544902398014)) (node (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1022439171136667668) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 13288128572) (lf 132506789404901) (lf 132506789404901)) (lf 3457325))) (node (node (node (lf 11476885643) (lf 3441009) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 8412697181293080428596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135804250415303) (lf 127558583386172) (lf 135804250415303) (lf 135804250415303)) (lf 16175194287)) (node (node (lf 12147957909) (lf 123157382692916) (lf 12147957909) (lf 12147957909)) (node (lf 1482921) (lf 139651667968076) (lf 1482921) (lf 1482921)) (node (lf 68725987057741) (lf 91268994875406) (lf 68725987057741) (lf 68725987057741)) (lf 7986798679)) (node (node (lf 1297089471455625232) (lf 131956697071716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026932878649893058) (lf 9372026978707803340900) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1013431976446263456) (lf 7969930276531855818784) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3514795)) (node (node (lf 1384615) (lf 98967723868206) (lf 1384615) (lf 1384615)) (node (lf 130306960662733) (lf 1022408385213284378) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 114362363281476) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3244351))) (node (node (node (lf 1215997189231337482) (lf 3375485) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 3691421747) (lf 9372080995515052818484) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 1022439174492110918) (lf 53332287348809) (lf 53332287348809)) (lf 1085498367919390896)) (node (node (lf 5972893719) (lf 138550679928886) (lf 5972893719) (lf 5972893719)) (node (lf 1126004372998013082) (lf 126458467762266) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510338139) (lf 7969669061156398088212) (lf 6510338139) (lf 6510338139)) (lf 1693419988264583256)) (node (node (lf 12013838499) (lf 9371729710346070769708) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 124803965485068) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 8191291207615796346916) (lf 130307766132933) (lf 130307766132933)) (lf 3244303)) (node (node (lf 11611234467) (lf 8043699246124900122670) (lf 11611234467) (lf 11611234467)) (node (lf 12322920488879407022094) (lf 1022431475360464928) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1958125) (lf 120960775323736) (lf 1958125) (lf 1958125)) (lf 3359055)))) (node (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 8707655931444491223180) (lf 9150611976940543574062) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1080978823225868432) (lf 1022413883576811558) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 7315693645)) (node (node (lf 10805715085) (lf 117659287601196) (lf 10805715085) (lf 10805715085)) (node (lf 12148170917) (lf 8412634134196832010298) (lf 12148170917) (lf 12148170917)) (node (lf 1117015867454455960) (lf 5903597691702104670220) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 2023635)) (node (node (lf 1270064576834265106) (lf 138552156323916) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 17114325167) (lf 138554572243056) (lf 17114325167) (lf 17114325167)) (node (lf 53332690051161) (lf 91269531746326) (lf 53332690051161) (lf 53332690051161)) (lf 14020088513050675347516)) (node (node (lf 1368103) (lf 8043699245025388494892) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 15234875406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870067985174806694) (lf 114361021104176) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244321))) (node (node (node (lf 1138699) (lf 3359079) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 8412553066105004310580) (lf 105015105904783) (lf 105015105904783)) (node (lf 48934106587159) (lf 1044959919931719728) (lf 48934106587159) (lf 48934106587159)) (lf 7584211047)) (node (node (lf 10403111059) (lf 123156980039726) (lf 10403111059) (lf 10403111059)) (node (lf 12282290327) (lf 9298185936127558189114) (lf 12282290327) (lf 12282290327)) (node (lf 121510733439131) (lf 118756651761676) (lf 121510733439131) (lf 121510733439131)) (lf 16980549861)) (node (node (lf 10805747853) (lf 139652339056726) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 9298185953719744233562) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212065) (lf 7674584212968361459744) (lf 123710025212065) (lf 123710025212065)) (lf 140203773386943)) (node (node (lf 1035927981128999074) (lf 8855419034664868462636) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 44535388872717) (lf 1022407285433204758) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 14496235580) (lf 136905372803303) (lf 136905372803303)) (lf 3375413))) (node (node (node (lf 42334217707533) (lf 3391859) (lf 42334217707533) (lf 42334217707533)) (node (lf 132503030849709) (lf 9371954894725486215220) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976631447) (lf 1022431477373730878) (lf 122609976631447) (lf 122609976631447)) (lf 1974385)) (node (node (lf 1252047977019793426) (lf 138550545711156) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 2039977) (lf 8486529206778466173004) (lf 2039977) (lf 2039977)) (node (lf 139103322218715) (lf 936826793187835918) (lf 139103322218715) (lf 139103322218715)) (lf 16712130791)) (node (node (lf 1297089471455625232) (lf 131956831289446) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1630279) (lf 9372063008604333998182) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 8117540257918819696672) (lf 811075) (lf 811075)) (lf 3227913)) (node (node (lf 15637749925) (lf 9371756733043346669614) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132676) (lf 1022431474957811738) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909421) (lf 118760544075846) (lf 909421) (lf 909421)) (lf 3178821))) (node (node (node (lf 11678113930) (lf 3473789) (lf 11678113930) (lf 11678113930)) (node (lf 3691405331) (lf 9297996782744185028662) (lf 3691405331) (lf 3691405331)) (node (lf 12691792317210438467608) (lf 1022438075651555408) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 958563)) (node (node (lf 10330573015638421454868) (lf 117660227125306) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 68723570860085) (lf 125359358771296) (lf 68723570860085) (lf 68723570860085)) (node (lf 8523620447) (lf 9932603412) (lf 8523620447) (lf 8523620447)) (lf 16712114409)) (node (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1022435872064864268) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229124) (lf 127554355527716) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195157)) (node (node (lf 12550791339) (lf 9298077843139431333934) (lf 12550791339) (lf 12550791339)) (node (lf 7583965261) (lf 1044959918857977888) (lf 7583965261) (lf 7583965261)) (node (lf 1941675) (lf 122060555403356) (lf 1941675) (lf 1941675)) (lf 3490127)))) (node (node (node (node (lf 204817) (lf 3244381) (lf 204817) (lf 204817)) (node (lf 1433647) (lf 9150620984139798331438) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1022431475763118118) (lf 1728595) (lf 1728595)) (lf 7315497005)) (node (node (lf 14027071633) (lf 126455380754476) (lf 14027071633) (lf 14027071633)) (node (lf 16443154597) (lf 119859250413626) (lf 16443154597) (lf 16443154597)) (node (lf 51133398278219) (lf 6493974566855176880140) (lf 51133398278219) (lf 51133398278219)) (lf 1728691)) (node (node (lf 12550627467) (lf 1835104) (lf 12550627467) (lf 12550627467)) (node (lf 140200551833775) (lf 8265123247394833252438) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690018337) (lf 104463671476246) (lf 53332690018337) (lf 53332690018337)) (lf 1139548161054703836)) (node (node (lf 10846928735012546469922) (lf 9298077842039919706156) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 745547) (lf 1022408384810631188) (lf 745547) (lf 745547)) (node (lf 66528037642343) (lf 122057602613296) (lf 66528037642343) (lf 66528037642343)) (lf 3227941))) (node (node (node (lf 5033385995) (lf 3309929) (lf 5033385995) (lf 5033385995)) (node (lf 8781442908838841073806) (lf 8265060178308352278580) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 16845766704) (lf 52232641372183) (lf 52232641372183)) (lf 8523735143)) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 9372080998813587701818) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 7674512145478718750734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023543)) (node (node (lf 87971266199692) (lf 131956025983066) (lf 87971266199692) (lf 87971266199692)) (node (lf 1613893) (lf 8855464099248444571744) (lf 1613893) (lf 1613893)) (node (lf 123709890961617) (lf 7674638256163890004000) (lf 123709890961617) (lf 123709890961617)) (lf 1148555359906676926)) (node (node (lf 2751782949) (lf 9298185928430976794668) (lf 2751782949) (lf 2751782949)) (node (lf 100344827885064449117683724) (lf 1022431474689376278) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803301) (lf 108864402407486) (lf 136905372803301) (lf 136905372803301)) (lf 3473719))) (node (node (node (lf 1207006484530069517) (lf 3252619) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879686313) (lf 9298185932829023305780) (lf 11879686313) (lf 11879686313)) (node (lf 135804653068439) (lf 1022431477776384068) (lf 135804653068439) (lf 135804653068439)) (lf 111225344864161882050265136)) (node (node (lf 118209782145171) (lf 1490998) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399003) (lf 8855473095452583051340) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980353243) (lf 108861181181966) (lf 16980353243) (lf 16980353243)) (lf 17114783927)) (node (node (lf 15100813457) (lf 139654083887216) (lf 15100813457) (lf 15100813457)) (node (lf 127008023060679) (lf 1022395190134030348) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859779) (lf 120957017227296) (lf 1859779) (lf 1859779)) (lf 3178765)) (node (node (lf 1400875) (lf 8264961095818015064110) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 15234973722) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 892971) (lf 8117540284307098763344) (lf 892971) (lf 892971)) (lf 3342661))) (node (node (node (lf 3288473615) (lf 3383707) (lf 3288473615) (lf 3288473615)) (node (lf 12148170899) (lf 8486421108292781178934) (lf 12148170899) (lf 12148170899)) (node (lf 123709622509769) (lf 1022438076188426328) (lf 123709622509769) (lf 123709622509769)) (lf 974931)) (node (node (lf 14563877015) (lf 126456320278586) (lf 14563877015) (lf 14563877015)) (node (lf 1423205656064065580) (lf 138553498501216) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 8523604055) (lf 114359142055956) (lf 8523604055) (lf 8523604055)) (lf 2056315)) (node (node (lf 10773132750418941878306) (lf 7527091331768779194412) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 7047094345) (lf 15234859020) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 108862791794726) (lf 1892455) (lf 1892455)) (lf 3162391)) (node (node (lf 1417261) (lf 123156980039726) (lf 1417261) (lf 1417261)) (node (lf 62128917192777) (lf 1022408385884373028) (lf 62128917192777) (lf 62128917192777)) (lf 1958059) (lf 3408215))))) (node (node (node (node (node (lf 548875) (lf 3227993) (lf 548875) (lf 548875)) (node (lf 33538124849165) (lf 139649654702126) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353741) (lf 1022425978070679588) (lf 132506252353741) (lf 132506252353741)) (lf 9224444023323630321834)) (node (node (lf 3288604689) (lf 3539327) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 1022439175968505948) (lf 136904298930377) (lf 136904298930377)) (lf 2023669)) (node (node (lf 14563942553) (lf 1671244) (lf 14563942553) (lf 14563942553)) (node (lf 69823216672815) (lf 138553766936676) (lf 69823216672815) (lf 69823216672815)) (node (lf 1144037465621479638) (lf 127553281785876) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 2072827)) (node (node (lf 99517413531813) (lf 102266124582956) (lf 99517413531813) (lf 99517413531813)) (node (lf 15638012103) (lf 1022407284896333838) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 127554489745446) (lf 131407277777095) (lf 131407277777095)) (lf 3375385))) (node (node (node (lf 1253521) (lf 3473761) (lf 1253521) (lf 1253521)) (node (lf 34637770743823) (lf 6863008549512073887796) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134467) (lf 124806381404208) (lf 14430134467) (lf 14430134467)) (lf 16980484325)) (node (node (lf 1812111379) (lf 98967723868206) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 138550948364346) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 96766418878476) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8121131061)) (node (node (lf 981886983751221386) (lf 2064508) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1450145) (lf 9371954913417183887446) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 127553416003606) (lf 53332287299617) (lf 53332287299617)) (lf 2089087)) (node (node (lf 127005875314855) (lf 125355869110316) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758980235) (lf 1022431474555158548) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642313) (lf 12751192124) (lf 66528037642313) (lf 66528037642313)) (lf 3309863))) (node (node (node (lf 10403045515) (lf 3285391) (lf 10403045515) (lf 10403045515)) (node (lf 62125695688749) (lf 131953475846196) (lf 62125695688749) (lf 62125695688749)) (node (lf 122610110881991) (lf 124809065988156) (lf 122610110881991) (lf 122610110881991)) (lf 909359)) (node (node (lf 1243022086067363858) (lf 112162266251316) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 2039991) (lf 126457528238156) (lf 2039991) (lf 2039991)) (node (lf 53332555817037) (lf 87970459942926) (lf 53332555817037) (lf 53332555817037)) (lf 8523800679)) (node (node (lf 120957017686156) (lf 131956428636256) (lf 120957017686156) (lf 120957017686156)) (node (lf 125907840311491) (lf 9372081019704308629600) (lf 125907840311491) (lf 125907840311491)) (node (lf 8302034753247350751392) (lf 10737909792) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3260675)) (node (node (lf 7046832169) (lf 9372080991117006307372) (lf 7046832169) (lf 7046832169)) (node (lf 121510062301381) (lf 15234940950) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803241) (lf 7674737355146901635140) (lf 136905372803241) (lf 136905372803241)) (lf 3522875))) (node (node (node (lf 13758505101) (lf 3473785) (lf 13758505101) (lf 13758505101)) (node (lf 16174686353) (lf 9150666023434607001652) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 1022431477910601798) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1085498367919587536)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (node (lf 94905178124557991190806554) (lf 138552827412566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1135030266232520908) (lf 127552879132686) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 2039929)) (node (node (lf 2617548835) (lf 6715398563727063498796) (lf 2617548835) (lf 2617548835)) (node (lf 126458200129735) (lf 1022407284762116108) (lf 126458200129735) (lf 126458200129735)) (node (lf 107598678076773038304280644) (lf 855774093315112996) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3326221)) (node (node (lf 3154468875) (lf 8264979110216524578862) (lf 3154468875) (lf 3154468875)) (node (lf 6375923727) (lf 1022421579755667488) (lf 6375923727) (lf 6375923727)) (node (lf 811051) (lf 122059750096976) (lf 811051) (lf 811051)) (lf 3375437)))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 9371954891426951331886) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353681) (lf 1022439172210409508) (lf 132506252353681) (lf 132506252353681)) (lf 7584194637)) (node (node (lf 10805715087) (lf 102266124582956) (lf 10805715087) (lf 10805715087)) (node (lf 11363716799950764785700) (lf 9372026953419035902006) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1117015867454570648) (lf 1044959923018727518) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2007219)) (node (node (lf 50031738707979) (lf 126457528238156) (lf 50031738707979) (lf 50031738707979)) (node (lf 17114325179) (lf 138553901154406) (lf 17114325179) (lf 17114325179)) (node (lf 139653010940118) (lf 7674584207470803320854) (lf 139653010940118) (lf 139653010940118)) (lf 2072701)) (node (node (lf 1026919682362613922) (lf 9297996777246626889772) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14564335817) (lf 1022431474152505358) (lf 14564335817) (lf 14564335817)) (node (lf 9076870068535266394278) (lf 7674737344151785357360) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3277083))) (node (node (node (lf 1646745) (lf 3391845) (lf 1646745) (lf 1646745)) (node (lf 97318524477583) (lf 9371765743541136310324) (lf 97318524477583) (lf 97318524477583)) (node (lf 981902380672499858) (lf 1022435874480783408) (lf 981902380672499858) (lf 981902380672499858)) (lf 16980484269)) (node (node (lf 10403094675) (lf 1425454) (lf 10403094675) (lf 10403094675)) (node (lf 12282388631) (lf 9298167921729048674362) (lf 12282388631) (lf 12282388631)) (node (lf 122610379350227) (lf 107761535320076) (lf 122610379350227) (lf 122610379350227)) (lf 16980582645)) (node (node (lf 10403094669) (lf 126458199326806) (lf 10403094669) (lf 10403094669)) (node (lf 5570650179) (lf 9372081014206750490710) (lf 5570650179) (lf 5570650179)) (node (lf 12986944728738332016672) (lf 114359544709146) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 14093884496544365527102)) (node (node (lf 127005875364007) (lf 138550008840236) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140427) (lf 1044959918052671508) (lf 51132727140427) (lf 51132727140427)) (node (lf 136904835916005) (lf 972891874627551292) (lf 136904835916005) (lf 136904835916005)) (lf 3457327))) (node (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 11216124826914795094032) (lf 8855419039062914973748) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 811068) (lf 119311441649815) (lf 119311441649815)) (lf 17114718439)) (node (node (lf 98966248267922) (lf 125356405981236) (lf 98966248267922) (lf 98966248267922)) (node (lf 1482905) (lf 8486466156383682871372) (lf 1482905) (lf 1482905)) (node (lf 1567305453124927564) (lf 7674638246268285353998) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 7986798647)) (node (node (lf 158336117121048) (lf 136354743648356) (lf 158336117121048) (lf 158336117121048)) (node (lf 125357748953282) (lf 9372063007504822370404) (lf 125357748953282) (lf 125357748953282)) (node (lf 1013430876934635680) (lf 8117504229121800667168) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3383707)) (node (node (lf 15637749927) (lf 8043591159733843034158) (lf 15637749927) (lf 15637749927)) (node (lf 121510062301325) (lf 1022413882771505178) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 120959433146436) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3277119))) (node (node (node (lf 95667176464522) (lf 3391869) (lf 95667176464522) (lf 95667176464522)) (node (lf 3959857203) (lf 7527109351664846848054) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1044959921408114758) (lf 66526963769431) (lf 66526963769431)) (lf 1085498367650955440)) (node (node (lf 2214797333) (lf 139650191573046) (lf 2214797333) (lf 2214797333)) (node (lf 1126002723126591642) (lf 131956025983066) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 69825498701915) (lf 7674566191972782178324) (lf 69825498701915) (lf 69825498701915)) (lf 1693419988264484952)) (node (node (lf 11476983971) (lf 6715425585324827770924) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1022421578413490188) (lf 5436416071) (lf 5436416071)) (node (lf 134705812644005) (lf 114360215797796) (lf 134705812644005) (lf 134705812644005)) (lf 3260687)) (node (node (lf 12550774955) (lf 8265060175009817395246) (lf 12550774955) (lf 12550774955)) (node (lf 12322920488879004368910) (lf 1022435873407041568) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1941731) (lf 8560289168072744091736) (lf 1941731) (lf 1941731)) (lf 3408207)))) (node (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907596) (lf 9298185929530488422446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898653840) (lf 124805710315558) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 7315693613)) (node (node (lf 11879456909) (lf 119858310889516) (lf 11879456909) (lf 11879456909)) (node (lf 12148170901) (lf 8855355991966666555450) (lf 12148170901) (lf 12148170901)) (node (lf 1794139) (lf 7674485122781442850828) (lf 1794139) (lf 1794139)) (lf 2023603)) (node (node (lf 1270064576834265098) (lf 139651667968076) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 105015911309487) (lf 139654083887216) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690051153) (lf 96767089967126) (lf 53332690051153) (lf 53332690051153)) (lf 14020088513050675216444)) (node (node (lf 56628540153895) (lf 8265060173910305767468) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 1022399588717477908) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 8191327243009885143088) (lf 1908841) (lf 1908841)) (lf 3277089))) (node (node (node (lf 1006739467) (lf 3408231) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 8855274923874838855732) (lf 131403384938639) (lf 131403384938639)) (node (lf 52232775721031) (lf 11811971120) (lf 52232775721031) (lf 52232775721031)) (lf 8523751535)) (node (node (lf 12013723795) (lf 125356003328046) (lf 12013723795) (lf 12013723795)) (node (lf 16577388695) (lf 9371972912422530613306) (lf 16577388695) (lf 16577388695)) (node (lf 122610245066907) (lf 120955675049996) (lf 122610245066907) (lf 122610245066907)) (lf 16980549813)) (node (node (lf 14832378005) (lf 123159932829786) (lf 14832378005) (lf 14832378005)) (node (lf 13624729795) (lf 9372063002007264231514) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179345) (lf 90170691190816) (lf 123710025179345) (lf 123710025179345)) (lf 1148555360443678942)) (node (node (lf 1035927981531660455) (lf 9298140892434703007788) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 51132727140365) (lf 1022413882503069718) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404873) (lf 14764703804) (lf 132506789404873) (lf 132506789404873)) (lf 3424565))) (node (node (node (lf 1206988890464952330) (lf 3424627) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11879702697) (lf 8486529193584326639668) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 1022435875420307518) (lf 118211661586583) (lf 118211661586583)) (lf 62129454063665)) (node (node (lf 10256777044238889312274) (lf 139650057355316) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 2039961) (lf 8855464088253328293964) (lf 2039961) (lf 2039961)) (node (lf 15101305051) (lf 999877188910546958) (lf 15101305051) (lf 15101305051)) (lf 16712130775)) (node (node (lf 1319065) (lf 138553901154406) (lf 1319065) (lf 1319065)) (node (lf 6912925767) (lf 9372081023002843512934) (lf 6912925767) (lf 6912925767)) (node (lf 811043) (lf 8191327234213792120864) (lf 811043) (lf 811043)) (lf 3260681)) (node (node (lf 1450153) (lf 6863008546213539004462) (lf 1450153) (lf 1450153)) (node (lf 8117504253868195217548) (lf 1022438072027676698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 893027) (lf 120959567364166) (lf 893027) (lf 893027)) (lf 3195205))) (node (node (node (lf 1187857) (lf 3506557) (lf 1187857) (lf 1187857)) (node (lf 12282405043) (lf 9371783759039157452854) (lf 12282405043) (lf 12282405043)) (node (lf 12691900403601495359512) (lf 1022439175163199568) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 958547)) (node (node (lf 10268893333) (lf 119859250413626) (lf 10268893333) (lf 10268893333)) (node (lf 68723570860077) (lf 126458870415456) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087639) (lf 104463537258516) (lf 6376087639) (lf 6376087639)) (lf 16712114393)) (node (node (lf 55528357437477) (lf 8412526040109193527340) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973286981) (lf 1022438071088152588) (lf 5973286981) (lf 5973286981)) (node (lf 9003074085041039229092) (lf 96768163708966) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227925)) (node (node (lf 11745452171) (lf 9371864819434403758126) (lf 11745452171) (lf 11745452171)) (node (lf 7584096337) (lf 10738229280) (lf 7584096337) (lf 7584096337)) (node (lf 1958115) (lf 127558113624156) (lf 1958115) (lf 1958115)) (lf 3211601)))) (node (node (node (node (lf 335889) (lf 3277149) (lf 335889) (lf 335889)) (node (lf 26941189349391) (lf 9298194936729743179822) (lf 26941189349391) (lf 26941189349391)) (node (lf 6107619411) (lf 1022435873809694758) (lf 6107619411) (lf 6107619411)) (lf 16175177957)) (node (node (lf 14027202705) (lf 131952938975276) (lf 14027202705) (lf 14027202705)) (node (lf 16443154581) (lf 123157785346106) (lf 16443154581) (lf 16443154581)) (node (lf 51133398278171) (lf 7674566187574735667212) (lf 51133398278171) (lf 51133398278171)) (lf 9224480056518695862450)) (node (node (lf 14698111115) (lf 1867876) (lf 14698111115) (lf 14698111115)) (node (lf 1144019321196298414) (lf 8855419057754612645974) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 53332689952801) (lf 114359276273686) (lf 53332689952801) (lf 53332689952801)) (lf 139105000128748)) (node (node (lf 10847144907794660253730) (lf 9371864818334892130348) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6107521091) (lf 1022413882368851988) (lf 6107521091) (lf 6107521091)) (node (lf 62129454243913) (lf 127555160834096) (lf 62129454243913) (lf 62129454243913)) (lf 3260709))) (node (node (node (lf 9597722763) (lf 3359083) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 117659824472116) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151174) (lf 124807320944700) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 909415)) (node (node (lf 7748434236364146507923) (lf 138550143057966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499317) (lf 117661435084876) (lf 1499317) (lf 1499317)) (node (lf 9224371956933029609626) (lf 7674521152677973508110) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8523817079)) (node (node (lf 990879889287708812) (lf 136354072559706) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1459208065542299714) (lf 9298185957018279116896) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 123709890961569) (lf 7969786161343779700768) (lf 123709890961569) (lf 123709890961569)) (lf 9408965512754617893054)) (node (node (lf 3288670247) (lf 9371972904725949218860) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947084) (lf 1022435872735952918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388489) (lf 114361960628286) (lf 132506789388489) (lf 132506789388489)) (lf 3359035))) (node (node (node (lf 11610988683) (lf 3375481) (lf 11610988683) (lf 11610988683)) (node (lf 132503030833321) (lf 9371972909123995729972) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061571270) (lf 1022438074846249028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13577312605488510795824)) (node (node (lf 100065759912082) (lf 117659958689846) (lf 100065759912082) (lf 100065759912082)) (node (lf 33539064422427) (lf 9150621000632472748108) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103322218701) (lf 114358739402766) (lf 139103322218701) (lf 139103322218701)) (lf 16577781975)) (node (node (lf 1843361) (lf 138555109113976) (lf 1843361) (lf 1843361)) (node (lf 127008023044291) (lf 1022398488668962828) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859747) (lf 122056528871456) (lf 1859747) (lf 1859747)) (lf 3195149)) (node (node (lf 3154485291) (lf 8412535048407959912494) (lf 3154485291) (lf 3154485291)) (node (lf 8707854109071898083468) (lf 1022407286104293408) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 909411) (lf 8191327260602071187536) (lf 909411) (lf 909411)) (lf 3162439))) (node (node (node (lf 5435957263) (lf 3408255) (lf 5435957263) (lf 5435957263)) (node (lf 12550856883) (lf 8855355989767643299894) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 1022439175700070488) (lf 136904298930391) (lf 136904298930391)) (lf 974899)) (node (node (lf 10805780629) (lf 131953878499386) (lf 10805780629) (lf 10805780629)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 118757188632596) (lf 123710025195735) (lf 123710025195735)) (lf 1024123)) (node (node (lf 10773348923201055662114) (lf 100067101294636) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7047159881) (lf 16845471756) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 114360350015526) (lf 57731273252903) (lf 57731273252903)) (lf 3211543)) (node (node (lf 33538124898317) (lf 125356003328046) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 1022413883442593828) (lf 62128917192721) (lf 62128917192721)) (lf 1859787) (lf 3424599))))) (node (node (node (node (node (lf 286739) (lf 3277145) (lf 286739) (lf 286739)) (node (lf 90673421238059478307651620) (lf 8265123225404600696878) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085556881) (lf 1022431475628900388) (lf 123709085556881) (lf 123709085556881)) (lf 1941613)) (node (node (lf 5436088337) (lf 95669054717996) (lf 5436088337) (lf 5436088337)) (node (lf 6863008549520194945170) (lf 9371954895824997842998) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 136904298930329) (lf 1044959922884509788) (lf 136904298930329) (lf 136904298930329)) (lf 2056437)) (node (node (lf 1777817) (lf 117661435084876) (lf 1777817) (lf 1777817)) (node (lf 1432213954964668462) (lf 139653278580836) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 123160269373654) (lf 7674566193072293806102) (lf 123160269373654) (lf 123160269373654)) (lf 2089211)) (node (node (lf 125906229502117) (lf 8264979109117012951084) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 1022413881966198798) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 11811651632) (lf 128108608413863) (lf 128108608413863)) (lf 3162395))) (node (node (node (lf 1384593) (lf 3490145) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 100067638165556) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 138000520937520) (lf 14430134419) (lf 14430134419)) (lf 15906676941)) (node (node (lf 1812127763) (lf 100067235512366) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 139650460008506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 104576584825608357357961242) (lf 999876089398919180) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8389566565)) (node (node (lf 10805797013) (lf 2080894) (lf 10805797013) (lf 10805797013)) (node (lf 12752126112) (lf 8486529212276024311894) (lf 12752126112) (lf 12752126112)) (node (lf 12986944728738600517712) (lf 87971265249306) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544902529118)) (node (node (lf 100617059360931) (lf 126455380754476) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504387) (lf 1022435872601735188) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 999906875724562492) (lf 66528037642281) (lf 66528037642281)) (lf 3326247))) (node (node (node (lf 11476787339) (lf 3375473) (lf 11476787339) (lf 11476787339)) (node (lf 62125695672361) (lf 136351522422836) (lf 62125695672361) (lf 62125695672361)) (node (lf 135804653084887) (lf 124809334456380) (lf 135804653084887) (lf 135804653084887)) (lf 16175194343)) (node (node (lf 151736094490645) (lf 1474612) (lf 151736094490645) (lf 151736094490645)) (node (lf 16711606441) (lf 131955086458956) (lf 16711606441) (lf 16711606441)) (node (lf 68725987057755) (lf 7674584203072756809742) (lf 68725987057755) (lf 68725987057755)) (lf 8523800663)) (node (node (lf 1318945) (lf 136354475212896) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 9298194966416557129828) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714764448) (lf 104464342564896) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293443)) (node (node (lf 11342766245) (lf 6715425586424339398702) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323589) (lf 1022405086678351898) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063176) (lf 8560181070686570725444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244349))) (node (node (node (lf 13758734477) (lf 3187075) (lf 13758734477) (lf 13758734477)) (node (lf 8855234388183685070992) (lf 9372026952319524274228) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 9076798001593970114710) (lf 1022435875957178438) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1085498367919587504)) (node (node (lf 1677910037) (lf 131953610063926) (lf 1677910037) (lf 1677910037)) (node (lf 1126004372998078634) (lf 123159932829786) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1826911) (lf 5903633724897170210836) (lf 1826911) (lf 1826911)) (lf 13872496543863466164312)) (node (node (lf 11208532131) (lf 95669054717996) (lf 11208532131) (lf 11208532131)) (node (lf 126458200121538) (lf 1022408384273760268) (lf 126458200121538) (lf 126458200121538)) (node (lf 107598678076773038304280612) (lf 11006345252) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162383)) (node (node (lf 3959775267) (lf 9371783754641110941742) (lf 3959775267) (lf 3959775267)) (node (lf 12322920488879407054918) (lf 1022424878290599968) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 614443) (lf 127557308317776) (lf 614443) (lf 614443)) (lf 3457357)))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 792728653582860428) (lf 8486529190285791756334) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898653896) (lf 1044959919126413348) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7584194605)) (node (node (lf 11879456911) (lf 112161729380396) (lf 11879456911) (lf 11879456911)) (node (lf 11363716799950764785684) (lf 9372080996614564446262) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1117012018962432152) (lf 15235530846) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2056439)) (node (node (lf 1270046982567772170) (lf 131955086458956) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12819292335) (lf 139653412798566) (lf 12819292335) (lf 12819292335)) (node (lf 139652943790294) (lf 90170020102166) (lf 139652943790294) (lf 139652943790294)) (lf 68726792364093)) (node (node (lf 1026919682631049378) (lf 9371783753541599313964) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15638077641) (lf 1022435872199081998) (lf 15638077641) (lf 15638077641)) (node (lf 8781695141208057757862) (lf 108863462883376) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178785))) (node (node (node (lf 1646761) (lf 3424613) (lf 1646761) (lf 1646761)) (node (lf 105015240155279) (lf 102266661453876) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 1022438073504071728) (lf 1761367) (lf 1761367)) (lf 15906480301)) (node (node (lf 12013707411) (lf 117659421818926) (lf 12013707411) (lf 12013707411)) (node (lf 12819292327) (lf 9371954898024021098554) (lf 12819292327) (lf 12819292327)) (node (lf 122610379350219) (lf 108861046964236) (lf 122610379350219) (lf 122610379350219)) (lf 16712114405)) (node (node (lf 14832328853) (lf 131955757547606) (lf 14832328853) (lf 14832328853)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212121) (lf 118757591285786) (lf 123710025212121) (lf 123710025212121)) (lf 115457101795695841518534718)) (node (node (lf 819750800968704162) (lf 139649520484396) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 44535388921869) (lf 15234924564) (lf 44535388921869) (lf 44535388921869)) (node (lf 128108608659657) (lf 999913472794427452) (lf 128108608659657) (lf 128108608659657)) (lf 3211569))) (node (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11216124826914660876304) (lf 8855446060660679245876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 135804250415255) (lf 1859644) (lf 135804250415255) (lf 135804250415255)) (lf 16040911023)) (node (node (lf 47832446984211) (lf 131953475846196) (lf 47832446984211) (lf 47832446984211)) (node (lf 2039989) (lf 8855401037858544992332) (lf 2039989) (lf 2039989)) (node (lf 1567320846489067610) (lf 7969786151448175050766) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 7986667575)) (node (node (lf 158336117121040) (lf 138553766936676) (lf 158336117121040) (lf 158336117121040)) (node (lf 125358017388738) (lf 9372081021903331885156) (lf 125358017388738) (lf 125358017388738)) (node (lf 827491) (lf 8191291205416773091360) (lf 827491) (lf 827491)) (lf 3178761)) (node (node (lf 11879653541) (lf 8264952088618760306734) (lf 11879653541) (lf 11879653541)) (node (lf 121509793800333) (lf 124804905009178) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579047833768) (lf 8560226107782356140102) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935))) (node (node (node (lf 9664848010) (lf 3416479) (lf 9664848010) (lf 9664848010)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 15235334214) (lf 66526426882073) (lf 66526426882073)) (lf 1085497268139327664)) (node (node (lf 5972893717) (lf 112162668904506) (lf 5972893717) (lf 5972893717)) (node (lf 9224227823600260169882) (lf 136354072559706) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510338135) (lf 7969714097152671875092) (lf 6510338135) (lf 6510338135)) (lf 16712130793)) (node (node (lf 12013854883) (lf 7527082324569524437036) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 1022425976460066828) (lf 5973286983) (lf 5973286983)) (node (lf 128108474179749) (lf 118758262374436) (lf 128108474179749) (lf 128108474179749)) (lf 3326223)) (node (node (lf 11611234443) (lf 8412634127599762243630) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 1022438072430329888) (lf 1712209) (lf 1712209)) (node (lf 2056429) (lf 122060286967896) (lf 2056429) (lf 2056429)) (lf 3440975)))) (node (node (node (node (lf 1597603) (lf 3539291) (lf 1597603) (lf 1597603)) (node (lf 1062944631225090188) (lf 9371972905825460846638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898621072) (lf 1022421580158320678) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 8389501005)) (node (node (lf 14026940557) (lf 123156845821996) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 9371864826031473524794) (lf 99517816152213) (lf 99517816152213)) (node (lf 52233044189259) (lf 8191020978444014092300) (lf 52233044189259) (lf 52233044189259)) (lf 1859795)) (node (node (lf 12550627475) (lf 1753174) (lf 12550627475) (lf 12550627475)) (node (lf 140200551866551) (lf 138555109113976) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332690051105) (lf 10066821142) (lf 53332690051105) (lf 53332690051105)) (lf 14020088513050138345532)) (node (node (lf 30239724199971) (lf 8855355984270085161004) (lf 30239724199971) (lf 30239724199971)) (node (lf 630859) (lf 1022405086275698708) (lf 630859) (lf 630859)) (node (lf 62129454243941) (lf 118759067680816) (lf 62129454243941) (lf 62129454243941)) (lf 3178789))) (node (node (node (lf 1812045835) (lf 3424615) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 9371783757939645825076) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 15235153968) (lf 52232775720983) (lf 52232775720983)) (lf 925807)) (node (node (lf 14161207443) (lf 126455514972206) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 9372026955618059157562) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 122055186694156) (lf 122610245001371) (lf 122610245001371)) (lf 16443547829)) (node (node (lf 14832377997) (lf 125358956118106) (lf 14832377997) (lf 14832377997)) (node (lf 14161600707) (lf 9372081016405773746266) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179297) (lf 7674593220167616217120) (lf 123710025179297) (lf 123710025179297)) (lf 1148555360443678910)) (node (node (lf 1035927981531652258) (lf 9298167914032467279916) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132458639373) (lf 124804636573718) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404841) (lf 14898937916) (lf 132506789404841) (lf 132506789404841)) (lf 3473717))) (node (node (node (lf 1207006482650996746) (lf 3473779) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11879702673) (lf 8855464075059188760628) (lf 11879702673) (lf 11879702673)) (node (lf 135804653068487) (lf 15235268670) (lf 135804653068487) (lf 135804653068487)) (lf 13577312605488510992464)) (node (node (lf 1252047979033067543) (lf 102266795671606) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1116992775226982552) (lf 9150611993433217990732) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 139103053766861) (lf 9529950222) (lf 139103053766861) (lf 139103053766861)) (lf 17114783975)) (node (node (lf 15100813465) (lf 136355548954736) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504451858498) (lf 9372081028500401651824) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876195) (lf 118757993938976) (lf 1876195) (lf 1876195)) (lf 3293449)) (node (node (lf 15637815465) (lf 7527091332868290822190) (lf 15637815465) (lf 15637815465)) (node (lf 8707800064226900869260) (lf 1022439171539320858) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007725) (lf 122059079008326) (lf 1007725) (lf 1007725)) (lf 3227973))) (node (node (node (lf 1140973581) (lf 3539325) (lf 1140973581) (lf 1140973581)) (node (lf 12550840499) (lf 112162400469046) (lf 12550840499) (lf 12550840499)) (node (lf 103972048137830297584074776) (lf 1044959922079203408) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 958515)) (node (node (lf 10805780631) (lf 123157785346106) (lf 10805780631) (lf 10805780631)) (node (lf 68723570810925) (lf 131956428636256) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364451415) (lf 8191237155624174780436) (lf 69825364451415) (lf 69825364451415)) (lf 16712016089)) (node (node (lf 55528894308389) (lf 9371756731943835041836) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047028805) (lf 1022439170599796748) (lf 7047028805) (lf 7047028805)) (node (lf 8707908163813707907236) (lf 11140562982) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277077)) (node (node (lf 12550758563) (lf 117659421818926) (lf 12550758563) (lf 12550758563)) (node (lf 53331750395977) (lf 15235022880) (lf 53331750395977) (lf 53331750395977)) (lf 2056431) (lf 3260753)))) (node (node (node (node (lf 598033) (lf 3318163) (lf 598033) (lf 598033)) (node (lf 34637904994343) (lf 9371981913024715604014) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586627) (lf 1022438072832983078) (lf 6107586627) (lf 6107586627)) (lf 16980517101)) (node (node (lf 7674638256168252850316) (lf 136350985551916) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1098977826827436180) (lf 125356808634426) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 51133398212635) (lf 87970325725196) (lf 51133398212635) (lf 51133398212635)) (lf 2007157)) (node (node (lf 14698373275) (lf 1884262) (lf 14698373275) (lf 14698373275)) (node (lf 1564849) (lf 9150566962934502342742) (lf 1564849) (lf 1564849)) (node (lf 53332555800657) (lf 118757322850326) (lf 53332555800657) (lf 53332555800657)) (lf 139105000128732)) (node (node (lf 10847144912192706764834) (lf 117659287601196) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 6107521035) (lf 124804502355988) (lf 6107521035) (lf 6107521035)) (node (lf 66528037642341) (lf 936853181466918972) (lf 66528037642341) (lf 66528037642341)) (lf 3309861))) (node (node (node (lf 10403029131) (lf 3391851) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 119858847760436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 124807723647036) (lf 122610110882003) (lf 122610110882003)) (lf 7449927727)) (node (node (lf 1220629) (lf 139649654702126) (lf 1220629) (lf 1220629)) (node (lf 16711606453) (lf 119860458373196) (lf 16711606453) (lf 16711606453)) (node (lf 9224362949183415074970) (lf 6493974567954688507918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 8121147495)) (node (node (lf 120957017735316) (lf 138553095848026) (lf 120957017735316) (lf 120957017735316)) (node (lf 11953940561512800755778) (lf 9371972933313251541088) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 123709890896033) (lf 96767761055776) (lf 123709890896033) (lf 123709890896033)) (lf 3162371)) (node (node (lf 7046766631) (lf 9371981911925203976236) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114897932) (lf 1022438071759241238) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388457) (lf 118760007204926) (lf 132506789388457) (lf 132506789388457)) (lf 3391803))) (node (node (node (lf 13758472331) (lf 3408249) (lf 13758472331) (lf 13758472331)) (node (lf 11879686289) (lf 8855473082258443518004) (lf 11879686289) (lf 11879686289)) (node (lf 8191327264458147414166) (lf 1044959921273897028) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 132507191877809)) (node (node (lf 117657945956498) (lf 119858981978166) (lf 117657945956498) (lf 117657945956498)) (node (lf 94905178124558541550665770) (lf 119861129461846) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 15101305037) (lf 118756785979406) (lf 15101305037) (lf 15101305037)) (lf 16577781943)) (node (node (lf 15100813465) (lf 139654620758136) (lf 15100813465) (lf 15100813465)) (node (lf 117661167575234) (lf 1022399588180606988) (lf 117661167575234) (lf 117661167575234)) (node (lf 1876069) (lf 127554087092256) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 3959791659) (lf 9371765740242601426990) (lf 3959791659) (lf 3959791659)) (node (lf 6376005703) (lf 1022408385615937568) (lf 6376005703) (lf 6376005703)) (node (lf 909387) (lf 118761215164496) (lf 909387) (lf 909387)) (lf 3260743))) (node (node (node (lf 2214731789) (lf 3441023) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 9371864823832450269238) (lf 12282388643) (lf 12282388643)) (node (lf 123709622509721) (lf 1044959922616074328) (lf 123709622509721) (lf 123709622509721)) (lf 811091)) (node (node (lf 1253525) (lf 136351925076026) (lf 1253525) (lf 1253525)) (node (lf 34638576148527) (lf 126459138850916) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 120956211920916) (lf 140202833862875) (lf 140202833862875)) (lf 1040507)) (node (node (lf 10773348927599102173218) (lf 9297978762848117375020) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512069) (lf 1022398488803180558) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 118758396592166) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227927)) (node (node (lf 33538393350181) (lf 126455514972206) (lf 33538393350181) (lf 33538393350181)) (node (lf 101553901350691461164236816) (lf 124805576097828) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1859755) (lf 3473751))))))
set_option maxRecDepth 524288 in
private def p29391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cb627281449643218c42ac8550d05201642d880495b31e3c3b3c8670ecd2ace0a5880514b7216c3c949bb93762cdc27a8b2c8fcb1a3c3f247f58fea28ce434875c937713e427d8b209313041404cc099006121e634785f70cce199479488788df71a3c2fb82d50df616ec33388790cc91bee34785f70df607542e286668d1f1a3c2fb86870b8619944bac38d0df11bee16a8f1f0df51f961328e3e8df70b5430085f70e1619ac33385b30df6314471f8097042a0b3c3f2898914651f9617989748df70fbc38487070df618043858b4f16662acc5a38031059e18ec04b840d0812296c10a8b3d15b226ec0c884ed0736131430d81df05e230043f28201184d3cae04d803092eb296c17a80311e3e25d403182149e531a3c34381070df1262617b89889e4f131c5744f25804605f43cc87508eab1d5406188450eed3a1e0118e87100d1e6e42d879a9e4702440184f21820e00c278fc26504c600c278ec2530c9608f278dc423066e0d7a78cc1c102f53c5e78284bf0c0a10ac21481ef1e2b07ac00c4f13850a0a0c7614ed78e0e194476b4eb78e0e1b5c3268736904f1c0c180882685cf0b9c39b47fd90c61ff241ec5e90cae3adc41e4e95820e21e60ea87d1813a00c23e2c7d10f8920e642788388e531c0c1808e948cfb21e43de86ff0e5219f416f4f119c6a21aa787c659048608e2274c41d09d21292786c86f10453c2e08f8ee49e13047c71647eb90d621ec3f54e9f8aa23a7a783c6c50c761c9a782c5fd0d2e12fa781c3550afd3c06047806e9dff187c38e4efd871600c26ffc70b1bfa0bb46ff8283050a3b1a714c70b0e3e1c843468e289df71e3c3c3c8670f0d3be63ca8ef79d0e008a6fec70b0c0607dc0fc8dfc9deb188433242e78d2a0b9a779c6350e4d3bc6325866a9087210c2f44eef8c921cd2776c4d30e3e1a2c25c4eeb8db21cd2762c70b0d360a0c1428ec509813ba638584bb0d360bba3a4c74910d93b9e1f9865c9d671c041cc86171d651d363a6886b0e253b9638581f306160baa770c62f1dc13b8e0f68ee180ce0852406c87b10191cb637f872c9dbf19043964ed98c921cea413c6c90e55203e37e887910fa1d343a4886b101e3b623a5c74b104d3b6625484a70bb219d4388448d8c6a1b2439344898c323b643934465891200b4246445f88ca1a4c22f4edd8c861bfc36483050e513b6e37f86c50c761ca22c1c5510b053b6675487169daf0c6439b4ed586361cda769c1cd038e15d2749c5590aba06c23f2c3bd1d261f9433f8ed18e9a20f42f448158e962052767c61709923b3627c86ff1d961c44435874d101a21e470e4ecb89f20e6c32086ff0ce219d4393841509493b26437880e9d8f0ea4762c3a700313b0e1d283a10031105620a880e9d83156c2ae80189d7f1b1c27d87269d7b21cc3f3c84f0fcd137626e862b0e413aee436886f10913ae670188469d6f21ec4234eb58c5e39a2759c87d0e92203c43c874d10d61324388867509493ac631a8eaf8dfe1ca2756c5570c5239a2755c2450cb93aa674788789d3709f474d4ea790c620da752c1dd048a08a2751c87f0e4d3a862fd85f705cd20fe41f85e89d3f0d542c14e8d8e5e3a341144e9d8bd2204c42788429d3717ec2fb830905cd3a6613082109d2f019c10b4e9584de0b7a10ec5db0bce197410e83e88e4f1bfc3934e93894a0ef4406887b0fc93a464068e8f90f621aa3d6c84f0f593a363d6884f11013a2e0d7864f03653a2605580cc9d0f21143aa4e85865e0d82741c1c702ce0632740c7731cff21a43c84115884612ea089c1150002044a058c07f029102be05880af0d3939f601b80549cf709dc1734e7981ba1b8406f4df98dbe37e273bc381082539d621f84470d3939ce05d84b5085939c607f80309cbf161c1c28e5e9cdf07240e382109cdb0cd41af4df79bee0d94735c37f07020f4a734c70b03da1812733c1cb006139960f4862f1cc70e8c3024e6190d21eba72fc1b3002e0d8a72ec381082d396e1c280309cb3357c32a8d509caf0c7c69f4e558ab21c1c36b869c9ca704cc14f4e5186420c946c4479990d21e62726c1c71c99393e1908d789c9b059c0d94e4b839206d23eec8670fb9392638386d11c89391e20080309c8b194418987369c871c1431286b30e39390638284e10d5a1c7a71fc2d305aa00c271ec38f006138ee2ea85db0d060b7c42a88630f8138e6012848a9c6f1b54240845c9c6b21ec3de4e338dfe09bc36482e51c2a1ca2718c43907cd20864108526882b1d2443e440f881e00a420a4e2f87e20e5c1de4dfb9bf61302716c70b03da0baa715c62d042938462a786ab0c2a3842714c5f305cd389e13b829e9c4b155c2b94e238efe216c3b54e218dc21a7270fc709074612fa70ec6ff0c820e6c393867b09491c8e382862b07461c8c34584be9c370e2437c48219c06208270cc3450031385e354861905ee1c4a70ac87d0f7f21bc3df4e1384da0b7a708c1790ad1383e38582e69c1b1bfc406880f0e9a1d24435887d0e22174c3934e0b8dfe1cac43e8749101e0e6430d8e0b0cfe1292705c6ff0c8607743948e098bd221f441fc86f107d381e35086170e253816197837f0d5e0d32701c87b10f138063a588829bff12fc34d82ec9bfb12fc6fdc429085600626fcc5590c9e06b42c94df7866a0d9a2e4c6db0e79171e2e3802f0b91) (ReplayFast.packedGroup 6 0x7340d74fb3867a3ec63e780229f5f18947d6c6b30e353eae1c183850df1352643186e7105221722e0cd571a9210e468545738b8215ca7d4c627068e38927c3c6251f0d3e9e022806c9f4b1d2442f4fa3820e123a7d0c0b31f3f03e406e4f9d83b2172a7cdc6a30b321ba27ccc1ed05d93e5e24a85069f2b08f411f81f103651ff621e87fd10211ec63d887509f2706fc3a94f9183e6383a7c7c04500e509363a887b104993e3668d84391b7d3e2e74887189f13137c2a64f878d6638927c2c4e10e3d3e0e0228f009f0301140374f7f8ca2095e368873484ab095c12a80309efb13141cc84e89ef719447754f03898a3c0a7bcc3131eef194439d4f7589963dce30b87109ee318ac26b871a9edf1b647224f6d8d42185c2648f171d221c427b5c09100e13da6271862b0e413d9e3a585269e7b18ac271871a9e2f10742648f0387321292776c4d109713b560eb85ca9d4b0e6c2524e9784be096c0184e8d802a0372739c0b301b9093e3a887b1049d395e22f845d084e037271dc4fd084612e2719c46d0dcd38760eb85ce9c37023c0384e1383ba20ea6fdc83f10691ece35587b290f71c2478b421d8c8a0872437c6ff1d19122637e848890d3155c70d48678e1237ea2ebc5d71c7515ce2ab857290c71b2c78148618e123bb2173c70705cd216e27c8e1c90b30c0471948578e0e3b52428c7031c25213e3118f3c909b075404c44e98e0213a2422c6391d49210e3178e96908310fc73948338642395a2b2c54f0ac915fe2a8857e8e571bfc39545818aa21602416c86f10591d5e43d8756905321ec419400b908a002a3ecc8450fb11e76422879c8ec321143b0476d908a1db23fbc8450fed1f7e42287de8e87216c3a147d790b61f5a3d1c85b0f451dfe42d877e8eeb216c3ba47e990521fa241dc84f108520be427884c903f218c43047b590c61ed23edc863105d1f3e3e787da90171f3c40547f98f9e1fe23f1c7cf0fc5206640f883a8f93207c3e447b1903e1ec23d2c81f0f491e7e40f879e8e8321a43a047d590d220623d0c8690fa91e2643487888e7f219c39f478590ce1e82341c8590d051d6642b86828eaf214434145e9908217a2079c78501e5008e3ac80228ea31d5c011474f8ea2008a3a2c74f0045002e3a2800a8e8f1d1c00547438e86002a3a0c741001515a60b985689dbf1bfc76f42df8e060b7a172c70305c90b8638182e085c71c0c17147118dfa1c4238cc6fd0e311c5e37e87169c0f1bf4703472f8dfe1cba254c701095112ae38084aa894b1c0425244a78e02129a2b3c54f0acd15a62a785689e8f156c7a347b78e0e1eda799c7071e653cc62ac8f309dc718bc771468f8e0a1a3a78ec1e91e393b663838ed89dff1c1477f4eef8e0e3bba775c7071dd53b4e2ab8ed289bb1c1426e4ebf8c823afa08ac709022939ee3858e7a9cbf073472f4e458e0e391239cc7070e711cde38387368e771c1c39d47358e0e1cd239ec7070e79172638385c8897b1c2425e44bb8e1212ea177c70b05dd130638484c089731c2425c44bf8e1212fa391c4d70e451c7e382871e82e315740b843398ab60ce22c9c5590b2515d62ab85748b2315642c8458f8ab2163a2c6c5590b19162e2ac858a85d31c2c17442eb8e160baa176c70b05d9385e37e8e168aef155c2bb45798aae15e2390c7050e411c76382871c8e371c1438d4f518dfa3d42782c7091e09328610181ff19411cfe39f800a9ecb01b40238049809218127b1cd850caa35f27b0c5ff03f207dc34e8f5f884a109c00c4f5d9a8a36c42928db29eb717fc7ad4c6381de318a7adc5fd009e3b027acc145027e380601f80688fe71bfc32083e90e5e38043f94f5781223d4a19ac33506c13d5634486910df13d4e024806e9ea31c043818aaa9e9f1abc2dd86f8840f18540bc82069c3715742ff818d042535e61cb83f107d10b2666c82211af10b1e16482c68ae71abc70d85729e9b1b547a5c45f08c20cdc1b04f499cc215327a3c38307120ce2730c4851cc10b1e16380308e9b1bf43a64f459c0620aa786c5510c7e1b347a2486d9e1a21b27a2c1990b0119f637e867c8f671ecc1464f438d4e1844389c6fd0e253d062ac8f408f6f1b4479947ab8f6e213c3d547158dfa1c52709c1e31c253d062d986d31e613a3e2d987f18c8e199a33ec7131d1e19f23dec84f0fe11d363a687bc8883110434e4f3f8e06078c17f82de9e7b098410c4831851a20c442787b68f5320bc43187a89e7717ec3354f398f5a1f0a42ac8630836215279bc56119213cd60dd8c209e67192439b4f318c8e163241bc64b04b2199a3f7c83710c61fba797c84f10611d4e42d875300453cb6417886310e11f9607c80308d1f1a3c2fb87e50cd53ca6400877b90ce1dea730c4870061214e41c88128133040c04c46fb90de214c341468f8d1e1bec71f47558eaa008a641c14b14b7296c3bf4c6388f22df6061887990061dce43487728df71a3c37d88790dee025c04d840d08122df23aec75d1cc2093a4c3c2f3130d2fe64bb898f85e6263a23cc37508f12df62af8c8317f2318c5be4c8b8f26054a631c70906a213946318c8b076e14845604e7f898e13245604c278146034a592c4eb09f213d45924b1b89f62c6a591c4ef164530065788afb098a2b225a3c0fb01b92cf602b8149166f39fc3ae4b33881a00c23dcc8630f71)) (q (ReplayFast.packedGroup 6 0x457e04a809d07ad37fe08f84d91bfd45760468fa6a2b70e8c26884bc9d8b1a6c76248678c0607dc0fc8866a2b310742555157861a3b628aac3250cd9454e1308666a2a31b24757514f874612e28a6c1d10321452e36e9034a293004c0c651478b3244128a2c61f20794506363841d22813e2e78b84c91f15450e7e38726a283131c706466f9e3e19b633785eb0cd944fe31084050cc9218e2a88862a27b1ab477f4dfd81ee037a256c69b095a12d46fe82ee9d231c447488ea4a2770c3439b4fa59f4a1b9a2cec1c30b3944e6281873c9a9318dc2a8859b1a9144de07c80e2a26b20a4435513390e620bc32b4ec589820ea4762513188461172645c753191544be3148214a25b0fbc2ca8656a257167c37348858f8a2214757512989fa0452776c4fd1dd91ebe040824b00aa28cc3d7512784f602bc14f51259d5e178416f5123903e212a890c6dd0b15447e13e8e0ea23b16ac3238664a2371924775475990761d6288cd0751d5d445e7e88349065e117288ac4ff0e691d5e1358756a2271ef41f3427584ea1a72888c6350c1a0fe432b510f83be0b7a886c59504861962885c167035d43ce31a86bd0b3e43cc75750f9a1f22202884c4fd08b9441e0c3862904214416842887ea203167c2b391010dd1440e2cf8564a20320b442f50ff8cae147c37350479e5e411a87ece031d5d43ee10c8215030207bc00c50f9905e196287bc6a905e61c4a2b4c33b0ad143d62be8df4a03b18a480e50358e1640d2879ceb90cad43c64d189a1098e26b2877c5c5006143b6113819aa1d703843f1c0b7016a1a723b7c7e30edd43a63278238a15f03ec85740c5814603121eec5eb0bf20f5a1eac3dd0be20f52873c28303ee0bb2866c36b0656030c866833c8ad71dec06843c78ad60f1c1a545858b0a0d82872c5f30c060f62559cab308e5438e14c80cca1c318742e650df8a7619aa3cbc7e30f051d16326873c8b4314946f7459d82ca16740ce87850f2e1d142d0817ca1bb0cf43e78764a1b700ac24850d9813a106286bc0250921435604b8416a1a713647f350d1870a0d92867c5eb0bf20f624d5c9ab08da267a866c7cf0ef13c9608284908b3b16742cb8f24a19700bc0138416a193366c28e8d92a18f0dc43a950c58dbe193c0d6858ca18717c43018210a1831ad438d50bf83b20e4437b85d0a17b0f14208508b8116422a85dc0b90d3942e600a835ea16f028c06150b58a76122a859c56d031942c6060800100a942be22680dea15b0ad4156869ca1571e7c3b150a9a0ae030a853c0a5018542962d88efca14711641af50a18efa1dcc061509f8002015a84ec0a32137030c3b8877b184d1da65198768a0cb030483280d2916722cc27988bea133029c08880d30efe1e2a84bc111212b1e1c3ad5093807a022c03746818cf21a04848ceaf211f385416f508d839e0632407c4c709da203a845c03d00d1422657a84c715d5421e2118460a10b207c3744fdb89ee3f6a841c6ab0d46291a840c5d31d5d41fe03d80791a7532fe043807d197d41f61bc8c76a0f7319c60e857d18fd41e615880e2a0ef3d7c2305075903e21fa0bdc16502f541ce105818aa0e32eb41458c0ea0df1b248194e218e1609f4710506d9d521c5a835c35307d541a607b80e2a0cf023403850658ee61df2831c6430e5d0a3e3da828ea0c3070c77b505f8d421c5282ec27d06120ba282dc30d20b30ba417586950bf61cda82bc7610eed414e77b9052a0ab1af43954ff786323fda829c80708e90c5613e83151f2141460d682baa09f02cc06f45df8cf6177c252504d910621d4396872b0ba619c4388504b8c5a1c72437c64310dd412613e83091c1d411e0b98566a08b0e442e8504382f21aac2b3504184d62c8281fc2f310a13ff61868ffb1ffa1c7242bc6db0ca2215a81ec6b50e3940ee0f48214a07307a411e4ff980fe016a18bc31704fa1b6c7fc5037830e0a7a81ac2771ec239ea1f6c39b0c8a0fb2819c7111d521caa818cf6105d93a8639c873b0d2a3a82817c627205b1adc71245e38bc6129280cc6a90c324062815c6d10e7140a601e80189fe319447f850278c321c42812c30b201d408e185902184a20c9a802c26f20093e2e30b8f8a96531b343678b28a03f03d406e501d830e15d280dc6dd0b19406617b8718a02f15443668b20a02b09dc174480f901e1caa709c6451c25404e0fc82eaa02316542c6500f83e639ea806c0670c5e07a41288214a0171a845884ef99df20522804c02f0056124a803c6a11ee940161358a34a007180c10a500181f6038a7ffc1cb03693ff62f585f305cd3fee342868d1ff33a8439b4ff78ca207cc1734ff5804a10627f9c0f701b93fc6189873c9fdf061c31485789fdb00942494feb861a3f527f4c62706993f9e1d18fca9fcb18b438d4fe383da383a7f0c3a309b212fa7efc2770d393f7640a88830e553f6e35e86a11c193f6643e87490e213f5e30886a70e213f560f68e7a9fa706041084eed87463bb27e8c33306913f3e36b864d0e693f361858f909f9718bc03383d89c1b383425285d90bbe1c4475487269f93165437c4fbf801e0a1a769c58b0b2217ac3278ed31f7e06ba7e3cea90e253f160b581889f87047c6ff4fc1812208f27dfc1670ae93ef6197835e9ecf132c7ba83f11ece21d27ddc64d0dae0e0c7dcc3910b153ede098809e9f6b) (ReplayFast.packedGroup 6 0x12a420a872e8ba7174c2ed9090a55f0e4424952ad9e1a2bd2955c1d51e414aa60e78188a49f0d24927834ca54f0e3424752a587020d9291dc38b24754a8e0178029041641cc0078068a54300bc01681af00260382816c189205a062a11ac1f5046a012294fc0911f0115be2b7818ca53b029407780c2a537188c3345299811e3e9a94bcb3701614a5611091cea5270eac20852918bd617ec108528f812201b271ec1d71c790136026804b0c094a3613c8018a517024420852898c421812943c12100314a1607b8f2aa5071b647994fdf8e163f7a940c4e3218149fe7cc8e6924fb046c08b8ec09ecb08ac0478f64a4f70e5c1dc52798ab6156434b869108ba49de1c08360a4eb24cc27a8940a1af0744107423f8052435a11bc23f0bf608da939c1e904a245e410a5271897a12fc211850ca4df09f41848fe2a4db3fa41ec4e059d823814197869d05060062935c08d1f0149a621185030971499e30590f6a4cb1a848a1406180c207bc027526383c62162930c7870ee1428605190a0a4bf039c85b525d88b2037a92dc0f90562037223bcef7100e11da92cc0871915495e519921aa4ab158457150bb817642ea929c3b524a300d492841a1844e0682928c07700ad493e313857482cb05940cd524d807201e4074909909d648625a0cb4100ad492e1c18030a493021c923c0e91df1491637886f5015d490e329840ea483024403741a18afa068291fc037243d0866082849281270e44049420f841e17cc10c40d581aa48f63cb8356812704140494b7d96fa11d291dc56f0b9948e608386f705ad48de0d98e8b0b15161e2c381b2a46b0e2c1a6523387020d7a918c18922ee0632917c1070dee48b61c8848ea4570e141af522985720302913c08d00dd4896197837f06910f261e48410a4470e24245522190ae194475b916f0471487e04183b300ad487604183b500ad486e01b8056a41703b4905521981d2320c069521783b200c28d3cf970221428607390a1234d48562dd861d0ccd484e3f180dea423030c15cc7730f22052215bc2b705721a72907c38306bd48363c88152a417028c8e952098156037a903c1d31cb5481651987a10535480e36d8738a4030e342a0849085370edc19e800500ad0a1e0b5828685270a6c149869ca16328cc85851ff801200041db90dd00ad20d61db80568b071bec41a8582a3fb0cac7d951fb8526063214ec0cd052a0a7434e51f981da429a021c041008618128fbc44923d947d61c680fb0892122a8f9c56f069547c6113806aa2db071c8b651ef81de0de43aa51ed81f6413a049c093006147ae84c811100361e343b0805698031a8438942318462300457384cb157d08c673f8c00845708ac1188604a1570294866417b8872034a02cc059215605ea8f4c5211565479e07d844901bd067e3d2819ea3cb005c0c651e381d60df483051e181d2029c64180d0a3bf029443cc0ef018621e423951dd88a602dc06f51db81662d1a8ecc36506ce00a4008806c9c7300a471c51d781ce42728eac417082218841ed51d382963a040614fbd86fe3ef271ec09d1c7947461ba8ef6878b0e1c1e28348a39f00e403551cd88722f0a416c567105a20d28e5c0451d81471e2ff91c6a3930afc59d51c7842e46e410a51c5972e03bc5f651c38c5a4706344871c95ff166c57f405b8766020c02d51b381ce469e05180d098bf156462f91a695bb165c56e4c5f8b3e2c262cc8b0894b3155c2ac8a5594aa29642cd8a5698b7316c62f837318ed3cd68d98f35181d46fe145817aa37b03c40768ba69cdf17fc34b86990ab2157473781b31d820acc05e4c21811630828ddc07f1cf946e62ab855d211946de080849294cb022403d8b8c94c3299453051b58516290a8d9c1c3037e2fea62dc37b06ee316a8d8c07f010e2dc2858c77321612eae1e7834e97472e8c5d551af85322cea8d6cc770a4a31fa610c03d00d9304e6098c33037a3082609c1c5037e304a8cbc383232d31f663e8bed17e214645f54c7d98fa31c428d8c7498fb149428e8c7c974b041c1c1849297472e941ef8ba2a3572e8c21c8b94a353029463150f38c1243ca8d3c5570ab22c44585cb030b2e2c2a794c0d31e5211ca532c59714c9469603b8ef6a34701fc01b805516832cdc0a54b3b8aae15746354b3996762ce42cf8b40967716642cd8b3a97cf15845f351a181d2034a8cfc7d90f01467634886970ab2156c1b08462a323466c5f7919117d9466e8cd85250a4631ea8cdcc730a4231c28ccc5570aba074c0c648698aae156c1a64819804e025c04e88688ea320643a851978ab2156c2228362a32b320463c852517ed464e1e283870695097612e81d90ccd464628f8beaa31f06cc11c518d8f62092a8c5ce830471462604b841092eb1a44344838f12e93eae34886891f55461e1c186f898d707440c64b1b8e4a2c9458d4bc198d631f421c8bc0a30b094c3335183807e3b028c0c38f0cc645fe04e8416a2fb047408c8018a2f718d435e8eaea03b1adc80e4e879d0e11ca8bcc5eb0be608f28bbc6291c4945d61c1848ea2e70cbc1a6517182a21e443b980c0a2df072c0d945898b0e162437c4e8981ea3a228b6c167031145ae14181f71c1d3ed62c98fb50b1545a62bc81d31c49459e31383450af1459631782168247048c80951038d46440a8b1c6d12275458604d809d064d))) (q (q (ReplayFast.packedGroup 6 0x4ace32392b2a0631b7481852b38b564acc71245e396423b242f146818dfe1a029d7c6431d5d1b7e36f8f30a75b13ec49453ab8c6a182c7e350fd8c861a0e87e886a882b105475246818d021a0c59087c510fe4492340c5e50d0121de43b8850926b252427c8934a5b3192c96c53a98712124a9d3c38508bd4e963458466a747019c0a053a1809a04929cfc11f20294e7636c85030e714e6e2818eeaa7331b6c39b535f8b5619a27f0c3a309b23f84782842908564d7c302527f84ee07b493f884303023c4a9a2d3211f693e469a283da86330c647c847578d861d5a9cbc64d0b154e561c483508017002c069539382ce084a9c8c4d1271f0e8c1ec538d81fe03329c5c5510c7a0e6c41d442781b6109c05e53898b5643129c3c6e11ec13b1e76393858bfa1a729c1c37d08ed3b1e13c8ec6a10f11f436a9086a70300b4209530783524c1a9bfc561067d15e63578578a6fb09dc176537b937a165c4df53798da6162a9bbc39710754dd6322883aa6e70f7c2bf525ba4b611829b8c61707320ef29b7c19910894db60b381b08b0318cc2cd86bf0b014c6e19d931aa6d718a42bb536989aa047c894536795b2052a5a0c03700fe2d029b2c0a5018145c605280ed22e14d8e740814aa6c3166c35f86e8a2cb15448b2535f83ea07c400c535d87e649ea9adc0510275002e0058780a6b3154431e883aa6af108c34e535585020062940c62b25014d4e0439218a6a318242cf8656a69f0fcc32b51658d962c823cfc7ad105e08a432c81932021061626f806722ca06123a3c79f0e8d4d362ca901ca697193436b858ca69302b4066534787120d228b2c15701964cc20c2c5fb219e45940c28e46a68b17c43018216a2d345a409245c9824a02b40a2431b8ca20c6c2e453439fde40741c58348a6830054092533fa176049281bc6b7206d398e3108e62a0831b0c820533d8dba3cc299dc09500d14ce60968216a66f186c41d5335825a0a6410753338166496a998c4df00ce0512773c6371dcd3b160f982ea90cf219c76282ec83071adc0c151018c124402997c5eb265b17e41e9532b8c721962994c145012a3d620c1c6271c4a060c2ba532786620d22992c4e10e354c8e08080cca6430d7400c531f839606c27dcc48f22ea3ee298ec59716a94c6e1f783d4905320a442353199f0208da98bc0fb01bd43a60d690e8a0a31b7c8284ee98b362d2259acee90c0612f2595cb3509ea2caa8b4c011085938664338ec505dd060e0c18e188af315e48b48188a08f167c351860921f245ec1218881208e084298ac2612627188c335531183c609bc0cc87bb854e08a43d687baa61f35a41028caa9fa707ac7e9530d8602236a985cf2f105e159c0ff8658a61303e406f53078c9e08e4886858ca60b3e3c039804705d93dee2808f7aa607192c12986230cce08442ca817325fd4c062f08eaea5ff184435385669d8f1a6c13d8ec709814bf626a92fba5ee45f425d84bd08564be61d48018a5ef10a41d384b8a5eb0e8c033862f07b54bce00b833725754bc613b8f98a5df101403390e507aa15a44214e47880e391a976c6090b3e3cbc41791030762195a975c0c9027d00ee13781e310fa00ec3df82e4a5d31af4973c59f25cb44148bd52e38c3e3ccc342871ca1f318d4304917b0b3e43e2970c61f0c5a26a296fc6d10e6d4b762cc8f0c9e1f193c86281ad0b2a3c3a96dc61105e61aa41368f431f8e459e43585e122cd4b660f486230c094b5e26a8fc2a5ab1aac2cf92c89ddb108c776508d8c5e45948468214a5a71c8438f85eb0d0a1cda968c4d309fe218639085f110c14b3e51f8399147120b63048597105a443a7e3cfc71d5d2cce2058b32a59b43dc788903ea21f165c786432d84da0bc4887403b910221fc41d87b9164200ec15380a909460cb40cb800b0f1a0442965c25104c2280257fc59f15fd4b2636186e88b0715442c152c781da322a877c5c321dd40c638590309db71bfc76d4fd98c163f6295cc60b257147a607891e896fb03bc5be51fd86d647f202cc1bb00b10a7607f829c9cdf17b473751d381da474a6a4c6cb1a913d863858f60910b1b24442524d814e493290cc0a7243106860df81a0a4cb1af4932520580fe4812962c51724154b0e074814a8d03177434052bd84de4af295dc64d2575454631a9150a1af075486b417b81d605ea8dfc1bb237d0976311825c9f371afc7cd52c18712123a7d6c6271f5948ee0e9923a8adf074c2b743c7871e0f1a859c1d321654806082920080c30e9403051fb83a247ea904c0f5241147d629a91f4a473076491c51f3871647ca2c3c1cd0b0d20662f68818a207182488151c78bda471a871c0ff21c516161c2858490c718f4431511d8c3a4472851c381214541ce0e79072a0ff01f483f4cbf811232fa83cc0f920f1309e0738c2690830ccc420510b838e442a8b9c37f22e54afe1c488688e8b1b5c3a24fef8d6e3fba19ac38106691a3e2f7868e9d0b0dfc74248858602221439452bd83be0c0416f52bb8dae3ed276dc5511c123b6a7eccfd922a14a3613d928c9e273b0c789811705d94ae67e391509f5b138c7d64f1580ce155c1d1887b07b6181408c811d068a3c5295bc253207521de3e288770e29459e71a82de83df1adc0c3884322ce07bc0f5801904f6032414f52b589b63eba959d2250b150b9e18682e6a563) (ReplayFast.packedGroup 6 0x1b0c1378399098a3df478192b10cea19fc210841f021a1d8c3098b2f25c200ec4d48f3114024b2c0f48e2b00a238ba798c7030c86078c41d403b89ae13b4413887f103e1ee418086c304de1c0c77f903d0d0a231c964946d054e3e6c2ca8261032651943338f310c6200ec4ff4b2f89ae131418086c322391d8e58092c900161654a3289fc8ddb0c0437687630e464b843e4c7210f83138448d47638ec6138457b914514811d8e9fd8a450e531ad438f47238d4609bc0bc832d05e250b43e046ed95e60ff458044d789ae1bb43918b2f0d663cf455f83bf9f5e130c31286b3060245ec43e87bf10fe1ee43da8881105e1f9c31a870d0d8609bc30683f90cae19742ca93bf1c4a05cc19d83b9077e179c04082e50e52080c73e875f0ec61dd43e482fb0d4a0a4415480e7214d2cbe4428ae88e47135c39186b31dfe2bb2391c7230d46135c18086c304de2bb477f8685149621fc3dc881f054e4b247cd81930b2a3cc45754a4b860226c63208eae8e47135c49b46ed8dda135c18086c30e46390c59784e10e421c7c31686b513623dc452546ed89ae2b9c57683fd89c24fea0cbc6a52591002e36182a705521bac0cb80eb00150fee36185290a4e0ff41fd82a705521bb40df9246a61719fc25190c18e06077c307883a910b0c0436187238d464b9a26bc3010d86136c95a88850c56135c39192810746139c25a9409104e076c0f181df10fe207c985932d201a411c4fe4885a8324ad4a058301261618d48bd891b11024304303862d28fe2214a3e891ca18345ec43f881f09b64304a3592d512394c2ea0c8920a57b4c2c95e512b8d4644aaa35ca3928d6290aa40c4f31dbd22160ef88850c6a2482a3fc99128d62692a3ec6a3261551b618086c304de21fc43e87b9103e1efc15386eb25920cb40c9859528d9502e36184d31c8621849fd87210e3e139c2f8862d0d161ad4413940910fe077c40f89a9265b269496a8970a23b1904a318415223a22023a3c621080a0e441c4932d227d05f63a3817c882b518c27c8414a5630b942f085e72561447633f940a929f255488e894ea8f71a8c3098566a8f30b3459954778c5a40f2a3ac1e9042121862698860a8e70df43a95455880a5152a38c6c30d4250eaa37c4ed1e0551b637289a513563e6c99e89a6a8d70fe48795469a8c62bb2a33c4f307ea149aa32c61f106d518e32084f90e5d518632084fb0e5d50ee13783010ba61c4ca1d8fc6a8bf07a411d545da8a6041c2a3545b8be217e433354598dba193c2c65457804e009416b54558c423bc2a29c547254e1522a28c299028932ae1018caaa6034c04172544f83d2188c7788837289e0842a24d4490dd1513e0e98b32a8830fbca20544d815a4c8aa25c6470b1d51262ca8b330cd90d6e2da86dd0c8e0d6c2c5544789be51162028548a8870e8c313806507a60b2c1a38e70a4c7190c931544180be0e941ec46018c0208f2897c1ed225d50fe36e8460a87b03d40704fc78ba63f1aa1dc86b0bc238d4394543983c61a0aa1bc6110d0544863279120a86b1b7476954338f1e0532a0fc2611dc217ec2ee54038c46199a341c2df1e221c622eec62304c2199c98a838f283d1756a0185d50bba1a0c38854318c5a1c82a17c68b0be212fa9eed3dd1e294ae631a92b8a617167c985456f83d615baa16c7b505194e8e26c93a2a8574c842c954278bd6509aa14c60b0e21509e86783db070e105aa12c11f0a0d508e0ea8e70a8430984771541f859a0b2c78f8031081219aa090c28502420ba2147c28f10e14ebe18293aea83b047c9d982eaa8370944a064ed39c4a489476953f589b64b4a2d7c5b10b5e00c281cc1e920713dc69fa917a89af0e8c26b8f710d1612e2a04c30104de12e425f84e702125024395541989b64fea12ec61f207a0984193810305ae0744948825ca82f06643e087b9054d50562ca8836829f166c3619084829b053400d814ea60f07c498354138c9620dc11b81cd1f2950461c784109fb318d47ec540f83c64fcaa06c1e9220d178e41385e310fe1774590540b8e06077c99bc397266d502670a82e4a80f476c233540583321602a01c6fd0df62c8443e8871210150063208726a7ff1af477945e38e021c9c43f85e310f94ff62ac85c719211ea63d482069de30964778509184da1af4751c3030c86078c84844978dfe1d6459084971d454fee30f8720a7f338d441553f7a27217e493453f590fa1efc19653f38c8a0e5c76853f18c961c243108fe0a6eb0e6c9ba53ef8a0e1ce29f6c261064d4fae2fd8214a29f13648a753e98c3a38929f3c61924c942068408710a7cb0d1419c52f9a5ee4be425c43a9823a0ea426053e38c46085281cc251042a424c81c4f1d84c2188c78e81e927854f8678a93df84c24f762fd8ee0a7b7166482145698ad2213a9ecc31522d606c29ebc11f20b94f562308ba508cd4f4e26183a324d14f4626c92f490ef0bcc43b50e983d2094487453cf8c1220ea9e6c13f028a00fc09253cba12604ea9e4c6db06223cca527ca4f14754f1e08f8f98a6ab09fc9aa53c583d24c0a9e1d09304294f0693485f927354efe3598574949f0fcc52753bd8a06446a9ddc6d90d394ee630f871aa76b136c38f868b0d1a4ed29dbc4230a0613029dac11f09b60bb49d9c603097d44e636c91388c7718ec76d473d8d2a1cf29d8c8751ee5)) (q (ReplayFast.packedGroup 6 0x424067815d060210cc31a86c304de1a8495c83bf0c163f6425082dd0986127c76d8141027e0b844b88991134e0324065805f00ca16bc0c141e7819e0c04219917b110220bc31a803b0e06079c15486730d4a176c306839908dd0aa60fd80cf033a042c086810902ba09bc3618301086645ec43f87b9103e1ed438182fb25aa05f696482a90dd6169c2d284a3083a13dc82085e30aa61554261813f017e05f414844a381d63ca217dc1e703f6033c0ce810b021a09bc3618301086645ec43f87030bb61834251868105f62c822edc1e700760b8452481ef1591128e067819d094619fc0f38301086645ec440882f0c6a00ec381846f9076076c17080f31491079e067819d0212057413786c3060210cc8bd887f10fa1d2438186a10c163f6487b84a1098612740a0813f202e019c03182e114722b1480e8fef019642920cec0cf060210cc8bd887d0f7e3b2413782e50bce067433a84f9095506761378301086645ec43e87bf05ca079c2f29263019e1b0c43f87b9103e1c0c590841d25924d8415482a70dd6169c2d280eb033a11cc40587a685f715542a982fb0e861f1a198c5550aa61d043c8814d17e90b86067815d060210cc8bd887f0d8609bc38182e106621a847ec84a109860eec084849d02822c84033854f15850eee18086c324c64b9c1d6cac3201a27f2198c4330076221458242e188660b841df888513490b86219803b135a1c8c58240cf82ba0c04219917b10fa1d2436182e10d424ae43058fd921ee130c2ed87630776042416e8141027e01440338063019e2afc51c8fef26860cc41999408819f02fc350830125720b742af8fd90986182c8bd8881105e18d436180cf203a3fbc9a180cb0b2a0cc41998efd0cae50242d883ad1db62baa067c6a106024ae416e81091fb2130c305917b10fa1d2487b8881105e1f9c70186350d861c0c51f9129019e28f21ddc30122f621f43df8881105e18d413782e503b6231c079d01d221a441a067c4fb0dda0fcc77383970aa6155432b87f30776169c2d2803900f60d043e987a10e7e1e443a780cf029a11bc079476385c210cc18084cf1239176e17084d7877e2242267c6a10ec50b8601d815d060210cc8bd8881105e18d457884cf135a135c52482e102124e8c564860d07e643cc32b934d16090b8601d8a49135a0c048bd887d0f7e2204797826f24c60b841728a0305f6176c0f3941b0f8e1e6c58244d789aa0574180917b10fa1efc43f881f0f7222043de863500761b0c13786a525aa4d8415482a70dd62c1458681930c52135c08493a322522b2457283f3072e13ec71844d7860209bc93182e51406076c128864f09ad133e01d8af109aa0574180843322f6220441786350e06077c7b8860f0e4621645248b050212050409f80510192133c564944300be44b40c144cf8c1e20bc3f3933707e60e5c2a98657077a0eec2d284cf06821f6440e479b8f361a8c87c859f1e32159a376c61726ed1ba616582cd2891128630b84a089af4f0c11d4433886600ec18086c309ae2bec57b9471077e0bcc4d18a4104c226c480e940d110216542d589fb10724ab226bc03b0d861b9426b8b13201651c41df82f313522914525901d10fe165484244d782ba1c9436182d90542187426b83fb0d423c0c43f881f11224fb43748595106e0c72219c4d70866246c24a803b06021b0c13786ed1036153c3518b2f162626a45638611201a51a4500888107363cc2597c54f060209bc3818b2f0c2240f4440887f10fa3cbc59087bf0e923f5c261849d24c60b940ed911d25de4c0c4f4511d932251544b3503d82ba209c273944712092cbe4d68ac927be40f240dcac31602269426f840500ce433c98a46ed87321bb42a786a30c26128440d8b12894313248198f730baa12844358e031c6a4c0240dc9ad0c46518c440887f1e62207c50194150dd11bb67678b0488671bb459786a30a9e0c04361826f0e060fec781887f10fa1ee440f8b210e923f5c266881b100a0aa437586e901d610cc1be84729e070c04781503d935a2b2420293148ddb00ec26b83010d8609bc3818b2f0a9e1a8c30986ed15f62bdc57389a31362220443f887d1e5e2c843a4841b1ee6130c7cd93c513f51bb61fd86ed12413e6e0f18f31072a5022376c3010d864b6c309854f06023c0c4408f9b112222b446382610dd93e6e1cb8f309e071b0c4d84b2f80760b6426b872505422c145808af3134a51c40ae826127da0bcc521831d0ddb0b34a2744d7877e0fee01d8924877f0bd4a38403b860200ec8bd88830e9621fc40f87b909ae09bc37684ed165e1acc3128faf077e3cf426183fb08da2af476582a125924d842ca943515892cbe01d888512391d8e36192e68ddb390c37647238d460c048bd887d0f7e220431a860f25791bb6180803b22f621fc40f86c31236138438f87210d3e1ad431692e50b3e4cb47b88a428077390c01d462ba03a1654374403b89ae0c04361826f0e061bb4276882710fe1ee440f803b0ec6153c3518b210842107c20e8b2f158e18ac79e84e325021a14522872325920a9c7cd89a90b2a064c4a980670b2216348b98e2b8bf20f6a597c4d709da209c43e87bf10fe207c3dc83010d8609bc9fd8f6909864ac4964810d00161654a3289e88ec73da4561403b89ae1bb4276882710fa1efc764887f103e1ee444087e70602) (ReplayFast.packedGroup 6 0x43ce26a90e982ba1522860c6b1124519ce3448687030a19ca852c54f05ea43044398f42a10f18d4396508589b2141a840c09d082540ce033868b0d121a1c34293d121a60e1c14982cd206511be2cb846ea0cb4dcc32b504d814a410e0769228a0830a4c948503d8d9250ea819ce97041d1ade35b891ca03b0c4c79941858c5e06122e8c38503a617420c2c18524fd09ce13987428ce7061433950198c92445280bc6510e6d402e22484648b03182c2c091350e213fbe046806c9f0f190427c872696230c347fd4b0b8d7a44149ff4b0996022c245884aff95fe2c2a3a8c6490da23e1a2d4c7510b513fb61c183629fcf09849f14f9b898a3acc826872b102a19eca374f878c3a16ec90a8f4f0ae63a543324f71809a4cfa79fc0b31e5b01140924f29a126335a78cc31124053c561c792169e1b136c39044f189e21b1c779486d87ea182c293886d0e213c0e2ca88849dd7131c7eb4ee7871e3e720f3c47d03cd19d633a87109dc300d40354edb81c6037436a87e29cff1ab438d4e658296296c8d94e638dea110c34e4ad980f24b0c56c91ce9c630a141774dfb9bf63c325fac0cd02752cbe80c82f702f250b44384af18a9604d42a14ac9902a4ec2562c41d09ea3a92561d2ff1e5a3f5a412c8250a4d179631085e49497028c3aa4a3b873220ea51cc61527b527c62ab93fc93630ddc9bf49ad8e12398a4d2c07b2529032630e80c893271b1ca304971861e43a2466c4fd210d221630a904290f705ac8fd485f8d4e451a42cc6a32209215612894749063185482181791061209e3108666903b03b43aa481b8b322d2a3f9c26f282e0eb23e9d1150d2612e23d3c5011dd51e6e1308f588ec719ac39fc2cb28f11c8e1c7928a8ddb0e342084681877617ac38f86850e6919ce0ae84df00ce18bc9988141015a4e82319c6d7272d18ae0d194588bcb101433545e389fe453a2edc2f11389128601684a08bab192498a45af89860c4c9fb45698e1213649ee4555804a10422a9c0291fd9135e4178496899f18242cf912b2246125a250c0250825125e31b83f50cad11be319865688670bfc4e9442b807242621fdcfd7226a4b721dfc33b0b2a3e1a1ddc4e10e410eb61378f3e874f1384394434b8a02446a198c0a320c90b7e0f182de85f7183477342e18c6e0fd49a841e78a961b6422f83811e95076e0f581ae833b0cbc1a5417d8c46192c8c2410d87ea1972085c6350cad03ce320933681971c242ac864f1cc9002e00583fa8193191c9af40a9898e132c4c9400b8016135a01dc6111349002e35080c906021b0c07980cb098600ec315800b0c2e05f2005c0cb28e20bcc00584d9147100ee42f885d0e92380c840400b819651c417980c90a2200ec272900d139628fc13786c306024ebc43f87b9103e1a8406584c30baa498c05480c9021a13b48a0841f0015032e35080c906021b0c08580f301961b0c0ce81e705c23fbca0d934306660e9ca0481db03c6441c13089f085c3079ca3882a985e623120f3c19d01e6032ca3882f30d8607bc1d1806703ce078c9319409021210ac0a193a301fa03320f3d00d0e1218a49f089d0833b03cca3882f3033a2afc0f78a3e833b03cc065947105e603242768827110220e40ce8a39158e4074a0d85ab0b2a27a47868ac4833b07bc46340f38d42032418086c3123a18440ce86c306020324350891d0c22079c48e86110a9e032c35080c900760c04361826f0e060aa417084f3104e03cc440887f10aa3e6a079c6c3060200ec064891d0d42032c15482e10c2203cc2888725104e220479792cb158e27a4311864b03d20854108806302e606042b392fb0b2a166494d8ac508220e04890850c85c31a843088511046205f2154c2a907463f9c97a8387069a0ccca0481db03c64b2c77042a98c5e019c80683010c22033c2a782a9275e22047978f31072a0f6c2b48aec8553033c4fc410b8c2e0672079d47105e61a8406483010d86042c30880f303cf130c0be40f3860203cc0cec4cb02fb13cc81940f3860205f451c806707463f9c97a8387069a005c19980f3211905f60678a3e821751c417988cc81e7076ca0440cf89da131c81940cba8e20bcc35080c906021b0c31a917b0c163f64440887f0986131c265882f103e032c87f85950c6a033c80e83ad15862ba40f183a31fce4bd4a04838708520d32067ca3f1472290c3848fe70c5e0fbc78a865d0bf6090c77040cba2f621fc40f90f30a3e44aa064c03b060210cc8bd887d0e920324065926715f5032e064803b15f6032c06483bf1345032e01d80c915f60c0421986a122f6032406584cf1fb2130c3058881105e18d4067810915ce2904579862901e617ec301887a819f0c04219826f22f60324267860b10fa1efc440882f0c6a0b940ed8a4101e62bca065c26f0d860c0435084331fb2182c95c80c90c6a032c16e849d092e153c5208e7f03de2bca065c26f0d860c0435084a10866182c064917b10fa1efc440882f0c6a498c17281db019603cc1dd40cb939e403451d40c984de1b0c180843322f621fc3dc881f0f6a1c0c0ae80cf033a0424086810b01921a9496a8f7102f903260f380cf060210cc8bd88810c6a00ec06480cb0ce626b41cd90c0819703240f380cf033a042c086815d04de1b0c180843322f621fc440863500761c0c4d6930b06622c82064c1e7033a)))) (q (q (q (ReplayFast.packedGroup 6 0x3c125a9c5570ab24dea5a6cb4d0b3e165c5a94b4d8aae15647748b4ca25b195461b5125839e062a891c17913811eae0bc8c10840f09b435581df02f2081c3d5828c98bb302c2b08c5c87b317f42ab85ed0ab60e1c1ec834ea23b02cc8e551098722172a883c38d082d44162ff9048a1ff0e3c33e4a6994d229742cc8a62a06b078481a50c18a021ce2852c0ed02913c8e1c68f229a6b182c7664c9f9a6a327c1008d3ea11f378c67083e31be5411e6ad8de30a3a37ca820cd5b1bd614946f150339ada08046584fdb8a4614846ef4dd7883a3f6a671cde51bae0f84671501f8daa124a80ec59711f5404e30c91049fbb03ac84c4fc78156407a7c8c095013a43927a1c11f10cd3ce69db85f92271214e42986b49e6303e482742298c7e08a233bc2f503be0c0c32186769deb07541334ec780da3e9c8094eaf87020d8a35ac6cb0d693a7e3849385098138360f087090846140c36c8ec7276d1fce36687f29647153c9e74b1180be0f6a57bc86b0e2d1d363a682e28cfb15642ab85cc8cef19f457b8677211d2bde75786710cf92a7618091509523182c389483f8d924492114c2ff075a066479c82288fb7182c96646c783b20b5a177c1d303150a0e14181f705dd1ade33d872e8d6b18f474f46b1883a13dc3638e0c85cf192417346739fba12a22f1c70926ad17762e98fc722ce1c4a2e8c1e1229516be5928b2289af164c2e8858c85bf3c4416f44218c923bd21cfcac5153107861cf89210842178c35b912316220784342901d1236184437e854f098e3f5c43988f121fe22b2210cb1111e20e7c49086b10bc61a7c0f091230842430448c864927361194342873509ce245c2368f671b66241417a85dd11210e8e2cc8862873f1adc891861116220784860869f0b3e10841cf83a30ce62a6a1d1c4212246430435b859f0c220e8a1cfd1232182108435b859f0c220e7c1d1c4c709ae3f5a1cfc9190842448c86086b70b3e18441cf84d707450e7e35a842103c20e7c89190c10d6e167c308869f0b5e135e26b88728b5f3dd47eb85af15791ad621090c10d6e133e360846d099d10862f1891a873f448c86085e30d6e2c4435a8a910b3e18442108497109621243ed874922064bfc7eb8f43067605cc2618231098e0e7c17a89a10bd3019c3178f90884318dc2cf86110dfa153c5738a9d13f60e6c21090ff03c6429441f85e9158221cc4d188490fb63f5c03386572206130c98d4a91a246430435b859f0bc6184454886371e620e8c439882f092e196432b89fb048a0fbc86989a287470e8c89190c10bc61adc30881e10d3e3f5c7a184c305ea49a457b903313452bde2cf849710961f6c40f910315ee0cec9e8899e9e631adc86091230bc62a4448284218c223cc421089fb10921d2480350199fae05cc4398f2f25fd2a4689190c10d6e167c2f186111622078434f8a9d0ce7125c2cf884b1092207c3a48af71eea3f5c54c93d31521178e0f086850bc6406448c81e10bc64f241a586851c8a1adc89186110dfa2c44860854f0d3e0e6c47888ad122e236c0f186450d82107413787588bc71a140f08e45115a078435b91230c222c44860868b0c8a24844788f31120a178c48c839b214a19cc4484f318a9e2a0c42384209c67047c82d4b11962207860f0892695ef1b0471944218c6e108255fc623256d2a0e381940e94ef0e8c26883d28f8f188c8a946e99b1615846b144b989aa38ea1cec3111d6d0e56326913a835706ac99e42f992020c0c45e42738b2a0be20f0c1e109e6078427390c10d7a1adc2a7868b0972448c30886e904e622b432183031d5e220443e8f310e920e541ce8fd684e71ba413993d711e109ce13986e9923213e40f042739236430434588db001609ca25cc2bd0971179e54e800b150512e625c902511e112e6860849b8016236a210c59f269d09ce13988f0883f246427b8916873f2a6c2638a9c873b130c25c42f98c8e44fa139c4d5023e4ecc9be42718d161a1488441e582ba441c19341e18d3e1adc86081e104e2079415e800b25d22a12138c1e10d3e430488e82710d7a0794395887f103e1ba448d427184e2098444841e183c223c2138c1e111e2430489186b70d7a0bd47a1886b1c061cac0f2c2bd2619078689190c10d7a1adc0f08fd710d6380c39386432259078686086b7223a1af481291351faa07b417e872b110207844fd81e5208228020f2c635208e4bb431789e883c344d434693c70d6e430435e91351faa0bf4395887d0e923d0c764888110fe4bc4084926f03da0b6488e81e10c5e411ca10818515ed078632181fb21821adc30886bd0dfe153c35a82890d3e08c40f08abf25da410457641e189920be43e38a7703c220ec24d839d073e2c84138827283c3179c0f081e50956107c2108742a26b224489a914189863f0a89ac919204a430435b86110d7a1bfc2a788ad0c8607743939375110144ae31a8643140141d635e93ff20ea44aa88ed0c10d7a4474a00512da04a22b288ed11d21821adc35a887d0e92249447890071fae24142638dff1231447688e887d0e92430435b9123200e3f5c7a18905098e0bd448c90331121448e35a8924a23b4304886c6bd2801410634586890d0e1a148205107857a0c72882c1dd107d410613090410ec543fe0f1937495f3131c57c47638c4609843b150f9861a3cca7c4c4051f11) (ReplayFast.packedGroup 6 0x1c744de82511515287e5a682cf0e3215742ab82d3031a1a242f6871d137a17fc34c8559143e0c7c7078c4f05e6407455a4a8b931e313a50fc5ff0bda08445a98a1f05ee3092544c9bd16ad29d60cc8b58943f09145a94a178aae156450f8a210b2e285a531c6991f99274e0bb86890d221be44e98c90945b28b45f4481b969a155c2ac895710362d4252eca5d06fa0dec6384a5da0fa31fa529c5570ab6464a51bc5570ab613641a74a2d97be15f45f949bf937e3242511c5590aba45ba4f3cc590ac230124e9c5570ab22c3c58349bf984615f463749bd8aae15648a949b9992231842b08c1090632f9c5f947bb975e46a45ed4431a3522f320bbc1770f760b3c8cc85ff0bda1a2438e8211054610c462747ab9696448c53344318aae26f2151c5ff0d3245920bbc83103b21eec16791990aae15647ce8fab071e0da43d585110dee1b944bb855d036617fc34c85ed0d120c7c1928e0f0e3a26e41518c1d18362fec60b8bdf182a03c40438bf904a210c4219817714460bfc55d4433886628da0bbc2f3156a05dc6454431951e28b41798a7485471a242f6871d0d3217fc70789770aae15641518a8915162a3c5168a750c121a9c13682f317fe31040dd843085471a242f6871d0aae15644df8b49169e29740ca860b0d520a8a4dfc6890bda1c744df86ab0d4e29aa4dfc6090a9a130c34485ed0e3a26fc0ca82a2937f1a642ff8e0f0ab22d5453188fb04d62cbc17989bf187a094417f8a1e85471a242f6871d0d3217fc7078511033227141518c6518ce2fa40789258938b155c5118a6b157609448a842a383321a642ff8e0f0546263c12889e705e6274a151cc3d054610c24dcc6890bda1c744bb85570ab22d445a58a8d14ce40145ab8ab70d560bcc3088c151882065421848318f7620c416a826521dd20c63d585f50bda1eec335840d10330b5487747ab90620bf42ab8819167e1eac3dd85950bfe17b4167831f061646645298aaf0422453c4dc48318bea1eac2ff855912ee15740ec81b3047220645438557167e1eec2ca86990bda1a24167825114a61c7470789b904d61aac5a2898f106120663d587bb0dee15644bb855d03b206cc2fa85ff0aae0b5440c831f064208ec8ca8091071e43bc7ce48198ab225dc2ae81d9036617d42ff85570472271412c8ee68f571eec2ac89770aba07640d987ab059e466455389c5071e2d0c40c913518ad20662ab8a171032304289ac5570ab20e3c7ce8663043e30da5a1c55912ee15740ec81b318452a9e4bb86990aae15645a18b3f141a2a1c5298199182e2fec17f8179155e3f8c4dc47ab8f7616544bb85ff0aae17b434482cf063e466438e82110f562a9c59f8a8714a62d144dc826b0d560bdc4184aa78f760b3c8cc83210dee15644bb855d03b206cc2ab8aa7232a308c608838f0332206450b4aa792ee155c54487bb0bfe17b4167831f233228b41088c1102f226023d5c5570ab22d2453187ab137d02660ec85570ab23e7404c91fa938b1eec16791990dee17fc34c85570bda1a248ca83250e3a383c1088c4f137b2fe4608481993a605e471f881912d51eee2ac85570b8e076487f89770b9a00b416b91450722472c2ae81b30bea17fc34c85ed0d124c543358ef105de090c192831f053e465470787bb0a9a130c26f8139137a2b2c61f8c03138a08145aa8a8f144606645b349c5987e270e17a8aa6937b25dc2ab8559138a270c4de89bf12d60fec4c047bb928e26e45a18aaf141a2a1c35f826f03be18fc0cc82ff0f7525de89a89770d123bfa8a7c88527f20cb28a3c3910cf941c60ec90fe8cfb075c33e4e998aae15748924c03980e2d941d98c0294d32f840ff8be292ef25dc0ec91350bfe155c2f68559058a0af42e690ff167600a41c28e99209229a44c78c4318823bc41f08071171129a615e8a6b167644d42ff85571d3241248a7497794d225dc8a382bd20e2312a8a3ca690bfe451c15e8c4b2092263a8a3d1350bfe17b415e8261167608424bbca69226a17fc34c855718960af459d8c0f12ee04b41768e9917f3263c8a38a6a931f263c5fc4e998bfe17b474c498f85ee0bd451b497794d22cec6078c4b0bfe17b45bc8217040a27144bb9049131d41c659d907114d5472e2ab855903b2472a8fdc5f50bda19aa61fcb6b187e0ecc62151cb871617321ecc5570ab621a41a784df07b1470610a818aa30b08845ef5167872219f28a7d151157544162ac855d04c609640d84c198aae306455d9147229d30662ab8e1705ee21ac5ff8e3502f20cb455a43638ab2156c226836296b32fec2b08c18963312c42854ab99e3e0e343324a6994d216542f691350bea199a534cb59226a155c2ac8243058a0af41308a69220a2ae44de82f7189d2ae655c859911f62c644df4ab993862ae458cc2f7040d2c3e58785991631459693e82ec96b3155c5a7855916aa16641628b5897cf2f9c5ee5153a63a2d3a8a8d147138a453e1788bfea29717b48e05147969e05e44e247198aae156438c5135a26a256a588c5fd0bda2c4289ac2c522693ba62ae855b1dd11c6652e859714c511de6328c5907662dba218cc43188a1bf4288854d17c6130c04380f10e3211dc438843122c90a3613682f3051944fe2f68689026e1c6a89dcc11186e08045bd5139839a3a4a2e5c029004e172a89ac9f1169b15645a64ee9a2fa)) (q (ReplayFast.packedGroup 6 0x2974544843b076e28b41ed8acc969f020c63c4ab598f21a4434b8535157e119a400cb7b01061a4434b880108c62afc63c480196f6020403b89bd00422ad45ae8b5f16c220045d885390a7e2d3c55e8bbe96c300842ac8bed171e30b429c853f14ba2a245a78c7b20f60edc5664b5f80420cec2fe85ed07b614fc5fb48018a22020403b89bd0036007c0108b5f17062f845f48a5d15120cac21c8a2d06ae1f74400847296bf008429c853f169e2af46444b5d956a14445bd8077010626f4010833b0bfa17b41eb8beb177631945c68c7108722d7c2998b5d18e92d7e0108c73157b0edc55e4b5d803e01d45ad8f8117a52d6e21b856a96ab2a2c587c38123392ad62ac855b06cd26f600f802100fe01e44de8ab523622d6c52e8a8916f22d9c55f8b6f065615f45878b5f253e2d840538b5516ba0d5c3cb91a096bb2afc5b7842f087610e45bb8b730a6a0e34080848a96ab2ad403f8b0f16be007c8d8807916b626f45448b6714ba2de455f8b6f0afa0084195807516ba2d5421c8b7316b30e349554b55a47a309a587c07f156a01e45ad911d156a01fc4de807916b62a245b391b114ba2de455f8b6f0afa17fc34c855916c22dac17688fb05b62db41178f6a956b01e455a8b9286630a2c1984abf8ab2156c93b4ab5807a3c044de4a5d871e2d624decc19212626f252cd0572435294e1b68ef694470dc477b48698ee61e440a642afa6c6031a010cc61257e31845aa85570ab2157452e81b9004231fc7d581c5037e062c6168c1d20e62a2451182af24e606c2010cc61156a155c2ad8bab00410f662ab855d182641cc79a402194ba2f240df8a5918c22ad4529886907b2306c292802087b321a452c8a5d1792070c0dc81c5157e00746308ab514a6051c5ab919507b12afe2ff85570bda15748e08bfc87b315642ae81b10436288c1508c6115120f645cc8b6517662e147708e2323650f662ab855d0316472455f83d9161d0086010801d0372155c2ae8b9b16ce3cd459d818b051207ec61e4bc994b22974010801d0372318455a8a5310d2155c2ae91ad175a2f2459d818b051207ec7738b79187b42c49064bc9804200744348f3514460a841598e651785296652e8c61156a294c4348557235e45cc79a812f14460acc7d58bc9235a29625e4d1af1e6a288c159801d0372070c61e8c5917662f2429292189f5731fc0e18c0894bb29746404f559d120af47e34a5d98c22ad45298869028e465452e4efda4ae1d3a52ecc61156a294c43485570ab63bf455a8c6114a6297443480f10ea61e4c0a988689dfb2eac8d84ee798c22ad42ab855b17553b5605287549d5f10bc2834e93838a07048d78c0e8007000c0cd4c7783b23bf2637c5f50bfe15642ae81cb036206cc73382af013a3f0262cc5590aba46bc79a8c05036610e41598bb2987b070c8d78c06956b31842ab855b246a2ad25e0c52102a52ad66308bc115693066042807f16d12ef607880e917792ad643481470a9a21a48cd85f50bda3d544a38665156a324260bc1b91d263cd25fcd367239d298657a859915e529665ec8c7717864d4c63f91cd18d928de2ac8a5914c2206c2cf8a5e8ad7029c25140c197ca2f745448bdf01422e5c5d882a50ad62f8c3b880c090d321a451b8bf696a307647384a3798c24afc6308b5518c22fe45c98b5102ba28da530c55914c2296251bc08d00e23e043488a371c8a142a5a8c15d0bda17d43328f5519222d445874bf99782318251bca371e0921a66308869070e15647428c6f07c231e25edc4f312692f061c388689497039c5254bb9893210ec84c4b598aae15643318ed496af0acc5114b558aae156c91a4b53992244b463c4b1b89e62c6a5a8cc79191e14646404b4f97822d3c21a843717712d3e633843b17792d3607b904e969702cc8c147698ed201521b1c38306c52d263bd9432968b241449284c912312d0e03f92189337266c0548994960f17f42f68689160d2cfe8448b0c967317b4344871a961f2ad44a34b0782660f6c38d82308bb71dec2ed4abb871a122a55cc38d236d2ad62ab855916712a9e05591e6951f145c9614a8b8ab2156c7574a89839208b47494a6b806e020402a40c185160302533c2a12365298e03b8ee0943f021c0a549d3837e1d3a4e2c3690cfa316a4e0c5ed0d124c924dec079010a2e1a4c7c5f50bda44144c791390ccd263e4bb85ed106e3bc40e690fe92ef0b14511481b8b32165c4ab47ab8ab215740e481b28d07077c341471980f201ac3b385db8f1e0522103c98f1576176c535417782ee32444bb8a2302ee17d42ff85570bda156438c8207137a199c40d8b51151a0b3c0cc8b3b17f608443d549bd840e1c644bb85ff0d321564121831f1c1e26f45a88a8d156e1b36366863f05fe4c424dec9d3020e17b40bb85f51571081e38c89d3020e05dc2fa85ed137a075410382cf10361994132838d0061081e34c85ff063e383c0ea82430d1217b438e89d3020e25dc2ab91b9138a0b5c50f8b4b14422adc533825105e6081c4e04a1f8bda274c0bb85f50cca099450bc38d1c7d26f638c86890bda1c740bb85f50bfe155c2ae866710362a2451082d3059e298c0c68a67156e084417987ab17fd1c6634485ed0e3a25dc51185f50bfe155c2ae8653169a0b4c167818d0e32287c50b8a63137a08e410882fd18322d4a4dec6890bda) (ReplayFast.packedGroup 6 0xa6a629c1e11ca503ce37f80f290ef1aa443b4c3d8e024dd2617c61d25651d5e352875698571a8c8804c2983c2449a60ec32f24652626306935c83af0e440eb898896cb0ecc3a9875f00ae00145b24c1985663e7a529c08714a530261d98b86980b30146d28e431ed230246b4930f03fe362499d800d145e0a2c9c68cf4981306440c78027039e003c6c48069195530166d28e4322d638a40c7930f02620ba4175868d17f317cc38e4bf1857602dc9844be9823e12b470c47b1a7fe3d14881419f837a1ec40cf4be78d0a1a2c2314be58a3e353a5e9c89b06aa224a5e6c1f7250d2f2622490009787246c48b846d12452f060788bc0976b078474447e381f2477485680dd01c6116c3f14b6d80422db41d98c528fe316dc3f84a6b840629aa5d9cf5700e201bc20b8411008e192c9444bab97b624d42758940974f10ec90c4b9b80f22fe21a0c32b06d60d025ccc1d1053245248714b97820203340f090e30712123c91786f1249e0ccc14e4b9382020e24249848b0dea1bc437b9245053a438c212924e9723041429b849309161bc4922843f05392e3e01480270b9d2e36360863706aa166c2bfc57f0fdf1fbc1f34b8b8d421aa45234059840a01625c3c07f24352e161b9837b1b8d2e061cb863707cd0a360bc86ab10e21ed4146433d86ea0cf2470c94911c20c0447b427b83c209ec14f4b7f81d6034a5bcc20f042a05a40c64b739c8e3f2a2dac5b50cc92dbe994832696cb0ecc1b98fb296c31cdc5afc5eb0bf6085a1d6c3ad1e22381a5aec6a905e650e25acc6a928512d5617f92cc8f670cb40bc8e350f652d3e36d83110e6d2c9e222848a8453078c11446b583321ad2588c61f0c92199a587cd63194a08146c34ae583c2389a571c4c528de19ec7054adf8d5a412a566c303207d2b0e7798ea928512af6417810a951318d432c4a658da616cc37c4a498c3a15da516c6350c16450a4f3c7ab1d52401a418c1791585200633d8ef28fc313b49ff47ab89e644323d4c4f30c82450a3b4c52f0e691a0e26d862b8d5a1c7a1bfc6190d050cc601a80770ed23b82125c36108cd088644282f10f51086623e925a833b0dfc0ce419f8442092a06ace850c563ef2060c65506f60932028c3ef0a85007618890c0803726f401086970d32155c2ae8689003a006c5d8813302522e5405e8bb704322e0403d8051176a2f0c8398bb31ca620c2028c01b00fa01ec5dd8a5d1769006e00e801b137a04cc5fb401b803a26f400d812900a22f8403d9093170501464de8be3172e0074010833b0d32155c2ae868920e603045ee829f0f562e0a00dc051003a26f403a86970d3202f410c801b170601f403d8beb16b22f8200dc6970d3202f4028801d003617f42ab855d020a04dc89f84bf01aa01f403d819f0a820e34245842f0fc241cc4008ba9188e0cc4605480180420cec1188b111d811f865e68b9d014e426a06ac6990bfe0bb434b85fd026e12fc08282190aae15745bf80d520e62e1c5328541071a122c21791d681ab086409b8b91171244fc34c855d0ab61a2472989e680a300742fe86970bfe1a642ab855d0ab61a2406a907301821f8405e8801026e44fc72984bf05da01445bf8b911712279e5c2828b145e28fc524801905ea132402e805f1321014634c801d01aa03043f088010d2e17f409b84bf0d1215742ab90731ca644fc010807d033e29740288c7f174e302462288318ac246d20cfc6970bfa12fc010833b0bda0f4c5a28c7280a3157400e855720e600840288ab5151629740cf8b99235649545d6419f80420cec2ab819f18da310460289e72369067e0518439033d20064de801b17da2e5c5c180a300fa030c5f58771156a2a2c3bd817b17d11f862ae855720e6008419d8689137a1a640948b9717ba2e0c5f1829f0f570a2c03e8a4317d6297441840c18aba00742ab9073137a006c03a86970d32086405e81291f4e08bc06040d58d2e1a2400e8051137a1a642f680d517c22fb45cb807b0112028c5c18beb157e086455a8be9017a046421c81310e36067a06ac01d0bfa1a5c34c8137025244fc25f80bd043203543d58b8f08721f823d5c42f00fa01ec6158c2d151610e461440d5803e1eac3f0807d00f630ac55a80d48fc32e1c5c58b5514c91eae34b801d00a2007c348835308c6035403d8b7f01462e3c044819e843315742ad9028833f006c00f80210aae4334571887916fa2b9456f84c50c261a8c3888ebd26e103566168b9d185e028c43c8ae5098e2b7a00ec9bd003600842ff85ed16f6020410c8801156a2a2c00e8c2917c22ed4616843901aa04d45ce821501464334029899e81ab008419d85fd0bda0f6c55e8c2e803b200410c8ab515162dec03b89bd00ea008419d85570ab2297400e82a10f560c945d88b8317da2fcc5ef8a2d17d20a9421c8be5164e08bc5f38fa7235e04ea00ecb7b00ee26f400e8a89064a2e0a00ec80114ba086455a8a8b137a006c00f801d00422b341928bed17be28b45f4832b08720d5c06a87e1000e067a566c9bd064a2ec255ac6910d2e2c3c2314801969e2dea10ccb7b010631e44008075071a2ad40828acd082e08642fa85ed21de199a566cab5100204141c689891e3e432a55ac9bd17ed20065bd808100ee020c4de8021067617f42f6855910022ad45a78541151614ec29a8bb117062f845f48bef17e2))) (q (q (ReplayFast.packedGroup 6 0x130c14887c31c921b4496f8f8f0df24ccc18f85070b2a027c72d85b90b26118c20d84a71026205c797882f0f8a178417288990cb625244c2465b859e014c3568f3d15be0c2c4b742e5881e220c32d879f03be0cb4172826f144d196e819865a9107239c802888303be0b922f0c5e10c6e239c80282e511051f0e720850b0b111ed620e899e8b131ab47c286ad0e3e04ac89e86ad1e7a103c38e85eb04ae390c1678adf05a6064416a82c500a617cc2f6871f0e0a3b6c4e387b5126a16bc4c98d470daa1f0c7a6831f0262118471f8589013e1a6c022817120ed1ed672186ad1e7a44f420782cf15be0b4c0c8871f025e35742d0913d0d5a3cf420782cf00a6232c18589450f69271e356871d0bd6095c356871d0bda1c1416282d51db6117c72182cf15be0b4c0c8871f025e16bc4e38d5c8f670bc43d949c788be16bc89e86ad1e7a103c16789c7119616862d08de4938f16bc89e86ad1e7a103c029830b0f6a16844a2c3f31289269e96784a9147d25ae1028561113121160d982408f8300a4017826684ab34a469686551a61014e7218adf00a60b3c312405384aa0bf416286ad0e3e1a0c38e85eb25be181c2f98e431e7a44f456f84331232247448282fd059e248449388db1122231c1fc826b0602014c47844338d5a1f0438f425585aa1ab438e82fd08660b1438f868309c217ac96f85f30bda1c144b58edb04aa08b41938159108a38fa3e1c6d50f85095627385eb25be45e412a85af0daa120437c83851cad264e28e851b1bbd25ae16a82fd25be08e412a8edb108b139c2d786d509021f0e9d386f88f3f23dc47783f911f910ce16282cf08660a4446d8305115910ce356871d0bd60bf496f8adf1c862114219896b0f3e1f0a4b5c2f112d510ce2198a2692d73f944b5484585fa4b7c422499193222abc54382ff141926464c889e5060a29c24c8c3030602276a422cd67108a259e395879f8f3e259639588d6908b22a43d689c712ca05e44ee47c38f861eb445447c3938e259417889d48f5b0c0445f479f860a240a395c30305fe23b22c9c6d30b2616341c28e3e8b7306d473386d30b72461c2c5462585a60642185cadf0e5621f43df830b065a223a185c72b11020c2c134826b0c4a1e7c1628a6c8f3f3cbc89e86ad0e5e3f3438e8e4314fa275c2f58a7917f233e453d462595be260c397897a8617259c1628625121a1cac4c888810f5a3cbc1448adf19f21e7c7218a7926de301418589ee8f3f1cac4408f2f132233e47218a928c4b1cac43f87b911023cbc89e86ad0da618943cf8a9515aa0a4439788850e3a29f42ca85eb0b1a064c15346258da61ab431285ad058a3b4a3cfc60f0da61cac440828915be1ab43e18a93052218d438e8c050bd60c2c4f7824503ba1e7a3e1c6d30e5621fc3dc88810f5a3cbc1448adf0d5a05e444285950e3a0b142f582d30b1a06440c988450f860a9c53689d7061635a2153c6c9054d1f0e1488a971c922782397c6ad16051cae4858967227a1cac3e1864109e6421c39786c9058a29f23e1c7c3132344f456347c395960fd431b8e4913d2183c19687c3105e3aaa395c72b052223ba395d13d1326190427990870e5e2a5456786bb0d921cac53e496795be26423d9c26d0f652526381861312ce269c1cb81e326b124ce58d894909de24ca58dc4f327591bb629d86ec8b5f2c942d74981805e00ac24545af963616bc598423384663d5c302496b93020bfc4b54fe586060c044b24fdf8d520bcc81e4877860621da7e5c16102be38fc877840b22a93846206840b1c7d35ae2118dc69a1f444c4094cf98b2e2212546c2cb0315292e5468a7f07f22a1a3dacdaf19f20a2c6b542919ffa249a029c39902f21aac2618e0f05d60a1408484a91026204416a8f2f0fce1ed406e8e11110a0ef414883770b46014c5258d0e97f31b4c79787ad110a40440e58193035e211417e916a96072fe4824438b805a3fd21a6d08316050cce1c583330699272601b810e886710cc18083051391076e0f481da9f8303ac1b7843908e53eae041921a9f371af427687269ec3136c7f24f45a43e0ecc86e4f11814e044270cc11f1c313c060b392fa8e5b155c357869c8e5709f43568f612091177e27686df0e561cb440a85de818307140604ab18202488a51ac07726ce298a4c5c30320c507ce0f9830b0479220e51a898b110a2ac236fc4ed11063b7a0e3c1c726d9088612282208087010c03441a5834a16dc36f4ee7871e1062770d2f103da09dc81b8629030e4ce275ec245265528ee3808a3a9ccb02748c08fa9082d398e18687b689e3182c83684f0995f025c2094c99993232cc21c8cae9ca712842a24e2984d6160a713c0af2645388e3598f848f3b029c08740c5a37e0a2c3ce87770189381e31190fa840332a41008d6690bb0a8c63a4757832e1d5c42e4dc78e0e4eea3e8c38d0fa1353e36a8e6296bb09b45ae4a8f80fe2a3a655c6fd202516be28885ae979b13b47cd41e78a02079a597c6a9165d012e0258bcc97274afc5c94b8187e62e0200ec6d9003908860ef822097b71c945ed45818d4216023f9c2ff0fe51a06270868084bb2b7c12e40c581ce03120b2c1bb02c9109e36c90c085030a042134c7583c23f7a14fc1e1053d1ae60f086b898c3078485946878d0e1a243458685053915a6313856898b317e4a13429b80fe) (ReplayFast.packedGroup 6 0x19546584cdb99b633c2671cb45199912461c6853507170e2c2484cdb9a0a195467d4cd3846233366f18d990caa37d2663cb451bc533161f9890488330e3420c4cc19df6044265fc6530ab2155c8848b52996b396469f4cada57e32721d2c3d500220e9493648219dd212dc4104ca38962139214bc0af052e062c34e80170859328664e81391285324e1888c92993b17b42fe83d287b717b42fe83da817b1a6434b80bc993702aca1e4c978d423522574c3f315d1208608e84b510421a721b8caaf06e2322a015c02f005532560148025091d173e1c885cf005700ac2474c939f7618cc9a5835f002e06ba619d10707ad309608382d6980b00bc86d4bfd9b2233341f28d8c842f17b42ff821697f313d47b64bdb8bda17fc10a4b85a3fe0edc8664b698be2400a5b2c5eb27d52cc62cf859b15a52c961c183648e5b1cb4319404780de003c023918e964719447ca472d888a1d12143c4a7050e1cb258dc88d05e62282587c0ed033d2c0e0768ef886e30ddc1b88dc495c7429474091f8957b03b476a4a918d522a42155c00f157905be0e582ab02dd28fe51f8ae295d7373c1b58dc895d30fd44854a4f8ca60fd45274a3f810a28fa571ca3f0112020464e4acf80224d02565c021041e2da46128c3312d62ff255ec013024902f605e8ec09527021c0748a92955f021c0a587930f2a1d4c5298b849537021c54949e9810a27a24eec9dd13d12a562ed91a093bb02244ee40c59a0e33b46a18d33018a34da4ebc9d724bd00163a9875f076e20d40028fb2894f129c0c7855d0d392a4e1b98c8a950f046c00c41c9839200c2540cd8f132710bc7de47d7a09e34a22d0c9930b410d0e1d9921f16ca1d7c2d187d7068529fe2f981f103d240b253ec1c3037e358253dc5f50e6d27be04389ee94f30dcc7a24a7185b636224efc7ad13bd29b65368de706e23742536c37b06da376251fca3f00fe021c6514a3f9936020c69d4a3b947628fc041807d192528fe64e8077198128ee03f808700f23252513c0e91469022e0458030941b3fc461049ef80f233724f4d07f197e33324f2c15702b600c24f0c5231b25211e4238656938f03b44e3404983ea012411d49dd80f633024edc16f1c9a0a7a4ebc0ed057127560068068934702144d149c781de039c68449a781d203c467549a380f63312157c0ed055d268604b8418818f03b415c80c6933f1abc712497d8ef6122c2178c2692df0e0c22680fb092125260829222928b1c1c3848508928717b42fe83d69197078414b869c918b082c99d4897839206ba449c27d270d220e46c830511550a9e0cc82a68eaf15442cd87568013318c00080091e8920fe66380c519a520b6416883f196a0ec4656483f87660ed46e6482d9b9632c41db8de290430ce4946481799a20f846c747fd99c60f8c1ef8cda84032c3c65082008fd70fd431b839b098e0f9c3f594288913212c24b40f389e6190430b82f503be122438b867901e621ca01ed08b007a3b0c3f4c33900311f4e20e87fd1589183604a8ef4877f103471f43b98c1a20bc3f383b9077e195a3e2cec31d691f0e2a385430f6b040c3d9c09b1e2918a60f485570c5218123cfce351c0609bc180883e8e5f131492846778c3219da35bc6030bf613fc3e946ad86f215aa1e4c097070e0f22355c0f115651a0e04e8663071e104a32dc0a3234117868c0847f1c791626082848a82df05bc0d944f79a460a946c144338a4a34b2185c2ff060629fa172c52519f50866047803083fb0c0c456410b839a00c2029c6830216390c49b81fd021610cc17280530d5a1c7489e87b315360a443978ee5127605e435585eb150227e44168edd15d62fe444041fd95be2254085c2e50d5a1c742f98adf0b120a4417582ed0d2a1a6c14281fd0216139c27684f7112e0864449410b95be44f42c4829103fa1cbc1858053021507f62f0854f05ca1ab438e858915be0b3c72190e7031e3b94148830b07321c0421980530c0e1c7c261913d02f2196c35b84e113f644ac50086df07f2421c3f483bd1ace22040fe8b228d6f0e6432181dd1476204c44086b70949196e35685891ffa0a4438f84ed09c224d22f0c58905ca1ab477282910616014c38f8e4315be226472184e10bc213b44a145e195e61b7c4fe881515c516262c485939c8624722c4c5890866014c3d988f082170e64356871d0c0e1c7c261897d09c21b242f084a51352268c3da8ef307f21b544408593105e11a47e4810a8bc3205436f89a28b132b7c4484433859e231a185c2cf00a61ab479e8e4106162312172c6ad1f0a0b941678a4108660b9408482cf00a61ab438f84c31e7a162427686df102a269a2c9c821210d10ce2c982e585ca10ca253c16b031d0b962f0865b15be390c1678625094e36dc356871f094e0b940978e431e7a4e5456f8131227a35c41458c9719ee42fc4b58d008cb714445ed44a78a22129c2f0c5110b130b9416786ad0e3a17b42f587050522249c36892df0622095c85d8507024a3efc73a42e59c82162456f86ad1e7a014c72182e50b260c2c4d08ae915ce1ecc54d84e700a61ab438e8607227a0a447fe850912761b541fc90870df222042ca8abc8b270b3c51f42e59c82162417284a78e4a142a172d13d1c821ab479e840f0e3e04ac2c484e71c860b3c56f82d303220b5416281310212014c38e86070bd6)) (q (ReplayFast.packedGroup 6 0x4352253c07d0112334211fc23f012e1522248c30d1d41010602084a713da12440a2473182ba1192253c03f1f9e2c947bc80410ca6119464a80710922129c14b8286894f514c9c08548892300fc7bc8041192a01c47e78b2524020a1a1c5c38d210108be1178f771c350a1e3fe828685a302040418d92852f0e3429d838a80830b3c02042879ba237941f28cdc8083194c01f825700820a5c1c48287020e122c26f8144852f17e42f5883f07ae14ec39842878bf217ac1438e39129230ca143c53d0a82433a020c03f20560c7c0208297007e3dfc7c7865305a2124404f810705a60a1c2428030850f1b4414b803f04ae17d438382d11f9e3dfc8158b25061a0c447c780530dea42ec2fd85eb042a1bdc329849109ca341457484b3133e2ff41439033094d124629d840e85a301040a242978276010601f8321205500fe020803f025a0a5c020803f025e0404168848f254e27a2168c297008200fc09780ad020203341688ab109160e961c683d485a31b4427f8535090a0f541d28cad108231d40924297807e01040568101019a0a5c097872908ca32547c084ff22ea194c2488a6c8557099c1934297808200fc096803f008202b408080cd03c21b44097870705564afc8cb8821055615742ac803f008202b408080cd0aae0b444c090e30dee465c95f812f0a0e14d414b42ab807e010438386d10e8614d427f82ab025e33146634743815a5094106829c88330b3c06642ab825e18aa14bc82d137226fc56940c58532453201fc743212648bc020874302621d0c06280410ca60a5c27f8537007e2a6c0158c95083233e41338cfb10ae3fdc6128389279a0aac817818b04f5106602082970a6a14dc28891f708312a6e01f80670e8500fe0208743007e031454d8c9500d1106620c8cb519b6482c32a4a9b852e13fc29a943119c60c7c14b853509fe3adc59292d314db2d146708de307c23752503c079241527b626f846493d30e241ea49818366215c0d847438e860a5e23280c580821c1c36880c509fe14d42428981007e27a409286f70dea0a5a4f4c0c51302121429b830d19f5260606287438a6e14bc0a247338042322c54d836b18c9031606286530e6338e488344b78996131450444b59416281c26489ec894f2264450888711122234445860916a9031637b80c4841b12d48b441ffa5e610b2062c041094e04c410680c506220c3471c89811c92129c61081ff0082194c2838495096a434c08c8cf9130239243a18b2507561b443838cb508321bd4167828717a633342918cdb01da054c3c887d50999083606283110e6638e44c08e49094e3084020803f00a607fc3838ca31a0a38040fd8507096a12dc08c8ee90e862c940da8339003207ac302820d196a106471f836915d2337466d8d93161e35f2062c9811c92129c61081ff0da201048fb8eb727de1cdc16281b509622c94062932f071233ea062ce39007e380419381fb118a2ba4062459d80ce1832253c507008207fc2588144852f42ec67b8b52818b0314536859d1bcd07fe020812903fe04ac4a483d483ff0c8402086d127de1cdc2fd85eb096212d40828707091625242b98129064a085437a82cf094e20b4100888e808301044f484ff0a6e14d42978b3702022b643988733170648b408087070ca600ac64a91751f72123c656838907aa019c7b48cf9155e1ae457f8e27052e07fa557c6270aee40bc0c48013264507fe6ce8db91ae607fc6ec4371955e322c1b88aea97071c1c656814100ca1bd471382d11cc12b664f48b37020214bc29a853700822e0c56c909325820f5256cc6531d6e173c90481010a220c9c0158c95091e0e241ea932f0e6e1a147d48aff00ce099c10d8ce51a62357c56c8d24970714bc29a85370ca64b7c32890cf00ce18341934b3793d214bc29b813e96473adc42b8b2293d3194c71c910708ca1b4471c898100821c1c3298e4913d2019c1338cbf0dea0b3c71f8e2707122cdc842813e966f0c8409b932f0e6d27a602089e90a0d29f60a48b37170d27be469888905ea230a4f4c4d91c3e0f549c7842907123fa24eed1851705275631782148cab349468a86551a39211632a8dc2907f17ac715441993d227720edc1db2216084a020c65308321244232802b192a13fc29b852f027e05040809093091e3eec1c883890f1a338c41f89d504ce33e499d88570ca2003c020884493ab082c9b5483f968a33b23c6c3a728622754066441980a6106427f85370a6a14bc0a086f719c607540298ce3012a39823a1cc931d6d167653e859d01d23be403c8cbb107e33222cecd191a2233a465e8d0d044e03b403c859c883338e46838e490e861e346848071092a194c20c8ae91aa234b468e8cdd13de03a4053803919820522684c6d1063e4fba3a1cd070ca638e420c898100a639243688707197e0c9c3998311245e041c37a82cf20f216e4682934b2496389c09f813b09ca308424a87429a0f0c9472485891f7626043c683911c72041492589490ca61064669849500e21d0a3c6c2c520011d0e12a8ae91b2634746e88cdd1b96029c01c832b02221e2c3c687430eda058c4d281b11af934161c48d01820e122a669c58900a60e442728cd299f733dc1934bd39b62364c6e88d6d03ff07fc5e949b5898a26d267cc31304cd08be1178e1a99ef02549554ced95fe37d2675cca51972) (ReplayFast.packedGroup 6 0x1bae35e91190dd5339e0df8a229497292c69887fc93bb27745f04bdb859236246ba822719a106de0db81ae97ab17cc79d4ab78a32365a0dbc7f1036d05b60b69392938f03fc36349a7934e271a525c6850d161182510c02117522f548d48c7a8883112c22049c7938e2f6c0758ce686170c2c4c88a4b07f22adc17f8a20890736540e28dec8903120c240803096f3470c5bc47eb89d61faa507c59b0b3e283a0cfc07b033d34c6804924a96f307b43168b6516d218122ecc62f16f1122675385d909112c562cd94291d7628fa561cd7d254a35ea502c6bd0d422b0a4d7cb15140a26ba58ec4f909f62c72307c59b0c1d29be31b859b20c910560ee839b0e02105433d867f1c12518a20ac39b0e023a9420a88130cf2384a4f1c61d0cd5266630c8e1292f73e44872840504cd0e7e54c89e314de214c1cf41f19332002c4bd41a983e206a2373c6a10dcd34b607c90ea9a4f398437c43ed844e0fb268cd10d1d52417a688c0311e3e1fc2028c4c300a1214e0cc88529a1b1abc37c460fa80a20a43074d099052195a562c39b1d3a2b12683c59f110934166d98d17086e36da2bfc3550afd262e3508fa520bd0f4e67783d290a3192c129931286070c0c4c5885099df17c42fc8664908b21146c44bdb934e271c6774943927e23d417988c8895b008419d8942841b12b425f40bb817608320c8c2930321232e5ed88cb041d2c4e19791f2918b07440c445bf8d323a6414f4417805a105a2c6c58d162516862d085be886710cc69346298c5207a48c545a18b4223122dfc5a11aad16f62df85bd006105a60b4912499f70e1c7e84ccb870e4c9a535cf570cc2197c7b2475d84061d7453549ef920227ba663cb65242a07aa58dcccb12492ab692080112465294610f81bd231928c612c9298936f02743318ee68ddf1bcc377869c918b357428c8d5084172314105800f2551240658d82f105ee24024c3ccc7123521662cf885892e725cc4db82f7130d25ce5288a3105ea25ca4dbc9b705e22ab21a7c351069e00bc8f24417804a105a67ccdeb1a4210e46ea49b5814e05ea054c0a9136a266a676d2971ff107ae1308623109e085486b81eb0319333e667895a99d339942074bf197e2256a667c8e7060223f2661c3f9110525964b2872b0f5a240a13ac1e104e92fc65f88956810b330c0428079199d330e69e807b198528161228a0493bf277c4544ce3812e380266ec46d13ed336e35386a91485334e1c38381067100ee30c803a9997132c48241a9835208ea664c2c3058200c2663c50d17f9331617c88899112230c17b888c91130bcc17a888893eb27d44ae4cbb97a608c265acc89190214845fb4be597ca32ea2e5c5cb1dcd3196632904097fb2ff465a4cbf8d161a4c37c4cbb997e32ec28d851d1bb532fe6a98d590a323532656d0ef0df12f966568be4997b102420180308aab00b42aa4cbb9bc214946f44cb59ab637ac28d8df2992736fc2908d4698cb3f6c6ab851f1aa12f966498be51aa92ff65fe8c64995b144c28b85151a95324e29085231bb931d604b804298cb35742908dee97fb144c28b8d5697e323f400588e6952f17c42fc866a93eb240400588ea861727d41858a9696e300841db83b116e12f4e010833b00ce0f6a5d9c32d1c2a41524f9c091176527ae3249312896f12dc4f584c713e51d3630c81df0e992e5e08093a897070e441c6866c874b0e241d24b5d80420ddc1b58c6c966f13647744b319baa43d46c04b2b91fa0c0c45c485b898e216a1e1c3c30cd5216e765871510d62034701885a963f23c44638905115a185c5ae498b9c2a262a576c26f286d16362638aec84573d4c115424b8b1a092a587d047161e354428b8de4961f14542918d5c95fb1b6439c47ad8f5a2bae18288a885930b2410f822319952ba6195836b06ad296e52d865a95bb0c4c2854ad98292034e3c787910ef628cc84f80d2952b03a40538a9495af029c8d04ad396722abe6448ee904612a6e03c814a95131a6c5f84a6da57e2e5a52cc70127151eb617f87ac8c1f183c75e4a3f8c16125a4d3c0ed134d0e861d093e490bf0e3474a463d8d7e217a2bfc63d0afd287e03f8efc818302240604a178dba4d12506c7091fc127ee3858e0493f31b74a1549e98c063c4a4dfc981123521164228dbc933f08c464449819232131c492494993f6280c26389f883a7074c0b848419fa2489423347fd8d0a4e922f3c9470bce2bf23a1c0391e211cc62918a1e8b9f020c52c40419662010220ccb2b09f213ec58f42579d623ae454442558bd617cc11c423f91521eb4453422f81223e9a020cadd15ad00fe01f804104ae04049538fcf047e08bc5928286847f095c2328041020200fc11f81330272514a11fc257008204042328511254e194c01f8fcf0b9e00ac675841928a632d451f812f04aa0c9c0a68311184a0a6411f44198e62095e01f82570bea1b440208707059e1bd47134297815a106211fc7911466080473e40418ca61ff411f89ed052e010401f8fcf164a424c143423f807e01043fe8743047e194c420945d220d210601f854908c91ff63fe8041012e285a3fec03f00823f3c59286d1141a0a1a3a1c03f0e860c8c81587308e871cc4020803f0ca6095c3a185eb0bf21ff409b815d12920f4a3fec041007e095c329874302ba04a42fc8137097a334a3a1c38d0a82))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31bc3f28a211e6a0efe00d83bf1df10a5e004805903aa008419d85fd0bda457c37b86910bea19941338e45052e2cdc24085af0a0a323a399c059015246e40338216848300842ab8c4f19222dec4b58c108153002402c81d5020e1f440548059237217b434480090e3a1bdc2fa866512ee0c7c79a824114422ad44de82c500121bdc010833b18b615642ad851108fa3fb4399824d01d240045ca42418bea17fc84582410c1902a602c80090dee17d43e38095071a14ec86c4095801217d402c82510dee1f1c16289772372085c04a8297192231e402f8a4f01510a5e004805903aa398202fcc4f175e0a2c608405980120164010833b00be32741c683db012e38fa02fc5ff0bda016402f83cd042a002437b8a608153008419d85570ab2295c52f8a2914ea274202fc05900420cec650800900b212b402f806502620b14054821385a61202054d0010179016600485f50bda01644ee8667235e1d74054838d1342084a054cb3b0eba17fc2f680590d1227748d782110bea199c38e869916a61da478282ed158e322414b80a914d22f72563c021132a2b4462383b118851da68d7812d04251d7602c89dd001204042ac855b0a2211f42428fed16ba1d746378c1317ee26f464580e9058a326c5e2475d801201644ee847d0eba15642ad8fed0a2217b42fa866700421eec5a982c512ee3f1c6098bf70e6603a45df8bbb07622b1a3aec5ed0bea199c34885fd0d2e04bc297853b0ed213043dd8b5302ee2c7409c8c4918622f5c5bb8e930eb9016659d800913ba17b42fa866700b20e346578144967727740048059071a17b42fa86670bfe14ec4d08a8a956b15742ad84e522fa04ea545c21514c3201c109405993ba01641678b3a80b32d4c2fa85ed0cd6155c02c8b0093bb1bdc004497581d22f121dfc0ed01d22e5214bc52318f109364de92c6842717fc2f6821300420cec2ab8d5c80b3008479b8c108013002407f8297049a05040048059012e03fc34886891e2a1be2126c00900b204e48d780ff0d22155c2ac86890df225d452e8f9d18de2ea461b865314c20efc78a80ab01222afc5d88b6b1df227741264995859e25ca1dfcf1501223d6a02cc009235e03fc1df8021067617b42ac855d0ab62654056934905120afc8b78a8b193a39fc0968ee9003208c40198c7318162dd46238c1f07660162545c009025e2652510c2170042155c603499580420cec2fe85ed14420f5c00491af077e465410b8a8b17d62f745b18be3076608144ca4a8b944200248d782170bda1a2438e85ff0d320bb48ca8c71077e26f4167897712e630545e88bff0376322a510c009077e008419d85ed02723274782899f9cfe267a177cc870a4231fa004ca8b196a2dc400483bf028a155c34886890df229742f68e7f0aba2d2c5108ab5173e2f4c1774b9f8bfe1a642f6829f04220a8c4b94a8b95162fda55acb9f177a028c5db4a8b8aae1a4434486f9001229744de8b71026235842ff85ed0aba08541778c3705aa25dc1628a611ce62ad45458b6b1df12ea64de8be101022d8a5d0c9bd1df12dc65b8813a973b49e42d74b718012025c218c9751c7d00261df8021067631c40048c9d232210c45108d5f16e22b02510c0211dd21b942f691831cfe02841188ba918f510c60048f0500420cec64e83bf0dca2884029823080130efc2188053001231f46518131095900261678053026200248e3927d12e510c61df86e50bea17fc34c843100a60b3c162831f05da465496f8ba1173a2644128897297131164071480780420cec2f6855d03a240b2218c7bb18e21b948ca82cf12ee2cec21888068f7726f45f5808917c10efe3dd86910aae156434486f912ea0efc7ce4b6b98ce00824e0cc4317120f8462047bb8f762704097854c938330b44e087bb0a220b3c2ff869905da46bc10b8e89176227bc5b5474f80421d3c6458a3317d62f1c91f8b6296d7008419d8be3187e2dac5a08bce985b1eec09c854c97bf2f740dd8bde97db30440dd8c2297a32f8c0788c448f7714443dd8bd0801331c43728021188a310c5b58009173d2ea66318ba88f77153409887ba977b1b940108c4518c62e7a3ddc6e50a2200843dd8c80973b00846228b9f23522f3a403cd610dca008477b8c8b100e11e45f6443180422984616843117392ec65de8bb098e300841b9837518e135868de91c49abf1b940108c7b18e62ea40048b7498ab0dcc0044bd1804232041ba86e50042320463c8baf00122dea5d0c6e5004231545d091a917a126be61b89af18ad32166428c730a3a2fba603cbdd17c62d8c4b58bf297632fb40758bb097f7306c0dd8c0694c307040de8bfa933b29844a3498388ca261a0f8c98303e226726aec9b9227622626acc5f50bda199c838866a9aab45e4a094d3b8c9234ea6a9cdbd0a4a36fa58ac6a1162935461318cbc93c727d44b046058c92278a1e1c62107861812697c2650bf617cc78f85bd0cca0e1c9f4495f9a5e1b0c364895e9a5f23a435e88ec886710cc6974d4d9b6a36cc28f8db09a9700b401782d69a931a348bb887a9a870f342074d3d879a462269dc66d21c219aa633c36b06ea319a4d7c9af03fa23c269bcc05184934ce324850a8fe722e44a987f311f934c644688a31116002c44f456f841e15bc10a4cc39cd60d8253dc6d914f6371a4b3c96711590c2e4708cc30615) (ReplayFast.packedGroup 6 0x6c774805f0012008419d80bd046102a61d98083243e1fd41ff405f82ba010600d8ee90082017c2f686890e3626fa020c01b17de02a402f800900420cec2ab85590aa640240bb8c87133a041c018924b071a31a46398c850656402c5df80e907e2327400d8c8717de26f42fa85ed008219a410b91af0315085e010837700360cec62e8c0b067e070c7d8418b8036155c951814482ef00248b341758b323c9c58241538036002458b8af91dd22bba054c01b00be00242ac8557015232d44ce40a98152006c02f80210aae17b42ac8c8717e631fc4de82ef06ea03c45798ee915ce452c57d82311976132487881531d0e47f42178df718d9054e2ab855d037205d40c58c0e8153006c0048021067602a405ed071193902a600d8ad300bf452c05e80a900be08e42f685f510be199a05ec1530151010600485590aae010456a881b15b502a62b0805f0012451c282409987620ffa02fc01b1dd2016400d854d047210145a240599912006e2f686890e3a1a643448697017a1a4402f812f1d3e04e402c801b001202a455c86910bea1cd452e91af042e2e7404c40a980be04e434c86890d2e02f4348805f025e3a7c00d84ad09c9017e02c832500be006c05e80590aba156c09d917d0bea1a4439a81770042323c5fb8baf19222dec2d789bd01da0ddc21780a923723a6414481fb21621df44e9865b18462d5c5e241778012008419d86910d2e15648a38a5d0cfa31f4256838515ea2b0422e847706aa2b8202fc0bd00361a4434b86990bda1a240988e9f00be0f3438e84e480bf006c05e80590aae1574839805f02ee09362fa85ed0cc905de2ab855d20e6017c2ab855d20e6093202fc699053e00248a38a5d18fa017c5204153801241c205ec059064a016405e8a5d052e1a4402c85f5063e1cdc05e885f14ba2afc5ae801b02a62c6409d415394ba155c2ae9073049a263c79a815317ed02f602c83250bda1a2438e82a300b2006c05e8297063e315c63c86910bea1cdc0bb85ed0cca0a8c2ab855d049a46e48398e99057a12b4810830b16550936648800900420cec34c85570ab226e414f805f14a902f600480210676271434885f50aae15648a385c7232a194c98a831f131e3ccc74c80bd027209344b982bd0bcd09365f189bd0eb909061c6849282a735845d0401b8036090402c813914ba054a120c01b00b214ec29f85110aae157411c8abf16d6098c130898f031602f66b0843080b300246ac82388037016425685f50036002401085570bda156405e91470cca324463c8b7b18be0ecc1b840bd80b217d400d80090bfe155c2f6855921be171c54540598272006c2f686890e3a01642ab855d20e61a6414f8009228e313c010833b138a14f428885ff063e383c05e902113dd02f660885f50bda19940048c17175e0a2c1268a3717e5016600d85ed0d121c742fa852f0a7a144400486990aae156486f85c716a604c415180bd100e0a7c00485590aae171c4038058817b00242ac85570b8e008419d8c5b00ba02f4737836307b22e8c1268bf6803705741df837f025e16fc00d8153a35e02a200dc0090ab2155c2fa85c7262a3a644c7865318e214447aa801b17621d3c5ef89bd00420cec3a7824102a6300c3c881bb14662d9c5e58c0918351d766388021067630fc5e882408b7f0dfc09783bf0a0a155c8d78acb1d261eec28883270b7e1cce1588fc68b7f31c45d8874e86ff0efc27082a302760dfc2df85618bea17b42b045bf9ac231c428880090d2217d42ab85590b8e19f43298a31262a09644c78385147616fc74c89c104820c7c39b8b6d198a05da2b0c6650473002411c89f086ff17b42fa85050cd217fc10a8699100e0dfc14f89ee8a0b00242fa85570bda156433585c6847300242ab855915fe08e21dfc4e1027204c41518511077e14142ab855d20e61582218cbf717da10c22b0c699053e27bc62745058aae15748398c71001217d42ac931504a2171c60b8d6117ee10c64de8c8a877f152c15180090bea155c2f685590cd60c9c2e383bf0d3200242ac85570bea17b433585c7100e0a7c5a98059801215642ab85c713de01644a543bf80420cec2ff85ed00ba018c10880bd03a21f941c9845920f10dfe256800900420cec2ab8559187e0164625837180822b52120c24117be054c3ca87f707fe2fea120c02319161fe41ff8bea847300242ab85591611025617a837e8013002404a809b0861026611c8c48812b025404c8ee900420cec64e85ed133d026604c8241064a0022120c009026e17fc2f682150dee201c120409980420cec04c8c9d0bda39fc04a8aae847300842ab8c8d16ee25ac606409980120c9434886890df2002404c85c30bda17d42ff82a3026e085419089770e6e08e44d7409582ba002202cc02117fe1584625400980b2002442f86890bda1c741df809500420cec64e8aae812b002437b8021067602548d785590aba156c288847d1fda141415f916f19363cd45fb801b12ea0dc2282c009090a0efc04a8059264602b467b8140877f025400486f7052f46bc09c80a9842e090204ac2cf0bda002402c81d50dee041c010833b0bfa46e4054809522be3274925838d18de2d743f28f35077e2fda04ac0a900b24ca402c800910be0252054c0592372075400486f7020e008419d85fd0bda02a48af924b16ba1ccc14b838d079a)) (q (ReplayFast.packedGroup 6 0x385c17b828e873f18dc76842ab8556206c50c859f14350aae5098a0f142109a626189bf1c3e016210bc0eb213902f605e82ab04ca085c04a82ab06c609a405e436388f611fc78f42ab817a107c05e82ab012a09a62bf870d0a9609a41cf42ab817a02542bf84c308d214ec23d866d17aa165415e904906c6249c38689ef0556248a1b1d31516ca018c66442ab8d7a262a05ec095017a11fc23d853b1e3e19bc5ea82ab06c648e40ec827726fa00c49828fb686c7079491c42ab89aa14ec2618ef10c0e249c76689188153483c6d54095812a02a49e48f19048314bc0f340a9812a15fc05481e7192a00ac120830924de0c5415542418afe025405481e7057a14ec29784d509be1c3426184151bca36dc12089431a6a0d8a2ead209027502a604a80a9083f103410bc40b199102a605484d50a1e152a054c4d509be025438685110a5e14ec2ea8131042e181415e8261083e194c56789ef268e105405445d58a7614bc26a905d0e1a181415e826113de10546db441fa0923a6c2f9922f0cc9085e5188604812b02f4297857f0986025420f849113da1354493821706c70d8c49d441f812a02f42bf89ed09aa107c493821717e1107e01f8920812b02f429d857f012a00ac3028c2504ee107c097831f05d1107e083922f2582078413b8ae527d205a42f64095817a14ec297857f0986107c3388927115a23c449188db0baa0bfc350826f012a2242338cf79124d107e26a80bd0a5e1c943388967063a107c6e04671817a14ec12c8605a45e19b22bfc2c509aa15fc0f3847d0a5e11a426186051f9e00fc4738b29127624bc01089528c0b135426f857f03ce11f43028927042f107c4828217123118162bf89208beb277c3958902815333546538daf1b4e00d4054402186aa00822bfc3d9090e121429d86f70cdd105620f927487f707b47cc813127c50f6616281fe873f0af429884df09860e7c9f6885105fa2c7a1cfc4e71112248c68c8926854f190420a4269a09217ec4498bd505861ae4132861c83ff15fc05ec65b03ce199c1538eb71f9e14c427386d709be07846178a6506961c1c26a85d5062602f40ff8e5504d217d44828923122e1a8437e841d1e2e20443608b210a9e247205ec013017a0f62153c65b03ce1cfc32d81e103ce199c153830d04ee39ec193867b059a34ba153c1e70cce152c33885f509ce0d2c26a84df09860e7c1898605123e247449188db07f60a9a1cfc4e70696135426f84c3064e090c12c839f123e236c36682a6870b188c1c2467ba0b639ec0978169053d181618f86048c3b18742de86648ce30b3c32dc57f03ce199c33884df098617d433d91571ef2196a33dcb8b0696137c27385310baa241448b88c711220bdc7c5467183ce199c26f84c31cc6392432d46678cce15fa334c07f0d55199e49384df09aa246476789048bff1b547a580f90cd1079e2fa81e70aff138449241e783ce15fc26f8667062e007478c84e7057a24145c585ff0ce20bcc7c589168ce3291c7b68a3c8ccf15fc26f86670a021b647e7854b094219a672b838124ee3a347a5466783ce137c482891717f2248a2ffcaa31eda2a621cfc39f11f5079e2bf84df058a079c2ff892083cf1b442808fcf0a96079c25080dd1cae005493b45ff8bfe137c48245ff8afe392416784df098617fc815830d0cb517fe72482cf09be130c27385ff0cb723c446d8b1f05fe22b22ffc3990da2130c186905b22c63fec8b58eb7064e042408b811b0bf617e437c85ed09520064868869b10260ce43f3833b131117f608b8a868aff15fc2fac4d5123115fe27084c3124e249469a892086c32d0c65241a58d9615fa06cc42308161b84898846106c203640d245ed863e383a1e1c55103c637ea004c0090785110600484408bcf00246964191801206422f1c0090ddd0ade00482b68b8f002453545bf801231d213ac00904e916e600492128ac300243e2404980120122119c009046515760048d6a80870024021455b8012389a2acc0090fc5155e00489f28aa70024856453d8012371a282c009172112de00485e2896b002476d44ad8012353a24dc0091ee10136004804c88ef00244d6445d80124b6211ac009046910c600490ba85270024149429d80120a721edc00924890f660048c288783002471040af801202ba1dfc0091ce90e160048e6886ff002434e41a5834a2cca1b8c6bf14dd0d5e195835686c7255c6eb892e868717cc2fd8664854f0a9c455430b91e6002c46e42418482256a177c1e303ba2232153c8bb11623db445742a391be0c14458422b8d4250a4438881f26c1023e004808f04550a5e24d88f084d71b7498393212241093647f830111d109061f9891481530dcc05441b7912e06da106c20d166903ce13580f284731a4c54441a98c9e06a2104c3c1199505a61048168842f13247598ef30ce20e6433d8ac90949062e384882082ef13843c6417586e60d0a0a9c1cb0b7103ce18282a6817b2a340c7405f89be2dca02ccb1b1235010625b84b4804313d43e9401b899603ca004c0410036041402f8009048208e405e824c8037006c59c8177017a016400d8ee900be01040048021067617f42ab85ed0ab2156c1188b3f07560f6c0948cc3031626740ba81528317008463f8bad17b231b407790aa82ef006c774805900be0104010833b160d02f600d8b3900b2) (ReplayFast.packedGroup 6 0x362483c82b108f607fa1b6c04d1a2a0db47aa8cf087ff0af4744436d89be07ec1ff82b50a220db48b843ff80fe01e4652908b19a10db605281fb02961e3c3c3836d194a422c6c38cd105e21c8a1b6c0bf0212051c9ad414d828e0c9a026c15d009a0db46c9853b1b2e14c46cd84371a7e14440a68361825e04e41b08d2886db0db40ae804d027232941b6815d1a7e021c074804d0a22052c3c787910ef628cc20c921f00ae362c1d592251b1e12746cd8ba707fd12760ae804d025e14bc69489b51b2d10660ae804d006e0ffe0978d2886db057469f851105a10ca60988d2885a333c4051808723a505d66c9837901d634a421784391b1e04cc65282d1006e0ed402b87650ff23ef41ff8d8b14f205d4194922b1b390d1601781b906be0ca47d94113824e33c206ad0a924a5013669f80d5068a14d40898d971b1601347de856b1b1e33c421c8216868b0d142a6411381aa34fc0748d990a2214d46cb83750226334403c920b02961aac6458cf10f2210e40dc87bb1b1e32941c082e5812e39c2089c0d50a6a365c69f929f1a5215843c240d59a7e03a46cc85111b36151c2a4811305ca334404880d51b160db46788101025a3c8c65281b900fe2a3c1db8c8b0f220ddc1b58a331b3a363c7fc920704010db60748869216d03563b4851101aa05360a68a5b19e103561728cd1008a03a46cc8101025a3c8c65281b900fe2a3c3ca80d51b1e288c0ec8d9c81ab3a1494791730b620352172c0e91b3201e4172879114660db4652803524a220d41d583e51b1648946c7436d9b3201e409692c519e10d1669f80e91b3214446c98549010e1cc43c88a33068a34a41b68cd124a63294096920b19e10db60748d990e621e543fb87910faa021c288836d212632941da80d307fe10bc01f850f092a13321a2cd3f01d236646c9854909ce1444084875d068a329424f849d0bfe021c90c91e10d9e10bc05380e90e621e443d0878f0f0e11a461c8c3507c200e45cd8d8f087a043c32281e307063ef41af87ff0ff609bc6c5832910761bec1d883730ac60cfa1a2cd3f01d236640898d930e621e3c3c385111a521d7465287430bfd044e69480a71a7e366429a8d9b0932044c6528a8f006e3302089cd991a5214d46cd84991a7e19a4089915b288a24ec01f8414822734fc6948d990a6a366c334809701d2044c03480110066483c5dc8d8e822714446cc8d3f1a520e3429a8d9b195e1264334809701d21f8c1a2814b174e47843c78d8f0f0e0d943a781131cc23f3c93a800b08310d1669f8c3b00f20d1466847e38c4614d46cd8d291a7e14443f88b252126363c6688079174d19a6288842f16922b5a2c2c3b508af425c02b43c7893200dc7ee412582ba34fa026c4fd085e144461d85391a7e03c4334801f06fa0dbc1eb814b1b3a363c68a878f065e115c228821724321dec2c283c719e234a406b804d015a0a84092885d13f6271a334c5391a7e36643348ca52126334403c91e88cd314e469f85110cd115ae6cc85210fc632940968d291f7a363c1b784390ad51f8e6cc852100fe3ef46c7836f0fa710e435545619b3203c4290807f02961e443dd8d8b0ee61e3c3bd929d19e2158468a80a7243205ec54047c59b323294078852100fe052c3c887bb1b161e7c68a85619f8e482437084530ac11eee1ba92048f3f03c4652807f02961e4c4028fc11b1e264c0788ca500fe052c3c988051f82363c3c88a330f1e1dec35580d316fe0df41d580011b3a2c4c10080548f3b051c2a38d991b2e1e36290891a8f0b424c6524769885e10ec60e8d8e8e6b25f43c746978e6a358a343c1070a5e1bdc957436d86f20db41b98d971b1e362c2228fbc8ccf01fc03c8ca50bff424c6684561987611767e3841784ea3a221ebc37506de362c6c7832f21450ad661d80f101d203b46cb8d1519e20ab67e380ab24120ad4156868708860dfa1d0c1311b310d166108f5708ba422a191c1d91cb50b9628b8a9a82d70b9467e406182ae05749c6933080bf017c0f6884302d60182128c50b0d2d018677181ed0bd9017e77180670c5e055c0f6908d13d2017c030942104be046c00c834507ae09443458e5d074109461a2862f19d20f5a030cee302ae0944a10806703da423402f85611c5a0c8c09d80cd082e0f741a280191c3601820abc285022e3e6202fc9e91d5a07b44218ee3039e019c02f84df02ae20fc0a083450bf9171631c859b1a125012243c52f03fd0b1e24382c71c2219b2163c2c708fa075416282d503fe2ccc3b442c7864a11f424381030cda102c20685391cce3d0416385fe890f170c2e2847d13ca121c708854c890f0d2c33344858a9a121c2428f1e8ed30c942a6475d876a2d023acc01f02951d3e78d84ba80071d9c3c2800300d51cd672681671d164de2395c2db0f391c8e01c810e81a3029c15280d08e3b088c38c471b85ea2242377cdb11b6e14746a246c185e60bd44b1469d88fa00fa34cc1ff0a8d1a5e2d0891a8b7303e42dc469183fe1512344c6fd13310fb636583ec8cfb4c540f580672311175e35086bd2755174e2e9879f15ed160e5998f1f0cd50fb61aa85510e0610741cd86fb0b061d643f683ed0bad19ee30f8e451de23de43428531277119c630f93c904b251941898ef10e463552337c54f0b3e20f2303c59f222118163b691ce883f0b246c4428f8d52))) (q (q (ReplayFast.packedGroup 6 0x2aea058c77b0161027e65280251236049400f8d9700ca040415a814707de0fdc1fc809f022624845c18030824b019400f8d97056a00940928d93029a246c09c8ca514fa0eac1fc83b31242362c3368b970b764e520a6c1251b260ad46cc89e10eba1e12092c01f1b2e009461d80c5871a155a032cae319e1007e333806519e2031469480a5003e366429091d2803f019467880c51a5208bc00f86671b0e051c0128c3b029a251c8b891a902760a241458d8b1ac604941e7834f1b261abc16885591a2905360628065028e14946c9814d024a04ea0a6c0c51a52019467880a5045e362c1ba8b7d085e0634019803924823342062c0c50742019467886670a42482c0a693331a2903160328147028a329415780c51b250abe652806519e208bc2928c55029a362c999879f1a29031600f84b100ca33c494f8cd1006a031415791d71a290abe15a80b3266630646c48d75044e1c62062c0251d5d019600f8065056e34a2032c22f003e199c23482b5004a04240628d990f8a14845e089470f2618ac40284791b160164134806507a21a4c65f83330ae62d42062c139018a0a6410782011121031609c8ca50cce361c15a810902921e4451991bb03f6080446280c521ce390c4f7422f845e34a4157814c845f08bc678801f056f04bc09687c4855f08bc67880250e66345448d80a7045e33c415a852108da36645bf81390ef63294058c78f016108be333814d045e2b8c694422fa666345405191d708da474a0c6c01f004a02948fc87710f0e469a00fc01f085e366c21b8d152412146c0c68ca5055e3cc4694418d9b36146c15a801f085e10d46c7818d02961e443b984371a2a48246788469045e47e4694422f82621e720c6c08700f2364c5568cd0803f366c28d801f1b1e0dbc33386aa803f11a46cd851b0f3a0ad40dd818d1a2a007c69493330299007e0128929056a06ec0c68d1508aa08bc67880a5056e007c43c42b7804a24a415a81bb031a345422a822f19e202948e942af99e2029403f91d2845f009461d8fc7025e2ed41e082b71b0e34a453888f6831b0d840c641bb8f061dec405878f0eb211ca0cdc5db184d06366138cf0827b0dac6454125804a0f22089c1b9004e00bc0129249143e4a4c6c9410b81e251ca071c04d1a2a029c05181131a5101360268d9301363d5467880f701c604a4739926b025632946688d9900ee33241b4838d070e0e046cb8d8b1b1e03bc5c240e3809a364c7aa8cf101c603bc6cb838d0215038e7aa8cf11a5202940268d9301ee1ed46ce810b071a038a085cd291b0e394416d8321009a364c04d8f5519e203dc0188cc90596074406e8d63016a0a2c17488c281c7365c1be8cf1005e0e1c1c08d8b1b1e030c3b887770fba1f641a0855f0dd2038c2178b7d0b320d5a071c0df01c6004c15e818c816f155c668404d809a051c41940aba44e3342026c0ab1b12361c0268d2901ee009461d80dd20d202d405b82e902160dfc53d8559089e238455b8d9a821703dc06e80131b120b6c7aa8cf103c203946b1828b118503960f081d118d61abc16b40ab809a34a46c38d8905b63d5467883ef01ee30ec15e905d05660b140ac8cc901560a04461828b1ac6042c09280e50ab1049601288f71b36480c279890281cb479c92e80e4821735d46c48cd1046e089c45440e581ca003c03740e598c231ac2b88392815734a46c482db004a23dc47f88f308da11946cb404da4d6334407b8129194a04ac6cc92530eb61d9c01a80831ce60acc72891f11ae901161078b6516d218a2012c025008a365c0788124808b00940268d151876057469f80ed19e202ac022802502ba34fc0268d1501da33c405580e507fe0382022c44f08860a72012c04d1a2a01146cb810b1a5247dc6cd802502ba152494f8cd1016642bc1f28d8e821700946cc80451b2e042c29a8d9b093204240ae8d3f009a34542888c3b027a334401c8a9b07ca1e3c6c78787215e0284088413d81f60244849806f001a4c5c5a38e79027a110c20b410b804a057469f80451b2e36640268d150a22364c2a4875d0892329407d80df212600549078816808b05742348025009a34542888d3f0a8e153433383d7008a10bc3554045809a3454022920919e101b61c7810a808b11a40128d99009a345428880f900da34fc2a3854d0cce0f5c8e991e9014a0112036c02508d2013468a851100da366c2a187c31b3a0df40dd842f23be11cc6948809100602cc99987a50ee63e7c60c8d89054235d40df80c3000e066c876821b045e33420ddcd9d06fa013468a8511169a34a48ef84351b1e0e0485c8dfc80db013468a80f90a2230ec29c85591b260de41b68d29253a02948ef877300da10bc6528dfd01c6004c1598d75055e1d544e981bb1b3a31846b1436d809a345407b80b30a7249746c9926b102d0abe84984a680db1de440587770ec211a40128d99009a34542888d930a9a0de41da80f708e63eac022c42f0fad009609284e10a220ad41b68d29026204bc6528cf11b0e01fc0a5879114660094668803500aa0abc17b8924804b0db4694814709aa013468a80451e7e0094739831500e5009601280fb00da0c540ff436d856a14441b691a3194a17fc15a851106da468c652813919e2224403180a51b0e051c0268d1500f200e48b8814b05161e3c6b1878701f20744087803105b6) (ReplayFast.packedGroup 6 0x98482593fb04ba1a341fd819a84232484288821128ee390c32480b6842318b4382826120960974148819b863a192c0f488371de208446308233033509d63708274879f02bc06643c9894215321e0c0950a990ee633d867087670ecc3238d11004e160a1d9c647081616d21d0cfcb090a19b21c9c4c503d70e641fc83b8830b0984193813703d501860c2806086db140436c83328347191c2db81a32035035e0748c8301ad0c0e178830286d714cc2bf422186d6231c4918ffd11e21c0c11088ad1ede0c4c42b89171d6e236c48f875727ea107448c42219ffa23c431c836b118e248c721891d0b3e0884448904b28621a141b6824307260c4446d92d510ca0b8641782e087271cdc193813716c90db6491891d0b3e1824352801f0cb20c7c4258eb7103e4d8448f436b9246194c28881e128ee224479e8e43120a24741fc859f057a236c1b588ad048a183c00f891f063e3ada1b5cf6f06262f0c2328eb71bbe172c6f84361815e4e321abcd1f1a16149468e434fa2663002199c30d0e710ca607480f11a3d0b7e6898d7b087235fa168c60908dd094e26a825285730c7c94142b79b7a0f846dd42b58bc61b1a086c63702190abe2758ea485170504a26814481a30bd4068426983c24a341bf425389fe12f425d85f90d264452117c64908ed089621c8dd0842f18dc1cb83f307d106b630b86410dfa132c2798f7510e621ac3f387bd1c0638bc6bc8edf0e4e0cc4112867927e5066e311825328be059c108418d964a434437c417583c60fb20a6c96d05ea28aa092d0d327a20e1c03390cb22fe15a42ec411389da204c44088010949038e0f3854481b7354c6a340d185be1c4a063c503007d02de98a87c7071e19f2058c6e11e1e06b46fc864f260e07d41ae89f926aa036c82840ab81663fca04fc3830a5e2c9a026c54d0a920efc91740238656070c01187cf07e226c2012cbb50275007e00f8d3f009a345404f8d9701d6038c0588cf101a2044c6cc80251a5204a49358ca5016e334406a8d92804b007c69f804d1a2a027c6cb80eb01c602c467880c30ee21e1c068842f018e366c0128507092a04443a180330155044e00f8d3f026e32940958d29006e013468a809f1b2e034421780c71b3602c467880e301d6009428384950222498406140d1816233c400f8d3f013e365c02682171a29031e0588cf1013e365c00f8d3f009a345421b82168163027c6cb801f1a7e013468a8133026a049c6528d991a5200dc0588d9b086e12647ee40b1804a007c69f80b11b2604cc65281271a5200dc6c381351b32038c04f8d97009a345405b8fdd16fe12543be8a330f121cac6c480c70e5e334456e8f6a818f007c69f80250162364c093804d1a2a04cc071809f1b2e04d405b8b7f0f06202c04d8d9912523f046c78e5d08a24fec13440b7803e34fc04d804d1a2a009421784391b1e0e047de8e6d23a902c600f8d3f024e34a409a8d99013e365c0268d1507de147c0ba86ac813f027c6cc801f1a7e04140268d15004a04ac09b8d291b0e329401b80b12752124c6c5838d1b26394490f90950e5502c637b801f1a7e027c6cc8137194a04ac69480371b0e013468a813519e2039c08281591ca20b14169872b24961e2c3ba877f26ca034414586971ae9027e00f8d3f0162026c1c6809e816302c46c985151b3602dc22288170162364c28a8d9b087e130c00f8d3f004a02347a990671f023dbc25f850a816f364c00f8d3f016214546cd8025064202dc83392270a1a07d40079220816f009440b850d1d6e2c92058c0251235027e00f8d3f020a0094032ce3f0925007e0128c3b028e007c6cb80b1194a02dc6c98065098627841da890b028a2e4c1ea4065816e364c0588ca500fe01946948d99025e33c404f8d150146031c2588d9b0a3a474a063c0b71b260094063851d1235031e6cc80251b36044c063891a8227027c68a80651a5204bc67880b1194a01fc15a80250a1210bc0cd40c7813e345400f8d97016e364c0588ca500fe0ad406383f9007e10bc56c40c7816e366400f8d971b361a1c3368920816f02dc04f8d14816f007c6cb80651a5202dc0978cf1071a02c4652807f004a42940838734816f007c6cb838d1b3202dc28b8d9b187600942ab8cd1018e33c40588ca5006a019469491f71a2a01fc08980570ebe1dd492f41139b3202c4652801f1b2e00941d583b700b2362c7d79394818f02c4652803500fe0ad40898b3c816f007c6cb838d0162329403f82b5004a30ec0a587911466031c678811324a202da089cd990162329400f8d97004a0eac1db8d8b172e18ac02c40c78162051c05f81448163424c00f8d97004a334405881131b360f8c1f28bab1b26363c7e7838d21aa446c59240b180ca34a40588d87025a33c46688079003e365c012811f023204941c6918900ce3da448080c6824b33c46cc8cd100f2007c6cb8d9313c2205c857920b1a29044e0328d29025a33c400f8d9723ee34546688079056a0ae485b40b180ca0ca204fc01f1b2e30ec04f801f1b2e03ec012891b0926402c1c690c8813f03ec37886f50b7212d4221855280cb199c084801f1b2e0194080809f1b32007c6cb80251236145c4f08d9b071a122c249843f0c5609a204fc065027230ec00f8d9700ca0ab468a80a7056a32940588a7d003e365c0328101004a027c8d08d93085e)) (q (ReplayFast.packedGroup 6 0x36dc01a8db300d602a46d88519016a049c1ef83e31b56335c22a808d20ce3d4c2608fc710ae2bc449a40b5806a36cc67980ef015236c41bc80031b6e1464035842f08e6200c51980b51a5604a4935812b1952335c9298db4816b36cc679842f1b620de46db851923bd02a605480b51a5600d46d98135026e33cc65480a501de1ed41928db9003e0df404081c50ea902a605a806b000634ac6db80a91b6902d60ae80351b66000c6db812b1b6a144c48d40b3826632a2054c109022a126448c406b82ba41a40018db71e3224ca01ac15d18a203dc01a80a9016a01ac1c684ad092502a60548ff280d7000c6db8035089a01ac6d540a9815236c41c682c1250902a601a844d1b56000c1ef8db6812704ac6da406b87be36c201ac0f701be000c6db800d244e005466b83e5015100969048fc704ea3a22001c02501ee31440028d770642000c6d240058ab20784346868523ba0acc0e58c1917120ad40099236800700d466b80051a5600e401280fb18a215640f0868d01ee4774113816500d61dac00182a117923f1c15a8db319e636e40779472800700d466b80051a5600e4113802501f601ac3b587a302ca31442ac80b3195204cc67980a5012636e40018771253a06846d98dab0a6e1bd44b740fb80f603ea049ccf30f6a07640498db11b6601f48f74165804a06f407dc3251b0d02ce11381e10662298c0fd876b0f4605946b3914d118a15b40b18db9037e43b2002c03519ae0094628855901ee47745a680ab23ee049c095812908b20acc6d98cf31b6a36ac6bb80ef06de32a403b868518a20c941608443003e067c0de81fb000a06442b88da8806b009401a8dfd001a489a01ac025089211646d98dab064a0c841b78035026a04dc67980ef01f500d60128035089236cc22c8dab06de0c84217926b1a5602347a98c510ab21a1407b91dd0166477c22e8cf281f7007c6548081004a0234628855903c201c49138045001e00344628c19088635da059c4bf1a9a3dac80b850a806b0574012cd45004a00d407d8db31eba3cc483c8d2b1b4a08640788cd700721c746c381d5013a1f9438c821b044e02cc6bb40fba3ee03ec55393ca81f703ec6d58cd723ea0f846d84035804a06146d5820b0069086684985d481f7009407d920f002a037a105c3832172479a0c2c035154e33cc6a280ed01f6009403c814b0f2a47d49178db11b720f845298ce7038a335c0dc8d771b0e086411680b385664a8201ac025241236cc6a280f1004a01e46798f311a56052c3c88773253900962248db308b236ac1b78d45085e01e401280351a5604c48f48db4806b00d42298cf3089236cc22c8dab06de10bc8ef403598a215640f0802501f2114c67984491b6611646d5836f1a8a01e47ae8521012e36d478a83cd026236e469580a5006a007c0e2881c806b03e404b8f151b7233cc10581851acd0096654844918a215640598f5d004a03e42248db308b236ac1b78d4501e201e49998fa1253e36941598cd71aee00d48f8871d0ed6361c7c98e3d1b7102ce6a284491b66114c0a28ca901e204ec9998fa10166116c6d282b319ae0fdc6bb445b89623cb418a8e1b064d114e22d845318a2117203cc07f00f23ca4654447983ce151a23bcfbd1b5511be628808300ee36c42ab8cd688a304d46da444fa4d6335a197c36f06ea36ac1978da888870c94190801f040229446d244378b9e429a21ac91909922c3220cc38d0a82162220bc2a101ad0fee0bd879707f50ffe80f848a87f710e457443f982ce161a1fbc22714690f2e1c690b4811f171c2078f6b0796023a1f6c037010616121e8c1c520a50e7e380839b073d0e4e1368b2e831f144431a839905620e4c08941799e7a24120b9c0530522063c2c983d102e60e9c49186bd118e22440bc8c2a87af167c58543d1831e164c48c829100a6246c31a89231f360b861708880831f063c48d83fd1241063e02983d11242248c042889105223bfc3468e43228a4fec482891909da14440428ffd07ae0bf48b582e9031e04c42858cb71b6e08146b843d785221af477f868d1f9a390c8a2861f0732144415884ed1c16177c36f8673139627f44408815021205e47978f7d20ba439c176947b147227dc0db85fb0b2a406c4ff43d185222464276808500a6138c79e8e4327f61a34580895713523f342a786bd0c2a44ac500872703ba30f444043bb8d4a1a8c52143a988460ea413443b98a66121a158c4c5123509761898eb70771093e350846d09de3d9a119c5af08ca2f0c6f740b78022003402e90fa810b021405b8926844317240a04085810a2b7c0b981eb8442246a0cdc63903c619ba0c2c1c3157902be0578431027502de02980b7124505ce31683ba816f02dc7b086b302e62472092c653024905ce042859f016e18b43e487ab11023cbc417910322220cec9e88904816f18b448c80b70f921a8c042859f0c1218d47cd84ed11021ec4797882f0676159c8888173120a138c2f440b79232021431a862d0f923e6c440891d010a18d43168fad1f5e241426181eb0f91021631687c90336248489e8511228a412ca0c93fb1ed2390c342868b010a17ec05b4085830a0c3c13093c90a2207ec7f38063184204dc09c82b119920da45c189a7042234cc2d093d5175650445e18483010a093c6ca42118f8e0e3c98a419b924218b438282110e4a) (ReplayFast.packedGroup 6 0x3f44d28d7700da36e41be81c5234a02ca011c02307de0054003813500aa14dc0998ab107aa022a02acdb50006345c0358d2b014e001c6db849902660fb46544023800e04d41f78d4d000e057448d4015800e049c02a8da900fe36cc1ba80031a2e34ac00a8db716b601fc6d980151b6e001c2898450802b34ac02a8da900fe36cc1ba80031a2e03ac2178007013214442398015100632a451980228133000c68b8d2b014e01fc02a8da9085e001c04c8dab013a04cc65480371b6a36cc1ba80031a2e2dfc251877d1a9a28cc1c0846f1069027609a8006813334ac001807f00aa36a41958d17014e36cc2178007026a04cc6da8ca9076e2dfc8cf833c80ff015403f838d000e04d409983a5011720b4482407f800e049c69580551b5210bc0018d1718a204d46da813319520edc03f85051b6d01fe01b80a7093247aa02ac00700aa01fc2a085371b6236dc045844b01bd022e0038055024e34ac1c481351b6a01fc29b8db70932000c68b85411b62029c4208133075632a401b808308ad01fe6288b9300ab001c059800300aa36dc6d9842f000e345c0938d2b078e114202ac0031a2e36cc075842f000e005465480550a2214e46d8837908e6200c519802300b5015600a8ca91b6610bc003891b00aa016c1c380070006345c0758c51014e2dfc3be8a33026a155c6da8cd70e5e10aa035c127000d016e0938d2a80ab001c09a8d4c804700dc29c85331b6248746da40158266001a008cfbd1b51001e00380031a2e351407480111b66008c69580150a2201e490c91e1029610bc21c82a10f221e546d583b914661e846da854d1f7a0e046d483750536474465481b905c900566a28011004634ac02a8db50006345c09c8ca900fe2a5402d8d45002201546da8139123636cc7ae80031a2e10bc21c8dab07020d7c00a806b013a508a035d0e30402083c4d5405b9a8a00440118d2b00aa36d409c8ca9123636cc7ae80031a2e314402d842f087236ac95283810da60d7c00a83370539016e03f8003152a345a02ac78d1b65008e0088db31a8a008c097878d1b69008e0978d4500f214440088db30006345c0748db50a9a4a7c66b814b0f2228cc0968ca924a20eac1db8da9070e48941a48dab065e1f4a008c0231a8a01e428880031a2e01546959219085e48bc6a281010046001c29a8db1002236a41c480790a22000c68b9219085e123c074814b0f2a31446dc837b014101560088da9004631440568a6d000e14d46d8852f1b6a04b465483b51a8a01e4288842f00a900466a2802300f214440018d17002210bc90c8d2b025a016a008c007004614d46d8852f1b6a0ec41b98d4500f2144408080031a2e03a402d814b15261e443ca81b90f421fdc05480991b560cac1f0833f19ae168c008405b800e008c29a8db10a5e36d46a280790a2232a40a083730006345c074814b15261e443ca8a330fee016c929809919ae091c7c18d868047246c08080071a8a31440118db50a4636c41c6848b07fe124c21f83db0539008e6a280790202001c0018d1701d2314404f8dab00d6122c558846507960da41c88da91b6236e4011808a80d735140018d17025e34ac05380070202027c6d584c308d2139c074842f15ae1df43c0813914661e243ef8ca9006e2e1c8dd9099021e0eac30d849503be139472193951b522ba46048a591049001e6a280031a2e36dc00385110a3a145c28d8db11b6a36cc1c6812f0202122c695842f249a2b5c09c8cd70efa32a40488a33170e0eac3764007800e246a02ac0031a2e03a40a5921901a634ac0968ca8800f0154003842f1b6e000c68b843b1b563514074807902961e5403580a9820231448ba922f1b720286830808b9ace0f6c871406ba45e36e41bb837b1b5230746d840078006345c6a280e900f2052c3c88a330f1e1dec02a810118a2486406b91a11a5602840008007025e04b46da8549195220d40698da907564d1c0668cfb25ee0a2453683ab244a36ac9ca8e430abe4d1c00b87910f321e4c001846708fa1b7421a806b218e05fc6dc923b1acd01ae15081b9032a06cc6bb40558006345c6a28d0500aa1a6403c841680ab000c6828db31a8a36dc0018d1701d201ac0dd8db116fe2b5c0008d2b025e04b46da8ca9151e01fc3c880d30d5628cc1d583b706fa0cbc02a8da91b7247cc4db8200806b01e46a2401181160e446dc4003802200d46a280c500f202d421780a90a22000c6d986990a8e079c3708f890816445c6d483750d55004600880c5016a02a40018db7089a14ec6d583e519ae424c94f8142818b02d40548035000636dc6d8854b07be11346d540b5815200d40018db7018a4c5c05a80151b62483c06fc3df1b55031634c854703ce135420a86db1ddd02d60088035015247b429d813e815302a400880351a8a000c6db891b0a3a145c28d8db11b6a36cc1c68d3d23da04ea054c0351a8a000c6db80a91b66146c48d40a9800636dc628844d1b560f7c1f28db1018a335a035c08700d5004601a8d45000636dc62880110a360ab46d9401198a248240018db7015236c40088cd707ca36ac22a80248023482407a80351a8a0244849929f1ed601bc6548141002201fc1e2891b1b5214ec0f38db31666068c07881b924ee04f46d540a9a41210bc01a8d45000636dc04383df1b5611346d9806b81e20de455940358006)))) (q (q (q (ReplayFast.packedGroup 6 0x15243a383fd00d202b49a4831f1cf60af4871829501763d1c04584ff1e661aec75b89170152043c48c408b9cf6139c287917d011605c435d819312ce22b449382ef10dd01a60808f1f0e8e0d8c13187d104ca492c1c88cef08d20964130810300d2003c00680cd057a225ca2583250a92096418f891701f613fc79980a912321aec087c021123d03ee07d80e882070c940a040fb8a1e08344b340f7863e3b6207ac095124903ae0f3854c81133f2c16382d505a603ac599922f011103be94c814081d70b5459983a081d30adc66c408987b21532040c089010232c206fc30104de1b242e940d785c21eaa06ac3550fde1ad2069c4d10d6d031629d853f03cd030e3688d0c816b153c2a8894e8167057c0b083250b7a19b2053cc650a9a246a01dc03b21fa1c5a051c429067101f69e488db00a639243a88e630f6e0bf4051807d0da23bbc05480a680fb0b543248e63000e014c16789ef13d6500c03e80971e2902a65a284ff00b1029e456891d11e224940f186a715d9028e00386490c4219ac2048819104d001e003831f0f6d028608f850d10cd027e38483a880fb0b3c03e409d8e162de204ccbe92839024e32487c6811f0eec1a6408b83c2062a041c701158901f61308cc680d7319448d4007858a098c1328325059e001c0358e610cb63d22035c2651c7e170c003834319de0b5418f806b22d6383c175868d0d2a1a6c05c8cad1e8e2a1a035c007059e01ac1308053064a143403e400785aa0b3c18f806b0d1e098c1308053064a2ccc3e886610cbe32f44c385bf000e1394090811f17e901ae347826304c209940298325058e0b3c36a84811c7e0b542e18cad197e01ac330865f197a0e042df8e3717ce3a2403fc13b19460512035c6d504ca098c24082d5195a1a3412c82c51c7e0d6c72585c3197e0c7c7a78261059e1894163842f00a60c941a18e0f02e201fc041843301b63d74103806b05b62baa041c6e5132226546cf8d411b4235946d180f1010e070c9c1407f9f42118c230835922fa142a03ec9ef0dde246a035c07d0e1a01ac17b82f312f101f64bf8a7305e228aa03cc35908c501de9da817280eb230446b82f11121016e475805b118101ae0a68a2480b70bcc46b405585e623c201bc90305e6258201ac2a10f5a17d2011c8c306022352008c1d71c7a150a003c9ef0007004401a801100ea00dc00180231a0a015466b8f81000d015601b8db30006345c01184391b56004403e807b1b62361c1c0884c800f424c008800718a232a40a18083010214cc6d8808f1b0d00460018d17000e33cc05180e70186000c68b800719e6039c01b8db300aa36c41bc87771dee1dc43bd8023087236ac21780111eba0c9400f81c5037a36e46bb8a671cbd01560018d17000e33cc05180e700aa48446a240558022144402a8dab070200dc6d980031a2e001c67980e7013610441d58023085e11ac7de8da9068a040c0184055806e36cc0018d170872008a008c023006e36cc0018d17000e33cc05180e7085e10e46d580c30eee01548e8801080ab000c68b800719e600dc6d984391b5601546a290a105420c9400f81bd038a07046bb8db907f2359a01bc015006e351403c851100ab000c68b8007241633ca01bc15d002b000c68b800719e6028c07380c3002a36dc0018d171236001c67987710ef613bc6134015802a36c40018d17000e33cc05180e700b600dc02a915d0252335c65480d5012500de00a8db1000e33cc69580371a8a01960438ae2806f016c00a8db108d2000c68b800719e6028c07380c30ee21e1c8eb842f1a56139c48d80370286308466b8f970e85016e02a821b0006345c0038cf30146039c06187710ece016c0948ca914c6113a02dc0031a2e001c67980a301ce030c3b8876700aa086c27380151b6211a4695805b19ae246c01b9093028500de0018d17000e33cc05180e701861dc43c391d7028e130c09b85291952208c21b80371d920ebc274811080b701f48e74055802a36c40018d17000e33cc6a2808713ad00e604d8064802b00542178023800e33cc00191d71a2d00561c68d00800f001c02d80031a2e029c01c801500aa36a200ac0231b62005400380031a2e01ac6d9817b08ed01ae2a08ab080ab001c0998ca9006e04d46da80390006345c05380231b620054035875b0f0e044424c8db700aa008c6d880070a7204cc65481351b6a0edc04d801501fa000c68b80eb02f60dd46d58381006211bc1a2406b876e008c6d880150006345c41a92510102335c6c3806b1b6605ec5568daa80d7008c42f8db08073008c6d88015000e00e402ac4191b6500e63be87890006345c075803919ae01546d483750f06202c3d080a7004636c4035838f070236e46d5843907f60d042cc847480d71df43c480031a2e03ac01c8cd700aa36a41ba80770f02001c0118db1013603f4018806b03723bda03bc0231b62001c0018d170a2214e45ad8db680d7001c23780b280ab000c68b80a7004636c40038c51070e04cc654803700aa36d408884991b6e14e42ab4055804636c41c38007013614fc85e4039800e00e403b80b2807300e40018d1701d61e043b6877d014e001c0118db1013603f48e7821b00aa361c71e8db923c6359c0e78031070e0e046d48dab06560fec67387410af635dc0b181b080ab000c68b80eb0eda001c0118db10136) (ReplayFast.packedGroup 6 0x1ca40ae8861021e13f408c813d028a3d646718138827b4d2499183c882733254075410f8e3e50bc39040aba25213f4055810e825f24fc27c8960825b14cc1204121a7920ee2010c6cb0041009e49380271232130c7e182971245009e49186a10c161c444358e03024204b49ff8ebf09e60c2c013891a825b23d454e88de824321ac701917b05fa4ffc2738871103e21cc41786350d42182c70c82a311be403c762814f1192046c08b8939032e16541358414823b13cc783411381c62572041c699064a020a05cc15d064d01ae01384ff00d502ae34d827f01724be2036c4fd09aa44a408984d509fa4bf49b48027119a43cc9e08bf10816103471d85f90c0617c427e92f70846048423f8b3300da02ac34a87f124ee119a036c5f90c0602aca2d806d03a502ae2f081c9039e092c34a8170804f13f426a90e90156194c27e8eed004e056c2a08e7708bd009e25c8f5709fa02ac26a82090bf2180c2f892f725fa4da446686531dda144408e847b071632bc209939b003e009c09688ad12ce0c74122841f03b634c2096c653043608ec0d48f0102da2e3c2bb8d3115fe327c65c8ce5144e3492090c4fd25ee108ca1f845f24ee150a08ec4fd084650fc22f92770d2102ae32984d509fa3bb489480ab23b6394c73941138156476c34c4111871e3caa087c6e1096d027e36c92f7013d040e1cd835509ea343c8ac40fb8c160d3a07bc0c51a8503d6369859081af39842a3407780ee040c06b8a2f01ae03dc55080f51e7a1acc06b8085123600ac08884ed021d03d606b890501ee246c08880f51541035e071802b12360444081808501ee014c07d8c4d0226023c08e88c70fc221f43df887f110218d435e86ff04da2c8409080d7113104860ef930b05c5047607b8920822700ac3598f3d120a063c49040fb810a00ac27680e300a603e407d818f0d6605e207dc08f07ae03ea07bc91b00560444276810301c603dc042811311e207f44638bb31121044e30f830f28ca3bc412c832705861eca088c11128322462088c91912424ad448d802b01c6035c48e410f81c600ac35e8ef311023cbc54f80e31a0e2612081c2bd01ef038c0158077052d03d601580e307320ac40c78113153e20bc30340c181ce0302015c92701ee03d41d58291010a390c015914504ba4b8c17e831f1622165448e87010a9e184c08188a9145e261444281dd27e620aa081c891229e231a07dc89905e2290a07ccaa1148a0bc44d4402b9242014c0f583a700561384969402b81ea0eac1888053010a13840ae83fd0d0214046a594571eb2104c738802b0a9903de07b92d1123103de07a83ab00a6246c48c84db28324fd49e0840f08ca0c8463240f59ed22412071c053124501263258048816b17dc300406b807e1a62026c2f100050026026804b014202d4056806b009601340508bd504ee0bb405a80ad228a1c2c004891a816b2f5482440098b420024651404d81422e0c167827700962f54176866d03c21c2c08392af009a07648128f8f1f6e00c2056c1ff0a99028613280a1009609dca1185ed063e0d0c80a8391025e029a050c27703c20a7c2f682cd1a5e05a2025c73f016a02b402580a081770b341658030816b1cfc056804b0a1e0b3c119404b815a0c3487c82e722ae405416591610d26180c166873f0062334c0258506815b02b436c90f8815b0b340f08eff059e02b41658cbd124a246c482892313ce249a056c2cb166502a698c8ec4800b03e400240a3838a06f46c2404983ea012411a823c801312c46998008813b424c11b404583d208542f78044811706bc74581f28107020c19081291c59020e04180a901163d0c05681ed13aa0274897820f0de21bd443d81ed0e160bb41bf8431014611f4216801718d502b604580a9051607b4107912f016902a60f6912f041e21ec05681ed225e083c43d82ed01524f8c4ea809d01c6047c5cc8b2c8153083c89781ed015202d643d80ad8642383a054c1ed27c627549378699081d028e25984e481170b3c041c1ed13aa0274897820f0e16435c43d8e0f05da49bc19080a30106047c08d8145011630940c082931ebe03d4272408b823e02a2041c20f225e2d9404e81ed13aa4f8c04190d710f6383c176926f01164ccc37180ad033a4e5422f40ada4de020c107912f16ca2da404e81ed13aa4f8c86b887b1c1e0bb4051808b0dc61a4c34283210e16047c0ab811b028a02a4612844103021fa2054c69909c9022e43d8fcd22160c8404584d681474cd407f82d681171b740458107208a45d42c7408b8d32022c4c3408396ca0c34041408b823e1392041c73d1fc501a6310838907220f4a027c10104c61f440278069000e119478f8391064a33bc15c846512362c3c0808447087e142c7a3870924e204741349348809f01a40808f1f0722098c3e882652496001c232804f0e0a187c15686651e1a34cc3fe8efe809f013c08081391e3e0e441c482630fa218841ee8664809f040478f800700d211941c8838904c61f44132924b04c204e427284230e1204bc080834319de013c05184c1088e09a4066855b00261ae49548a4880d3040413187d104b20984003832506c601a426180950a5e03dc26a89ed09c2244c45e88a112c224fc05a89310c360774320808280d30d8c13181010fa209949258f1f072233bc1a1838908d2096413083250486)) (q (ReplayFast.packedGroup 6 0x19fc16e839e81df308407740eb857a431478188d081cb008406ac1c321f102b600f8097863e00ba023c02f1d6e1cdc36c86d1008e01265e18921123e245c0808c971245011e01787370da21b6475b891b1786247c48b846506aa374c95290d11bbe10841f88904805f011c04b88571d6e1c1c12c802f1aaa02b4024924104aa003c8b74047812e215c7bb83b909fe139c32892df1d6e109c48c8917123e0e6c00e8325124200fc491854d07de2e32017c09710ae194475b8029005e011c59140ad812e194496f8eb70cd634ec33681cd04a9025e0ae84271d6e025c3db864927323b6427f8f33037224640bb86bb09ce0074080891f122e22b4121863f083a02b413088c71716067406a80e511ad025e04b892081cb1914114819906aa38a446140ad8c924e6476c81211c360984132873f017602b4034804f16dd035617986a904da05d205cc12916c9025e0ae80b9084e00fc23c81e7012e050205cc15d01a9025e213803f01d614e404b80d5084e3adc9528539025a00fc09f80b92412019c09684ff122e061c67c40b99dea02e206ac427007e079c2a683ef08f213fc75b86370212246448f8103122d02be34280e516c1029e7d08e311f3d00860e1839506da029c0e18021007e02bc0308317061a057407c83c11fd6097c12d8ffb09421a0c69382d6815f0db401f80a703863b5c0af402186da029c0e18ed7015e24bc45c89531276008423480d502bf0c340ae80f90782458477a40d5838602bc49d836d125e13d476b88b9014e018448783171e2e214c473402187360d543658551083a13d4010843d09921ffc487868900c22272053c155038602bc0b2839b1dae0584322836d061a0574199831702da00fc75b84e7077205a4053815f07de03520e1c30d0373075c34a8319039e057434a8e0f0d2a070c0e786db0dae1b4436c86930d0a17cc2fd860303f207dc39d83270772075408b801903b606e43e0860d1c3a0d94a28897b0aea0d4419c41db83aa3094a2b8d4b015a099c20281b083af1a5417441d3a26e346a0e7c6d90d2a0c34174811f0a0e12420e4c32722ba2f6a0e1c30d1fc506fe2cd860b280a17140cc88390b02219428f86e683730c3473d804b17aa0c94004418b88da241a075c15d01d502ae055806c824f057405e411585063b1417582e90bf607e4142827d142d03f60de8213037a04d4093811502662e5c1ea80fd07222e0c0bd8ccd037d03f609a813307aa03f40188b5121ae074433681b9105a08040c58ccc837b05640ae81bc838309f417441bd88ca06f438386d1059e1bd41b041bd88ca04cc09a80fd1c7e0b3c37886f5079e1c244a285af037906fe416890e837b0e940ddc17b1be506e6107882d0402265a0d9c15d015906c6a11879a83530e4479041a38de60d82097c90505f62482015c02b025d068601589ba80ff00ac03f419f8056250a0cec02b13dd066e015858c832f00ac17c4195805627d20c9c02b198906460158948831f00ac4c0418b8056266a02cc02b00b101060158040830f00ac5a241858056328a0c0c02b120105fe015820682f700ac1184179805643c20bbc02b1ea105ce0158a0882e300ac50e416d805624c20b4c02b11d50596015893e82c700ac55541618056280a0afc02b12a9056e0158a0a82ab00ac4ac414f8056234a0a6c02b09c9052e01588a0828f00ac4c641438056285209ec02b154904e601586b882333b7446b405b805623c446d88c7124a3f7c4934037805622a445f88a7114a3f7c45e40238056016c0118037060223c201ac02b006a016a088c1c50b51043e18988ac81a709843b1864b03c90146069822e803b248c015810f124a248437e860b00a21e9c7bd86310c9a22b448f859b06da0074478806d11b624641cd83c280a300ac48b810f124200fc492860b0dfa007c02884e709fe044448c89050736057407c83c111e20fbc5c6891f0dae0e7472288db115a2d54122819b118e22440f7891c80a300ac01f89250c163f3c78c8f79123e236c45685c500a208aa087c02b124a19242f2834b1246245c482811122ae043a088c4e709fe3db448c410f91e2185c3248eef0db6236c7bc88ad16aa0eb446382f50ec62242080c02b124903e618680b881b300ac0368e3b25ee02ac008945b0d720364206847f0b79038e01589e281bf3f5c49b40af823e094a04fc4c7285221cc41787bd0c1613ac1fa8e91043a19fc61e409b805624fc4a088f501be237a049c02b137d023e0158960810b36fc6e0851b1a8d01de281809e80a701f4324941f262a024c1088077059602ec031884f030e014c36b85cc80a707843838eef00a6141c0578e0708520a4a03bc15505960442029c623016e3f4c0f086490e0e4ef47af94112312126c04d88cb0275013610d82d911ce233c17987f2805701dc27080851c460e9c029808f00560404026849501c605cc0ae83fd0006152427380f907ae2472026c0850202043c71180e302ba0e9c270854d0a9211a4273817300560ff449b90751552293402689b282031384a18810f02e6040429c872907fa137408c8ce304420514006813c823313741fe84e1020214e409f8141012e12840bb410189c21ca404284dd02ba151c1458ce3012e04fc0808176802315242a18a9719de0414008410f89a64fec08740498b8e3dac0249240821f1374042805309a6) (ReplayFast.packedGroup 6 0x11a419483d0801b00bc48d400580721c1c368902b0ab21abc00c939d0e6e18c480b8eb7005e000c0068005115206440a1817102e6056c304859707ea03e4423400d800600e438386d1205615640f0869f00324e7480b802f007a0016815870702424e7436890170f6e00bc162800505aa3e8406e800d00e62f6c192813f027616740a6403d8c1622a40c882f32852273c4e680f910d500e6383902b0ab2078400c87b70006040455082f31489006618b80190da21cdc2fd80a6803300f48b587070da241647fd84310236006439b85fb1c1e1a6c81590171cf617ac27387b71d6e00bc19382d505a600e40c487c10c1a011423486f7051615d426181011236336c4368920808b1be42318f9d1d0a15e201cc25f00723a5a01ec6d10e6e17ec383905b02b23fec8b58e0f0862046c71f800f0d3601e400c4039890201e201ac9671152240c32182c5111a23fc9f3813c80671924023402382d223b427888dc802b1f449258e1b050d003e0ae8105001e0e3401c400f8066119400a803d001e0414192801f006606f405983210dca1bd416282cf05a60564018924b06d2017407a802318423b1c040803503a6370c4228cf51c9e36ec073857d0221008e834801f0cda2f6c02280230caa3d8c15289d880bb442c0d78153252245ac0ce403d806600fc1908eb7001e02cc192866d007a0b148338022807b00cc23240239ffe2f6c45c400f806606f419280b30642003c75b8857202e1a543688f25180a34dc1c48b2313b600f2007c03308ca0b3c1628015020a0c940598321004608dc12a808d05a600c40548389001e01ba011c033002a086c192801f037a02cc336832100ba008c667804480bb072c8b58ee524d6022a022c1d31b7a370c0608cf48047008c422403d801e0a7a019c03d059e0114019832501660c8404e80b501463adc7ff805c8147259405140b58ba240547ff81c881470c943368469108a255c4ad81550c861a84375409d8cda027405188451171028e0f0823f0e16405413b83bf08824574143409d83c21c1c75b8afd0db21cdc21f844520ce17ac1498575013900f60228159007a0b4c804409d8556379c6ec83e119c901768338bda808b01140ac8cc8808b0b141c18389057a1b84160803301660414192832120ce011402e809d0206028c15d916d038e162c2fc80b916ca04dc938409d871201741c1809d01471124143409d871200a437082bb038e059c39692310a16292a02ecd491f8901161928045041e4a448618129026e019c5a792711756142c0dd4045802a0af4022812920ba0672022c01500660af419283210402011418b819c808b419c0ce81c127ae04ac0bc850b211d00ce190803301460c540018159199206741928045026604a402e809d0502069c7af80191e8e17c42fc9038814705640198325064200f40e881cb04aa02a4001806f90aa067201ec481184900ce7b7821b01660414192866d06420b3c15e82cb204a007c05a808d0062492c1c4912101fa028c12a8113001e215414f827b0d3609e401e806f040200cc4d487af19d5003e12a8a7f013a0854816800f244d044e1c4813502660a641d2882d207608040f840fd871205bc4ed8e4d18a604d41078201105a0e940f840b585960af40f08105064a02cc1908237016a0564925912102de276c1df80fc81b3224c88f40d39a0613dc85040b383b205640d440ab809600241928bd5064239ea036c08912461a8400884c91ee621ac701806d124d022603e8127011101b627c910c80a30bd43a64011802204040288923122e2464055806d124d02ae30b87250c823afc27d887d24ca1d2496b88f121ee0bd446380d3112101b604b801c802300442af813901662462008c919123a13f403684d525f612e4055801101b204b419a836304e102ce26a80aa80a30404491891901662414028892681671c9405980030226223c96b80d3055223ba089c2f525ae23ba059c6410d7a1014310939121263bb453b8fbd050e139c393888110723cbc19d80b30d42245c48e861107461594139891e816718842028a77068e3bb40598fa30781023e089808f029606ac0a7402b817a1354089808f0296053c01581ab8d7a0c0a0c2c8c311f220c44464117a0924174184860303f207dc08b82c3003231dc19183b306724f64212823882ef3e240ff932882eb0fcc1cb887310d61f9c3de882f1c0649ec1de821717020bec76f8f070446298c3b78ae882db0c4c328804682bf236c001815f0d923e1c43e87491d9222047678905073613e424a816501261c3c030889105ee231c0f08277204a22b4182868903ba18ec33f891f0956042481841659d9e24147658d35204e2484a10889082bf1c9402d829702930b3c49141319dd62472096c5ab0355048674482bf1f8d040e79c812b27ed03b608b92ea817f0e2461940a5898e3b243a48675055d021e08f814c80cb141c15c850a800302fc00080650262319202bc131086500066ab80ed1bbe021c0a4879114661e3c3c380bf196600041d580570866029482689c905e246ea02bcc650b4214440c240019aae377c67e80ed1966040c66f808702921e445198b8700ae33b4219800103f6080c10290430302007c6b78289253207447e28fcc8207021c0a487911466040a032ccfd1aae10cc0328dde82070fc492840f9901a0e6c15784eb0952))) (q (q (ReplayFast.packedGroup 6 0x46008892080df194c09740699e3a2482024c6530091005e00b892080a7014c490404b80962482004c0091241019603e892080bb194c0624057870a2482027c653094101360db8920808b209c490404382fa2482020c5e5124100fea258920807b0324490403ba83e248201cd455124100cea10892080634f24490402da7e22482015d389124100a64278920804b16cc49040218c8e248200ac6231241003e06a8ff7061a039401081c3124200947198507206a24840108ff7062e0094014800f061a039428388bb002a058431b88b707ea2c542cd8041098e03ec02f896905ee2732014c0e512350096186800f01ca38640c8891b0e8a22ec0808b15116d00860078e330042070c18687390a0e070c18687370bf641241868eb7273a039449081011246246c350809f1272237c35f81be803349bc0414017800a3a3a00ad16b257604541ae85fc8027189c506400f861a0002003c09328510016007826104ca0c94003891b002a004c00b8bfd017601947e180048027005418f8325000e246c019800f04b2136400c8d51080601945d582c301fe004c042401989b2094200ac325000e246c007825904c609949558107002e13640328014800f001c0078325080a137c1b1854c800f003c1328325000e101426f854d0e8e4aaa003c31f0066003c12c8007064a246c232898309b214242d780850b42354420182c301fe004e4b3916b0025005e201806918c9003e18f8019002e003c48d80290e4a098412c8265064a3b1c01293290132013c2858be4804b006418f870b001e0984192814d010e4e7c09182e926761a3434a83610275006600b8007001e246c014826104b20c7c192801901b62e9470d80e8802f001c007891b00521c94130825904c6099418f83250cc6198432f885f002e3c7c1c383810056143403284230e12010c03f802517ce118c9f486bb0dc22e6416b80a10032324c0ca88ad1a624c3c01d402b90be003c48d802904c2096418f832517fa02140a68e1900331c944b382bd0326000a00bc555001f098c007885f0031003e00780290e4a001c1318325036630940508017017a038a00bc261064a4ca400b804e801f00a413182c3166600e400782bd0e4a09840038265064a00b405e802b034200c4047813c806341242f98117068500ae131831f05862ccc0168039001e099415e802904c2096400383250062139c01580d91d36187409c402b8e4a02f42618197005623bc0b181470c360a9a01cc4d50059003e13182c3166600a43928259064a003c1b1854d017a0582007c26305862ccc15e826104b20c940b080391152003c1e040398d82000a019c31f006500c6131832506c6152c00cc019166500a6014831f2506249a00bc261064a422c00b402d84c2096419293290a9a03bc0274029863e00cc0148003000e0c944c1814d04c20c7c2868e19001900a60018007063e0c9401780290a1e517404a810080530c7c017826104b2099419284d5013201c40d8932902fe102c02782bd036500661308325058603fc0bb401794620502009c259063e0c941318265010a1f94664889701a6348a007c00704c6099461281a910be0d0c824400d9146270c0804005833a000a000c7b7001a0014000892e801b1b4480b8eb7001a0b147ff8001000a00bc48d892d115e23741fa819917b63dac6be400d8da20b3c002802f0006003400b93ee801b00bc16a86d1202e3adc1628001000a1cdc2f58e970ae6246c49688af11ba24ac1fa82d11052443a000c2c500020d5400786d1202e3adc7ff80130002003400c80052056139c1fa803d0b2a165c06188e303322b0a009c6d1202e3adc1628fff000200643db802906aa004a014c00f0da2405c75b82c51ffe003400c80050e6e17ec3db92a523b206345ed868d064a2a142f680db05fe2a82009cd7b0332239a007c00f064e001436882c5202e0b4c37b87370002003400c85f90bd61edc00940179c660672009c02f04863adc0da8107164a00fc71c848b04ce004c47386cd1c6623f2009c19b1662053403380be800300140008eb70f6e00fc4a94001802e006400286d1202e3adc38380130002007c16286f30052179c10f803880531bcc16285e71ffe0b7a000c6d1059e0034002802f0e0e46041928003058a1bcc0d185e70b820d5c0b580010a4a0892009c0c30da21be400b8eb7001a00640028737202e40ac3db82c505aa0b4c7ff8013003e2f6c0148031011a024406d821f1afe35f42928d38805300a4038401383c21a342fd8eb7005e0c942f6800311f600b401487c100263194207806718b100b61928e9722fe01d417f80da802700bc00183250f8207ec0168b5f015e2e6400980e1134e170464c807f075633b2016c0f7008a036a00bc00d0032001436887370bf6405c3db8eb7254a47641b38365031a005c016868d263e2f6c3e082c5064a17b406d8c65000602bc47d804585b6015a00cc02f1236001400c803f0da240ac27390171d6e27fc01e85950b2e030c4fe403d87ea0694244886280733e346dd40198da2405c3db88b8800b006447886d1202e1edc75b8005020222e416782c500990016002939d0da2405c08088b10c160b3c16288c916aa237a002c00d000a40ac21786d10e6e18c427386e50202182c263839b07ea02943f6882310920f9c1f485270a5628fc086836f00f6) (ReplayFast.packedGroup 6 0x2a0c0c54007801a0c443a284e7001625c4018863712360fd4080800112461a84305800f000e21cc3de882f021a28fc2ca863306a61fac1f588b111ea088c3ed400b9236040400680310622000449186a10c16003c144819d0e2621d43a5886b1c6a21cc41782a100160fd40868a3f0b2a169c2d2859b002a086c18d90c509ce23ec44d826d065a092418387cb0ea611c41478b030a590056006803106220004491810112361a84305800f051206743898873105e28fc2cd8595021a18dc1fa87bd002a221c446889b0fb61d14319822309ce41aa00ac00d00620c4400089230202246c439882f147e166c2ca860b021a18dc1fa886b1c6a1ef4350800f0542002c1228249115222dc1368051065a1d14319830709ce0d4c3e6860507d500360068013001e231c0808055000500360058023003600340388902801b0b64011801b000a002c48d81010006003400a8fd3016e00ec48a84cb003e506c021885512a2165480c401f8006003400a8005003e22fc18e804d05923fbc1934023802e003c00d80050202014c38d80028037006c167804900263adc17e801b0026003c08082cf12461a8448d860b11e2245c08784cf049e247446d890503de09bc06888908037004c167891b0036008c48c86d903c238342ae8503010a09e41ae917c8047248c080816d00461b0c48f81bf162a22c426180768047040446f88e500ee130c58a401b82020b3c49186a112361254263800710d6203415780130db2040416789230d42078448d841b0a7a09e400d864d008e0c4c7da83530fd5006e00982cf1246246c08084c70d4205b458a809f116d005e00788f08027249c005c0130036004c00b800b0291005e00b801300370af446d4017802e004c08088f1204a45044568edd10fa1d247eb891d1dc2224481386a10291005e48c807b002e004c48d810100360bd40c7810111b624644488301179a177c482887d03de1d24098401b80260b3c00b801312360404392801b11ea237c013893d204a012c00288b11dba21f43a48023127200f40c780de8047040481288b11dba21f43a486a10c7a24dc7708895031e409a00dc01312361c944af810111e2006c9788fd502120bf4407401ba04a1c944af810111b622b44488923060a186435080ce802f0af4009c1010e4a231c354803300ae00b40098017033e23d404d871510ee2eac43988b11e5e25c486288950b2a221449b80750b5a01fa00bc0130066040446386a9123600a438a886b1c06005c00d82c5004621dc45d86bd00f9008e3d588fe80371c94080803710ee046200bc91b118e00cc01680130052005c01181010d52006c4468619004a235c36487a8804b0404862802b0105006e48d88c7006600b40098029002e008c08086a90e2a21ac70188731e5e3f7c27986411a321c9c00d82c50056227c075894c8037008400287250202222c4af801b004a011446c402382021aa438a8873105e1c9430584f1006a23cc7ef8877004622bc8628595092d00d608086a90e2a21d43a5886b1c0621cc41786dd09e65204a338a3f091a01fc23485950df21abc01a90c511ae222c1c988e2806b1c94080803510ee221c1c988b4802f040446386a90026246c0148715005a1c9401f8fdf10ee005c2788067024a0162033c02312e222ba02cc6350202182c4358e0310e620bc279948102ea0bf446c80b11155005e48d81010026231c01f88770d5200a438a886b1c0600b40198015002e13cc68c9481117625c4126403f83f6040446386a9123600cc01f805911dd00fe0198101118e1aa4009891b00521c544358e03005a032c4548edd11ae13cc68c82c511fd00a601680330202231c354891b03020bdc179805911de0494033862f27a2001401485690ade3a0c8b9803e80b306b408040138066231c08080550202246c265802d0066231c00988f11fbe016446c897111564244162891080b300cc00988f1118e1c94806805b115a42441628922802700cc4788093005a231c02c826d02021aa444886771c2e014414688ad021224743278012805b015c0198101118e1aa448d891f0d8a01a40ce802d011a2252016c91b0202231c48f86c500d200cc0ce80870112022c13686a900f200b40848051112100b648d8101099600b4447808d8c321ea2045c26d1d4622b2044c03311e1021e0198069033a247c08088c70d52246c38a886b1c060472042c423280e44c2034c91f0d8a00cc08088c70d52246c47882f304da3a8c2ee82fd00f201a4456407982020bcc36286a900f1015e01988c700ae246a041c595030901fe0808a051245015e080805510b500ce463891b02021c9402b8033175601fc42d808185ee224203fc64102021aa444a861905ee1ea493286c9127a0b1446f4033923601fc937805711be0404263926f1d9e34d401988d880ff015c08088c70d52246c39286c917561904393887d0e923dd402f817b02ca242203ec7251166500202bc91b2282040446386a927ae3c2c08f8dff10ce139c02b807d11b2220c447861920dd01f608086a91eea21ac70188db1dba22b202bc91b02021aa40fd81ad1e120bf47e1811f10ce12bc6ff8f0b27ae450408086a911b222ac76e8fd910fe015c3dc802101e6243203dc10110b6246a03cc60b0f5101d6458802b126d01b6036892080e70224490407181562482002c0051241)) (q (ReplayFast.packedGroup 4 0x2412006c9270202001c00680271246002431a86bd0202182c3508001118e24640078a910bae28b443982fd09f620e4417891706e23bb448f806f016222b40fe82450015003e463810127ae0152006c635000e248c080860b0012000c27c88c724ca0bcc17b800b91e249bc44840038012231c000800712460a5c24a800d030e000c030800a801304040038923124e0af40048027001a125431a81010c161af400084c3030e057414b88db01da409403088ad11223b7418282451102216412b882f123a165432e86272882060a004c2bd000205740048296801b040435086b102be245a005c0810201001e003800b059e249c006800f000211f4162810100e606cc00182d305aa391c463818705ee34d444a400f800211f416782c5020201cc288801906d605740d9805f02ae408c7b5804f030e03740668ce11ab634845038cfe801b001c000800b059e0404463815d0afe000c17b82d305aa22440ab80cd028a018c28780d680170b3c162805a800f0b1400084d51f860b3c02d40018026003400082bd118d0006003891f001a00c431b891b07ea0c440008923001e04042cd88f105e603ea003c91b001a00c41fa800b05120c440008923020225c43a280070a0604940639243002e0bcc00a8cdd1b5900561fa860b05e6499c6268dad10d6) (q (ReplayFast.packedGroup 2 0x2b401783131ed6268c31b831100d60fbc080860b0a22061c4638d5b16b237ac078815110e61e4c4178657038a042a002c0030002025c032801c8007000408080071246002400680050022249c35e88c7001e00e402088ad0c6200847c3839b0006247c43e85510f7e32ac566800a801f0004006810100da) (ReplayFast.packedGroup 1 0x1c0008003005e0c440d980050002000c04b869d0039001e000815d0002000c04b801d000e101c2008e3e800f0014001800100ba025c00e869d059e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29391 : (runProg 6 (evenMask 217) (s29391,get4 s29391 0) p29391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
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
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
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
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h64 h78 h79 h92 h94 h96 h103 h106 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u28 := (R u92 Z1394 92)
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
  have good : Claims4 f s29391 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3725,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R (R Z5273 u42 42) u106 106),Z1088,Z1088⟩,⟨Z2067,(R Z6364 u94 94),Z2067,Z2067⟩,(R u117 Z2750 117)⟩,⟨⟨(R u4 Z346 4),Z3884,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1277 121),(R (R Z5465 u42 42) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2276,(R (R Z6686 u64 64) u128 128),Z2276,Z2276⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z587 68),(R (R Z4977 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1566,(R (R Z5775 u42 42) u106 106),Z1566,Z1566⟩,⟨Z2433,Z7170,Z2433,Z2433⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z895,Z5101,Z895,Z895⟩,⟨(R u68 Z1851 68),Z6034,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R (R Z7629 u64 64) u128 128),Z2635,Z2635⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3758,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1135,Z5309,Z1135,Z1135⟩,⟨(R u57 Z2102 57),Z6442,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u117 Z2782 117)⟩,⟨⟨Z387,(R (R Z4919 u15 15) u79 79),Z387,Z387⟩,⟨Z1341,(R (R Z5547 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2308,(R (R Z6805 u64 64) u128 128),Z2308,Z2308⟩,(R u57 Z2947 57)⟩,⟨⟨Z644,(R (R (R (R Z5017 u15 15) u42 42) u79 79) u106 106),Z644,Z644⟩,⟨(R u96 (R u92 Z1638 92) 96),Z5794,(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2467,(R (R Z7289 u64 64) u128 128),Z2467,Z2467⟩,(R (R Z3208 u94 94) u128 128)⟩,⟨⟨(R Z942 u3 3),(R (R Z5149 u42 42) u106 106),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u117 Z1903 117),Z6134,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2678,(R Z7736 u94 94),Z2678,Z2678⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3805,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,(R (R Z5375 u42 42) u106 106),Z1181,Z1181⟩,⟨Z2217,(R Z6542 u94 94),Z2217,Z2217⟩,(R u53 (R u39 Z2820 39) 53)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z4937 u15 15) u79 79),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5665 u42 42) u106 106),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨Z2347,Z6940,Z2347,Z2347⟩,(R u57 Z3002 57)⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5035 u15 15) u79 79),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R Z1736 u2 2) u42 42),Z5843,(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨Z2498,(R Z7444 u94 94),Z2498,Z2498⟩,Z3319⟩,⟨⟨(R u4 Z982 4),Z5189,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1951,Z6222,Z1951,Z1951⟩,⟨Z2706,(R (R Z7795 u64 64) u128 128),Z2706,Z2706⟩,Z3593⟩⟩,⟨⟨⟨Z264,Z3860,Z264,Z264⟩,⟨(R u96 Z1223 96),Z5409,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2238,(R (R Z6626 u64 64) u128 128),Z2238,Z2238⟩,Z2901⟩,⟨⟨(R Z543 u67 67),(R (R Z4959 u15 15) u79 79),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1470,(R (R Z5754 u42 42) u106 106),Z1470,Z1470⟩,⟨(R u78 Z2390 78),(R (R Z7033 u64 64) u128 128),(R u78 Z2390 78),(R u78 Z2390 78)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u96 Z804 96),(R (R Z5056 u15 15) u79 79),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5966,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2576,Z7495,Z2576,Z2576⟩,Z3376⟩,⟨⟨(R u53 Z1036 53),Z5223,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u39 Z1984 39),Z6302,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u53 Z2729 53),Z7837,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3730,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,Z5290,Z1103,Z1103⟩,⟨Z2072,Z6382,Z2072,Z2072⟩,(R u53 Z2754 53)⟩,⟨⟨(R u4 Z353 4),(R (R Z4905 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1288,Z5498,Z1288,Z1288⟩,⟨(R Z2289 u106 106),(R (R Z6698 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u121 Z2932 121)⟩,⟨⟨Z599,(R (R Z4994 u15 15) u79 79),Z599,Z599⟩,⟨(R u96 Z1580 96),(R (R Z5779 u42 42) u106 106),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2450 u79 79),Z7197,(R Z2450 u79 79),(R Z2450 u79 79)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R Z911 u66 66),Z5109,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R u68 Z1859 68),(R Z6062 u94 94),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2659,(R (R Z7659 u64 64) u128 128),Z2659,Z2659⟩,Z3443⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,Z5323,Z1151,Z1151⟩,⟨(R u121 Z2126 121),Z6466,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z405 1),(R (R Z4923 u15 15) u79 79),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1364 u28 28),Z5562,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2319,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2319,Z2319⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z680 78),(R (R Z5022 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1659,Z5807,Z1659,Z1659⟩,⟨(R Z2477 u64 64),(R (R Z7342 u64 64) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R Z3233 u64 64)⟩,⟨⟨Z956,(R (R Z5153 u42 42) u106 106),Z956,Z956⟩,⟨(R u117 Z1917 117),Z6154,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2691,(R (R (R Z7747 u64 64) u94 94) u128 128),Z2691,Z2691⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3827,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1198,(R (R Z5380 u42 42) u106 106),Z1198,Z1198⟩,⟨Z2222,(R Z6558 u94 94),Z2222,Z2222⟩,(R u117 Z2834 117)⟩,⟨⟨(R u78 Z472 78),(R (R Z4944 u15 15) u79 79),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u92 Z1430 92),(R (R Z5670 u42 42) u106 106),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2356,Z6965,Z2356,Z2356⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z5041 u15 15) u79 79),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1760 u66 66) u106 106),Z5856,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,⟨(R Z2504 u128 128),(R (R Z7473 u64 64) u128 128),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3331⟩,⟨⟨(R u68 Z1002 68),Z5194,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1963,Z6238,Z1963,Z1963⟩,⟨Z2714,Z7806,Z2714,Z2714⟩,Z3603⟩⟩,⟨⟨⟨(R Z277 u66 66),Z3868,(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1235,Z5416,Z1235,Z1235⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,Z2908⟩,⟨⟨(R u4 Z551 4),(R (R Z4963 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1496 u94 94),(R (R Z5762 u42 42) u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2402,Z7047,Z2402,Z2402⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z843 65),Z5065,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨Z2585,(R (R Z7538 u64 64) u128 128),Z2585,Z2585⟩,Z3384⟩,⟨⟨(R u117 Z1053 117),(R (R Z5248 u42 42) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u39 Z2001 39),Z6322,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u53 Z2736 53),Z7843,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1124 u94 94),Z5299,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2078 u103 103),(R (R Z6398 u64 64) u128 128),(R Z2078 u103 103),(R Z2078 u103 103)⟩,(R u53 Z2758 53)⟩,⟨⟨(R u68 Z367 68),(R (R (R (R Z4911 u15 15) u42 42) u79 79) u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1312 u28 28),(R (R Z5522 u42 42) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2293,(R (R Z6710 u64 64) u128 128),Z2293,Z2293⟩,(R u121 Z2936 121)⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4999 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1586 96),(R (R Z5783 u42 42) u106 106),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2454,Z7221,Z2454,Z2454⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z916 u66 66),(R (R Z5128 u42 42) u106 106),(R Z916 u66 66),(R Z916 u66 66)⟩,⟨(R u68 Z1864 68),Z6086,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2663,Z7675,Z2663,Z2663⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z3780,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1165,Z5333,Z1165,Z1165⟩,⟨Z2191,Z6482,Z2191,Z2191⟩,Z2806⟩,⟨⟨(R u65 Z422 65),(R (R Z4929 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1373 92),Z5573,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2325,(R (R Z6873 u64 64) u128 128),Z2325,Z2325⟩,(R u121 Z2976 121)⟩,⟨⟨(R u78 Z687 78),(R (R Z5027 u15 15) u79 79),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1692 65),Z5822,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2482,(R (R Z7397 u64 64) u128 128),Z2482,Z2482⟩,Z3256⟩,⟨⟨(R Z966 u67 67),Z5166,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1935,Z6174,Z1935,Z1935⟩,⟨Z2696,(R (R (R Z7758 u64 64) u94 94) u128 128),Z2696,Z2696⟩,Z3550⟩⟩,⟨⟨⟨Z228,Z3833,Z228,Z228⟩,⟨(R u96 Z1210 96),Z5401,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2226,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2226,Z2226⟩,(R u117 Z2847 117)⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R Z4949 u15 15) u79 79),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u92 Z1435 92),Z5689,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2376,(R (R Z6981 u64 64) u128 128),Z2376,Z2376⟩,(R u121 Z3026 121)⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5046 u15 15) u79 79),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R (R Z1764 u66 66) u106 106),Z5865,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z7478 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3352⟩,⟨⟨(R u92 (R u68 Z1010 68) 92),Z5204,(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1969,Z6258,Z1969,Z1969⟩,⟨Z2718,(R (R Z7822 u64 64) u128 128),Z2718,Z2718⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z332 u67 67) u79 79) u103 103),Z3876,(R (R (R Z332 u67 67) u79 79) u103 103),(R (R (R Z332 u67 67) u79 79) u103 103)⟩,⟨(R u57 Z1250 57),Z5424,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2261,Z6654,Z2261,Z2261⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z4969 u15 15) u42 42) u79 79) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1505,(R (R Z5766 u42 42) u106 106),Z1505,Z1505⟩,⟨Z2407,(R (R Z7117 u64 64) u128 128),Z2407,Z2407⟩,(R u92 Z3088 92)⟩,⟨⟨Z859,(R (R Z5078 u42 42) u106 106),Z859,Z859⟩,⟨(R u4 Z1828 4),Z6006,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2606,(R (R Z7565 u64 64) u128 128),Z2606,Z2606⟩,Z3412⟩,⟨⟨(R u117 Z1062 117),Z5254,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u39 Z2032 39),Z6338,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u117 Z2740 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3743,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R Z1128 u94 94),Z5303,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2082,Z6418,Z2082,Z2082⟩,(R u53 Z2762 53)⟩,⟨⟨(R u68 Z377 68),(R (R Z4915 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u92 Z1328 92),(R (R Z5542 u42 42) u106 106),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2299,(R (R Z6763 u64 64) u128 128),Z2299,Z2299⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z632 78),(R (R (R (R Z5013 u15 15) u42 42) u79 79) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1594,(R (R Z5787 u42 42) u106 106),Z1594,Z1594⟩,⟨Z2459,Z7259,Z2459,Z2459⟩,Z3183⟩,⟨⟨Z935,Z5135,Z935,Z935⟩,⟨(R u53 Z1879 53),Z6114,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2668,(R (R Z7684 u64 64) u128 128),Z2668,Z2668⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3789,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,(R (R Z5353 u42 42) u106 106),Z1177,Z1177⟩,⟨Z2198,(R (R Z6491 u64 64) u128 128),Z2198,Z2198⟩,(R u53 Z2810 53)⟩,⟨⟨(R u65 Z430 65),(R (R Z4933 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,Z5585,Z1386,Z1386⟩,⟨Z2342,(R (R Z6883 u64 64) u128 128),Z2342,Z2342⟩,(R Z2998 u106 106)⟩,⟨⟨(R u78 Z696 78),(R (R Z5031 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1706,Z5838,Z1706,Z1706⟩,⟨Z2489,(R (R Z7422 u64 64) u128 128),Z2489,Z2489⟩,(R Z3260 u128 128)⟩,⟨⟨Z970,Z5177,Z970,Z970⟩,⟨Z1945,Z6206,Z1945,Z1945⟩,⟨Z2700,(R (R (R Z7768 u64 64) u94 94) u128 128),Z2700,Z2700⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z253 u2 2) u14 14),Z3841,(R (R Z253 u2 2) u14 14),(R (R Z253 u2 2) u14 14)⟩,⟨(R u96 Z1217 96),Z5405,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,(R Z2881 u64 64)⟩,⟨⟨Z529,(R (R Z4954 u15 15) u79 79),Z529,Z529⟩,⟨Z1447,Z5696,Z1447,Z1447⟩,⟨(R u78 Z2383 78),(R (R Z7008 u64 64) u128 128),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5052 u15 15) u79 79),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1793,Z5872,Z1793,Z1793⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7483,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3359⟩,⟨⟨(R u92 (R u68 Z1016 68) 92),(R (R Z5212 u42 42) u106 106),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1974,Z6286,Z1974,Z1974⟩,⟨(R u53 Z2724 53),(R (R Z7832 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z339 4),Z3880,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5448,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2268 u42 42),(R (R Z6670 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 Z2920 57)⟩,⟨⟨(R u92 (R u68 Z580 68) 92),(R (R Z4973 u15 15) u79 79),(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5771 u42 42) u106 106),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R u39 Z2415 39),Z7160,(R u39 Z2415 39),(R u39 Z2415 39)⟩,(R Z3099 u128 128)⟩,⟨⟨Z882,Z5088,Z882,Z882⟩,⟨(R u4 Z1836 4),Z6022,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,(R (R Z7604 u64 64) u128 128),Z2611,Z2611⟩,Z3420⟩,⟨⟨(R u117 Z1069 117),(R (R Z5269 u42 42) u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2044,(R (R Z6348 u64 64) u128 128),Z2044,Z2044⟩,(R u117 Z2744 117),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3726,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1090,(R (R Z5275 u42 42) u106 106),Z1090,Z1090⟩,⟨Z2068,Z6370,Z2068,Z2068⟩,(R u117 Z2751 117)⟩,⟨⟨(R u4 Z347 4),Z3885,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z5466 u42 42) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2278,(R (R Z6688 u64 64) u128 128),Z2278,Z2278⟩,(R u57 Z2929 57)⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R (R Z4978 u15 15) u79 79),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨Z1568,(R (R Z5776 u42 42) u106 106),Z1568,Z1568⟩,⟨Z2439,(R (R Z7171 u64 64) u128 128),Z2439,Z2439⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z899,Z5103,Z899,Z899⟩,⟨(R u68 Z1853 68),Z6042,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,(R (R Z7631 u64 64) u128 128),Z2639,Z2639⟩,Z3430⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z3759,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1137,Z5312,Z1137,Z1137⟩,⟨(R u121 Z2121 121),(R (R Z6446 u64 64) u128 128),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u117 Z2783 117)⟩,⟨⟨(R u1 Z389 1),(R (R Z4920 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1352,(R (R Z5548 u42 42) u106 106),Z1352,Z1352⟩,⟨Z2313,Z6823,Z2313,Z2313⟩,(R u57 Z2948 57)⟩,⟨⟨Z645,(R (R (R (R Z5018 u15 15) u42 42) u79 79) u106 106),Z645,Z645⟩,⟨(R u96 Z1640 96),Z5795,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2469,(R (R Z7291 u64 64) u128 128),Z2469,Z2469⟩,(R Z3209 u94 94)⟩,⟨⟨Z950,(R (R Z5150 u42 42) u106 106),Z950,Z950⟩,⟨(R u117 Z1905 117),Z6142,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2679,(R Z7739 u94 94),Z2679,Z2679⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3806,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,(R (R Z5376 u42 42) u106 106),Z1182,Z1182⟩,⟨Z2219,(R Z6546 u94 94),Z2219,Z2219⟩,(R u53 Z2821 53)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z4938 u15 15) u79 79),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z5666 u42 42) u106 106),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨Z2348,Z6941,Z2348,Z2348⟩,(R u57 Z3003 57)⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5036 u15 15) u79 79),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1738 u2 2) u42 42),Z5846,(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,⟨(R Z2501 u128 128),(R Z7447 u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3321⟩,⟨⟨(R u4 Z986 4),Z5191,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1952,Z6226,Z1952,Z1952⟩,⟨Z2709,(R (R Z7796 u64 64) u128 128),Z2709,Z2709⟩,Z3594⟩⟩,⟨⟨⟨(R u78 Z268 78),Z3861,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1226 96),Z5411,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2239,(R (R Z6628 u64 64) u128 128),Z2239,Z2239⟩,Z2904⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4960 u15 15) u79 79),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1472,(R (R Z5755 u42 42) u106 106),Z1472,Z1472⟩,⟨(R u78 Z2394 78),(R (R Z7035 u64 64) u128 128),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3050⟩,⟨⟨Z811,Z5057,Z811,Z811⟩,⟨(R Z1815 u67 67),Z5970,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2577,(R (R Z7511 u64 64) u128 128),Z2577,Z2577⟩,Z3378⟩,⟨⟨(R u53 Z1038 53),(R (R Z5225 u42 42) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u39 Z1986 39),(R Z6310 u94 94),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u53 Z2731 53),(R (R Z7839 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3732,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨Z2073,Z6386,Z2073,Z2073⟩,(R u53 Z2755 53)⟩,⟨⟨(R u68 Z361 68),(R (R Z4906 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,Z5502,Z1305,Z1305⟩,⟨(R Z2290 u106 106),(R (R Z6700 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u121 Z2933 121)⟩,⟨⟨Z618,(R (R Z4995 u15 15) u79 79),Z618,Z618⟩,⟨(R u96 Z1581 96),(R (R Z5780 u42 42) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z7201 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R Z913 u66 66),Z5111,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨(R u68 Z1860 68),Z6074,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2660,(R (R Z7666 u64 64) u128 128),Z2660,Z2660⟩,Z3445⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3775,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1158,Z5325,Z1158,Z1158⟩,⟨(R u121 Z2128 121),Z6470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u117 Z2787 117)⟩,⟨⟨(R u65 Z415 65),(R (R Z4925 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1369 92),Z5564,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2321,(R (R Z6855 u64 64) u128 128),Z2321,Z2321⟩,(R u57 Z2955 57)⟩,⟨⟨(R u78 Z682 78),(R (R Z5023 u15 15) u79 79),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u1 Z1663 1),Z5815,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2478 u64 64),(R (R (R Z7361 u64 64) u94 94) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨Z958,(R (R Z5154 u42 42) u106 106),Z958,Z958⟩,⟨Z1924,Z6158,Z1924,Z1924⟩,⟨Z2693,(R (R (R Z7753 u64 64) u94 94) u128 128),Z2693,Z2693⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3828,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),Z5391,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2223,(R Z6562 u94 94),Z2223,Z2223⟩,(R u117 Z2836 117)⟩,⟨⟨(R u78 Z478 78),(R (R Z4945 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u96 (R u92 Z1431 92) 96),(R (R Z5671 u42 42) u106 106),(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2362,(R (R Z6970 u64 64) u128 128),Z2362,Z2362⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5043 u15 15) u79 79),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1761 u66 66),Z5859,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R Z2505 u128 128),Z7474,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3337⟩,⟨⟨(R u92 (R u68 Z1004 68) 92),(R (R Z5198 u42 42) u106 106),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1964,Z6242,Z1964,Z1964⟩,⟨Z2715,(R (R Z7807 u64 64) u128 128),Z2715,Z2715⟩,Z3609⟩⟩,⟨⟨⟨(R (R Z302 u3 3) u15 15),Z3873,(R (R Z302 u3 3) u15 15),(R (R Z302 u3 3) u15 15)⟩,⟨(R u57 Z1239 57),Z5417,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,Z6642,Z2247,Z2247⟩,(R Z2909 u128 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z4964 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1497 u94 94),(R (R Z5763 u42 42) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u39 Z2403 39),Z7048,(R u39 Z2403 39),(R u39 Z2403 39)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u65 Z845 65),Z5072,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),(R Z5990 u94 94),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z7554,Z2598,Z2598⟩,Z3385⟩,⟨⟨(R u117 Z1056 117),Z5250,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u39 Z2002 39),Z6326,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u117 Z2737 117),(R (R Z7845 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1125,Z5300,Z1125,Z1125⟩,⟨(R Z2079 u103 103),Z6402,(R Z2079 u103 103),(R Z2079 u103 103)⟩,(R u53 Z2759 53)⟩,⟨⟨(R u68 Z371 68),(R (R Z4912 u15 15) u79 79),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u92 Z1316 92),Z5526,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R Z2294 u106 106),Z6716,(R Z2294 u106 106),(R Z2294 u106 106)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z5000 u15 15) u79 79),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u96 Z1588 96),(R (R Z5784 u42 42) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2455,(R (R Z7226 u64 64) u128 128),Z2455,Z2455⟩,(R Z3180 u64 64)⟩,⟨⟨Z917,Z5130,Z917,Z917⟩,⟨Z1865,(R (R Z6098 u64 64) u128 128),Z1865,Z1865⟩,⟨Z2665,(R (R Z7677 u64 64) u128 128),Z2665,Z2665⟩,Z3471⟩⟩,⟨⟨⟨Z175,Z3784,Z175,Z175⟩,⟨Z1169,Z5334,Z1169,Z1169⟩,⟨Z2193,Z6486,Z2193,Z2193⟩,(R u53 Z2807 53)⟩,⟨⟨(R u65 Z424 65),(R (R Z4930 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1375 92),Z5575,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2328,(R (R Z6877 u64 64) u128 128),Z2328,Z2328⟩,(R u121 Z2977 121)⟩,⟨⟨(R u78 Z689 78),(R (R Z5028 u15 15) u79 79),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),Z5826,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2484,Z7405,Z2484,Z2484⟩,Z3257⟩,⟨⟨(R Z967 u67 67),Z5168,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1937,Z6178,Z1937,Z1937⟩,⟨Z2697,(R (R (R Z7762 u64 64) u94 94) u128 128),Z2697,Z2697⟩,Z3563⟩⟩,⟨⟨⟨Z244,Z3835,Z244,Z244⟩,⟨Z1212,Z5402,Z1212,Z1212⟩,⟨Z2228,Z6578,Z2228,Z2228⟩,Z2859⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z4950 u15 15) u79 79),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5693,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2377,(R Z6995 u94 94),Z2377,Z2377⟩,(R u121 Z3027 121)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5047 u15 15) u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1765,Z5867,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7479,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3353⟩,⟨⟨(R u68 Z1012 68),Z5207,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1971,Z6270,Z1971,Z1971⟩,⟨(R u53 Z2721 53),(R (R Z7826 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3632⟩⟩,⟨⟨⟨(R (R (R Z333 u67 67) u79 79) u103 103),Z3877,(R (R (R Z333 u67 67) u79 79) u103 103),(R (R (R Z333 u67 67) u79 79) u103 103)⟩,⟨(R u57 Z1251 57),Z5429,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2264 u42 42),Z6658,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 Z2916 57)⟩,⟨⟨(R Z569 u28 28),(R (R Z4970 u15 15) u79 79),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1507,(R (R Z5768 u42 42) u106 106),Z1507,Z1507⟩,⟨(R u39 Z2409 39),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u39 Z2409 39),(R u39 Z2409 39)⟩,(R u92 Z3093 92)⟩,⟨⟨Z864,Z5081,Z864,Z864⟩,⟨(R u4 Z1831 4),Z6010,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2607,(R (R Z7566 u64 64) u128 128),Z2607,Z2607⟩,Z3413⟩,⟨⟨(R u117 Z1064 117),Z5256,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u39 Z2033 39),Z6342,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u117 Z2741 117),(R (R Z7850 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),Z3745,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1129,Z5304,Z1129,Z1129⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,(R u53 Z2763 53)⟩,⟨⟨(R u68 Z378 68),(R (R Z4916 u15 15) u79 79),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u92 Z1329 92),(R (R Z5543 u42 42) u106 106),(R u92 Z1329 92),(R u92 Z1329 92)⟩,⟨Z2300,Z6781,Z2300,Z2300⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z633 78),(R (R (R (R Z5014 u15 15) u42 42) u79 79) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1597,Z5789,Z1597,Z1597⟩,⟨Z2461,(R (R Z7264 u64 64) u128 128),Z2461,Z2461⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z938 u3 3),Z5136,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6118,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2671,(R (R Z7686 u64 64) u128 128),Z2671,Z2671⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3799,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1178,Z5356,Z1178,Z1178⟩,⟨Z2207,(R (R Z6492 u64 64) u128 128),Z2207,Z2207⟩,(R u53 Z2817 53)⟩,⟨⟨(R u65 Z431 65),(R (R Z4934 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5586,Z1393,Z1393⟩,⟨Z2344,Z6895,Z2344,Z2344⟩,Z2999⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z5032 u15 15) u79 79),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1712,Z5839,Z1712,Z1712⟩,⟨Z2491,Z7428,Z2491,Z2491⟩,(R Z3261 u128 128)⟩,⟨⟨(R u4 Z973 4),Z5181,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1947,Z6210,Z1947,Z1947⟩,⟨Z2703,(R (R Z7781 u64 64) u128 128),Z2703,Z2703⟩,Z3577⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),Z3854,(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u96 Z1219 96),Z5406,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2234,Z6606,Z2234,Z2234⟩,Z2882⟩,⟨⟨Z535,(R (R (R (R Z4956 u15 15) u42 42) u79 79) u106 106),Z535,Z535⟩,⟨Z1450,Z5698,Z1450,Z1450⟩,⟨(R u78 Z2384 78),(R (R Z7021 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u78 Z799 78),(R (R Z5053 u15 15) u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1799,Z5954,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7485 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3372⟩,⟨⟨Z1023,Z5215,Z1023,Z1023⟩,⟨Z1975,(R (R Z6290 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u53 Z2725 53),Z7833,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z340 4),Z3881,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z5449,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2273,Z6674,Z2273,Z2273⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z4974 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5772 u42 42) u106 106),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u39 Z2418 39),(R (R Z7162 u64 64) u128 128),(R u39 Z2418 39),(R u39 Z2418 39)⟩,Z3105⟩,⟨⟨(R Z885 u2 2),Z5090,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨(R u4 Z1837 4),(R (R Z6026 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,(R (R Z7617 u64 64) u128 128),Z2613,Z2613⟩,Z3422⟩,⟨⟨Z1076,(R (R Z5270 u42 42) u106 106),Z1076,Z1076⟩,⟨Z2047,Z6350,Z2047,Z2047⟩,(R u117 Z2745 117),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3727,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1093,(R (R Z5276 u42 42) u106 106),Z1093,Z1093⟩,⟨Z2070,Z6374,Z2070,Z2070⟩,(R u117 Z2752 117)⟩,⟨⟨(R u4 Z351 4),Z3886,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),(R (R Z5469 u42 42) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,Z6690,Z2285,Z2285⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z590 68),(R (R (R (R Z4992 u15 15) u42 42) u79 79) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1571,(R (R Z5777 u42 42) u106 106),Z1571,Z1571⟩,⟨(R Z2448 u103 103),(R (R Z7172 u64 64) u128 128),(R Z2448 u103 103),(R Z2448 u103 103)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z901,(R (R Z5105 u42 42) u106 106),Z901,Z901⟩,⟨(R u68 Z1854 68),Z6046,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,(R (R Z7632 u64 64) u128 128),Z2645,Z2645⟩,Z3432⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3761,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1143,Z5313,Z1143,Z1143⟩,⟨(R u121 Z2123 121),(R Z6454 u94 94),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u117 Z2784 117)⟩,⟨⟨(R u1 Z392 1),(R (R Z4921 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R (R Z5549 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2316,(R (R Z6828 u64 64) u128 128),Z2316,Z2316⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z651 u79 79),(R (R (R (R Z5019 u15 15) u42 42) u79 79) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u92 Z1649 92) 96),Z5801,(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2472,(R (R Z7292 u64 64) u128 128),Z2472,Z2472⟩,Z3211⟩,⟨⟨Z952,(R (R Z5151 u42 42) u106 106),Z952,Z952⟩,⟨(R u117 Z1907 117),Z6146,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2683,(R (R (R Z7740 u64 64) u94 94) u128 128),Z2683,Z2683⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3823,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1186,(R (R Z5378 u42 42) u106 106),Z1186,Z1186⟩,⟨Z2220,(R Z6550 u94 94),Z2220,Z2220⟩,(R u53 (R u39 Z2822 39) 53)⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z4940 u15 15) u79 79),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z5667 u42 42) u106 106),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨Z2350,(R (R Z6945 u64 64) u128 128),Z2350,Z2350⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5038 u15 15) u79 79),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1744,Z5852,Z1744,Z1744⟩,⟨Z2502,(R (R (R Z7452 u64 64) u94 94) u128 128),Z2502,Z2502⟩,Z3323⟩,⟨⟨(R u4 Z989 4),Z5192,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1961,(R (R Z6230 u64 64) u128 128),Z1961,Z1961⟩,⟨Z2710,Z7797,Z2710,Z2710⟩,Z3596⟩⟩,⟨⟨⟨(R u78 Z269 78),Z3862,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1228 96),Z5412,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2240,Z6630,Z2240,Z2240⟩,(R Z2906 u128 128)⟩,⟨⟨Z546,(R (R Z4961 u15 15) u79 79),Z546,Z546⟩,⟨Z1473,(R (R Z5759 u42 42) u106 106),Z1473,Z1473⟩,⟨(R Z2395 u106 106),(R (R Z7036 u64 64) u128 128),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3052⟩,⟨⟨(R u1 Z814 1),Z5058,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1816 u67 67) u103 103),Z5974,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z2581,(R Z7522 u94 94),Z2581,Z2581⟩,Z3380⟩,⟨⟨(R u53 Z1039 53),Z5228,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u39 Z1995 39),Z6314,(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u53 Z2732 53),(R (R Z7841 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1118,Z5297,Z1118,Z1118⟩,⟨Z2076,Z6390,Z2076,Z2076⟩,(R u53 Z2756 53)⟩,⟨⟨(R u68 Z365 68),(R (R Z4907 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1310 u28 28),Z5505,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R Z2291 u106 106),Z6702,(R Z2291 u106 106),(R Z2291 u106 106)⟩,(R u121 Z2934 121)⟩,⟨⟨Z619,(R (R Z4997 u15 15) u79 79),Z619,Z619⟩,⟨(R u96 Z1583 96),(R (R Z5781 u42 42) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R (R Z2452 u79 79) u103 103),Z7209,(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,Z3158⟩,⟨⟨(R Z914 u66 66),Z5113,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u68 Z1862 68),Z6078,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2661,Z7667,Z2661,Z2661⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3776,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1161,Z5326,Z1161,Z1161⟩,⟨(R Z2131 u106 106),Z6474,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u117 Z2788 117)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4927 u15 15) u42 42) u79 79) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1370 92),Z5570,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2322,(R (R Z6862 u64 64) u128 128),Z2322,Z2322⟩,(R u121 Z2973 121)⟩,⟨⟨(R u78 Z683 78),(R (R Z5024 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1677 1),Z5816,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2479 u64 64),(R (R Z7387 u64 64) u128 128),(R Z2479 u64 64),(R Z2479 u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨Z961,(R (R Z5155 u42 42) u106 106),Z961,Z961⟩,⟨Z1926,Z6162,Z1926,Z1926⟩,⟨Z2694,(R Z7754 u94 94),Z2694,Z2694⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3829,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1207 u32 32),Z5393,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2224,Z2224⟩,(R u117 Z2843 117)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z4946 u15 15) u79 79),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z5675,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨(R (R Z2370 u14 14) u42 42),Z6976,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),(R (R Z5044 u15 15) u79 79),(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1762 u66 66) u106 106),Z5861,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R Z2506 u128 128),Z7475,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3341⟩,⟨⟨(R u68 Z1006 68),Z5200,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1965,Z6246,Z1965,Z1965⟩,⟨Z2716,(R (R Z7814 u64 64) u128 128),Z2716,Z2716⟩,Z3610⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),Z3874,(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨(R u57 Z1242 57),Z5419,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6646,Z2248,Z2248⟩,(R Z2910 u128 128)⟩,⟨⟨(R u4 Z557 4),(R (R Z4965 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1498 u94 94),(R (R Z5764 u42 42) u106 106),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2404,Z7076,Z2404,Z2404⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨(R u65 Z849 65),Z5073,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5994,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2601,(R (R Z7556 u64 64) u128 128),Z2601,Z2601⟩,Z3386⟩,⟨⟨(R u117 Z1058 117),Z5251,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u39 Z2003 39),Z6330,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u117 Z2738 117),Z7846,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1126 u94 94),Z5301,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2080 u103 103),(R Z6410 u94 94),(R Z2080 u103 103),(R Z2080 u103 103)⟩,(R u53 Z2760 53)⟩,⟨⟨(R u68 Z372 68),(R (R Z4913 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u92 Z1317 92),Z5528,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2295,Z6725,Z2295,Z2295⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5001 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1590,(R (R Z5785 u42 42) u106 106),Z1590,Z1590⟩,⟨Z2456,(R (R Z7237 u64 64) u128 128),Z2456,Z2456⟩,(R Z3181 u64 64)⟩,⟨⟨Z926,Z5131,Z926,Z926⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨Z2666,Z7679,Z2666,Z2666⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3786,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1174,Z5336,Z1174,Z1174⟩,⟨Z2194,(R (R Z6489 u64 64) u128 128),Z2194,Z2194⟩,(R u53 Z2808 53)⟩,⟨⟨(R u65 Z427 65),(R (R Z4931 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1377 92),Z5576,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2334,(R (R Z6880 u64 64) u128 128),Z2334,Z2334⟩,(R u121 Z2979 121)⟩,⟨⟨(R u78 Z691 78),(R (R Z5029 u15 15) u79 79),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1698 65),Z5836,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2485,(R (R Z7410 u64 64) u128 128),Z2485,Z2485⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z968 u67 67),Z5170,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1939,Z6186,Z1939,Z1939⟩,⟨Z2698,(R (R (R Z7765 u64 64) u94 94) u128 128),Z2698,Z2698⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),Z3837,(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u96 Z1213 96),Z5403,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,Z6582,Z2230,Z2230⟩,Z2878⟩,⟨⟨(R Z517 u3 3),(R (R Z4951 u15 15) u79 79),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z5694,(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨(R u78 Z2378 78),(R Z6998 u94 94),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5049 u15 15) u79 79),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u39 Z1782 39),Z5868,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7480,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3355⟩,⟨⟨(R u92 (R u68 Z1013 68) 92),Z5208,(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1972,Z6278,Z1972,Z1972⟩,⟨(R u53 Z2722 53),(R (R Z7829 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3633⟩⟩,⟨⟨⟨Z334,Z3878,Z334,Z334⟩,⟨(R u121 Z1265 121),Z5430,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2266 u42 42),Z6662,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z574 68),(R (R Z4971 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1509,(R (R Z5769 u42 42) u106 106),Z1509,Z1509⟩,⟨(R u39 Z2412 39),(R (R Z7144 u64 64) u128 128),(R u39 Z2412 39),(R u39 Z2412 39)⟩,(R u92 Z3094 92)⟩,⟨⟨Z877,Z5082,Z877,Z877⟩,⟨(R u4 Z1833 4),Z6014,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2608,(R (R Z7577 u64 64) u128 128),Z2608,Z2608⟩,Z3415⟩,⟨⟨(R u117 Z1065 117),Z5257,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u39 Z2038 39),(R (R Z6345 u64 64) u128 128),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u117 Z2742 117),(R (R Z7851 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),Z3746,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1132,Z5305,Z1132,Z1132⟩,⟨(R u57 Z2095 57),Z6430,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u117 Z2780 117)⟩,⟨⟨(R u68 Z379 68),(R (R Z4917 u15 15) u79 79),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u92 Z1330 92),(R (R Z5544 u42 42) u106 106),(R u92 Z1330 92),(R u92 Z1330 92)⟩,⟨Z2302,Z6787,Z2302,Z2302⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z634 78),(R (R (R (R Z5015 u15 15) u42 42) u79 79) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1605 u79 79),Z5792,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2463,(R (R Z7282 u64 64) u128 128),Z2463,Z2463⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R Z940 u3 3),Z5137,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u53 Z1888 53),Z6122,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2672,(R (R Z7687 u64 64) u128 128),Z2672,Z2672⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3801,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,(R (R Z5373 u42 42) u106 106),Z1179,Z1179⟩,⟨Z2210,(R Z6534 u94 94),Z2210,Z2210⟩,(R u53 (R u39 Z2818 39) 53)⟩,⟨⟨Z436,(R (R Z4935 u15 15) u79 79),Z436,Z436⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5663 u42 42) u106 106),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2345,Z6911,Z2345,Z2345⟩,(R u57 Z3000 57)⟩,⟨⟨(R u78 Z700 78),(R (R Z5033 u15 15) u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R (R Z1734 u2 2) u42 42),Z5841,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,⟨Z2493,Z7429,Z2493,Z2493⟩,Z3263⟩,⟨⟨(R u4 Z976 4),Z5182,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1948,Z6214,Z1948,Z1948⟩,⟨Z2704,(R (R Z7786 u64 64) u128 128),Z2704,Z2704⟩,Z3589⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3858,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1221,Z5407,Z1221,Z1221⟩,⟨Z2236,Z6614,Z2236,Z2236⟩,(R Z2883 u64 64)⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4957 u15 15) u79 79),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1455,Z5699,Z1455,Z1455⟩,⟨Z2388,(R (R Z7026 u64 64) u128 128),Z2388,Z2388⟩,(R u121 Z3039 121)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5054 u15 15) u79 79),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1805,Z5958,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7487 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3373⟩,⟨⟨(R u53 Z1027 53),Z5216,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1976,Z6294,Z1976,Z1976⟩,⟨(R u53 Z2726 53),Z7834,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 Z341 4),Z3882,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1274 121),Z5450,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2274,Z6678,Z2274,Z2274⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z4975 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1553,(R (R Z5773 u42 42) u106 106),Z1553,Z1553⟩,⟨Z2428,(R (R Z7166 u64 64) u128 128),Z2428,Z2428⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z887 u2 2),(R (R Z5092 u42 42) u106 106),(R Z887 u2 2),(R Z887 u2 2)⟩,⟨(R u4 Z1838 4),(R (R Z6028 u64 64) u128 128),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,(R (R Z7622 u64 64) u128 128),Z2623,Z2623⟩,Z3424⟩,⟨⟨Z1084,(R (R Z5271 u42 42) u106 106),Z1084,Z1084⟩,⟨Z2050,Z6354,Z2050,Z2050⟩,(R u117 Z2747 117),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3729,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1098,Z5285,Z1098,Z1098⟩,⟨Z2071,Z6378,Z2071,Z2071⟩,Z2753⟩,⟨⟨(R u4 Z352 4),(R (R Z4904 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1282,Z5493,Z1282,Z1282⟩,⟨Z2287,Z6694,Z2287,Z2287⟩,(R u121 Z2931 121)⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R (R Z4993 u15 15) u79 79),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R (R Z1578 u15 15) u32 32),(R (R Z5778 u42 42) u106 106),(R (R Z1578 u15 15) u32 32),(R (R Z1578 u15 15) u32 32)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7196,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z908,Z5108,Z908,Z908⟩,⟨(R u68 Z1857 68),Z6054,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,(R (R (R Z7651 u64 64) u94 94) u128 128),Z2649,Z2649⟩,Z3441⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R (R Z5317 u42 42) u106 106),Z1146,Z1146⟩,⟨(R u121 Z2125 121),(R Z6456 u94 94),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u117 Z2785 117)⟩,⟨⟨(R u1 Z398 1),(R (R Z4922 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R Z5550 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2318,(R Z6845 u94 94),Z2318,Z2318⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z679 78),(R (R (R (R Z5020 u15 15) u42 42) u79 79) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5802,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2475 u64 64),(R (R Z7306 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R Z3232 u64 64)⟩,⟨⟨Z954,(R (R Z5152 u42 42) u106 106),Z954,Z954⟩,⟨(R u117 Z1914 117),Z6150,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,(R Z7745 u94 94),Z2684,Z2684⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3826,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1195,(R (R Z5379 u42 42) u106 106),Z1195,Z1195⟩,⟨Z2221,(R Z6554 u94 94),Z2221,Z2221⟩,(R u117 Z2833 117)⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R (R Z4942 u15 15) u42 42) u79 79) u106 106),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R u92 Z1429 92),(R (R Z5668 u42 42) u106 106),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2351,Z6953,Z2351,Z2351⟩,(R u57 Z3011 57)⟩,⟨⟨Z758,(R (R Z5039 u15 15) u79 79),Z758,Z758⟩,⟨Z1750,Z5855,Z1750,Z1750⟩,⟨(R Z2503 u128 128),(R (R Z7460 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3325⟩,⟨⟨(R u68 Z999 68),Z5193,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1962,Z6234,Z1962,Z1962⟩,⟨Z2713,Z7801,Z2713,Z2713⟩,Z3601⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3866,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1231,Z5414,Z1231,Z1231⟩,⟨Z2241,Z6634,Z2241,Z2241⟩,(R Z2907 u128 128)⟩,⟨⟨(R u4 Z548 4),(R (R Z4962 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1495 u94 94),(R (R Z5761 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2401,Z7038,Z2401,Z2401⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z840 65),(R (R Z5063 u42 42) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5978,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z2582,(R (R (R Z7530 u64 64) u94 94) u128 128),Z2582,Z2582⟩,Z3382⟩,⟨⟨(R u53 Z1041 53),Z5234,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u39 Z1998 39),Z6318,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u53 Z2735 53),(R (R Z7842 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1123 u94 94),Z5298,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u103 103),Z6394,(R Z2077 u103 103),(R Z2077 u103 103)⟩,(R u53 Z2757 53)⟩,⟨⟨(R u68 Z366 68),(R (R Z4909 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1311 u28 28),Z5508,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R Z2292 u106 106),(R (R Z6706 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4998 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u96 Z1584 96),(R (R Z5782 u42 42) u106 106),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2453 u79 79) u103 103),(R (R Z7214 u64 64) u128 128),(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,Z3178⟩,⟨⟨(R Z915 u66 66),Z5114,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨(R u68 Z1863 68),Z6082,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2662,(R (R Z7672 u64 64) u128 128),Z2662,Z2662⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3778,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1163,(R (R Z5330 u42 42) u106 106),Z1163,Z1163⟩,⟨Z2189,Z6478,Z2189,Z2189⟩,(R u117 Z2789 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z4928 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1372 92),Z5571,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2323,(R (R Z6868 u64 64) u128 128),Z2323,Z2323⟩,(R u121 Z2974 121)⟩,⟨⟨(R u78 Z685 78),(R (R Z5025 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2481,(R (R Z7391 u64 64) u128 128),Z2481,Z2481⟩,Z3237⟩,⟨⟨(R Z964 u67 67),(R (R Z5156 u42 42) u106 106),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1928,(R (R Z6166 u64 64) u128 128),Z1928,Z1928⟩,⟨Z2695,(R Z7756 u94 94),Z2695,Z2695⟩,Z3546⟩⟩,⟨⟨⟨Z225,Z3830,Z225,Z225⟩,⟨(R Z1208 u32 32),Z5399,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2225,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2225,Z2225⟩,(R u117 Z2845 117)⟩,⟨⟨Z509,(R (R Z4948 u15 15) u79 79),Z509,Z509⟩,⟨(R u96 (R u92 Z1433 92) 96),Z5676,(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨(R (R Z2371 u14 14) u42 42),Z6977,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,(R u57 Z3015 57)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),(R (R Z5045 u15 15) u79 79),(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R (R Z1763 u66 66) u106 106),Z5862,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7476,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3351⟩,⟨⟨(R u68 Z1008 68),Z5201,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1968,(R Z6254 u94 94),Z1968,Z1968⟩,⟨Z2717,Z7821,Z2717,Z2717⟩,Z3613⟩⟩,⟨⟨⟨(R (R (R Z329 u67 67) u79 79) u103 103),Z3875,(R (R (R Z329 u67 67) u79 79) u103 103),(R (R (R Z329 u67 67) u79 79) u103 103)⟩,⟨(R u57 Z1248 57),(R (R Z5421 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R (R Z6650 u64 64) u128 128),Z2252,Z2252⟩,(R Z2911 u128 128)⟩,⟨⟨(R u4 Z561 4),(R (R Z4967 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1499,(R (R Z5765 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u39 Z2406 39),Z7077,(R u39 Z2406 39),(R u39 Z2406 39)⟩,(R u92 Z3087 92)⟩,⟨⟨(R u65 Z851 65),Z5076,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),Z6002,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2602,(R (R Z7560 u64 64) u128 128),Z2602,Z2602⟩,Z3390⟩,⟨⟨(R u117 Z1059 117),Z5252,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2030,Z6334,Z2030,Z2030⟩,⟨(R u117 Z2739 117),(R (R Z7847 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3741,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1127 u94 94),Z5302,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2081 u103 103),Z6414,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u53 Z2761 53)⟩,⟨⟨(R u68 Z373 68),(R (R Z4914 u15 15) u79 79),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1322,Z5531,Z1322,Z1322⟩,⟨Z2297,Z6745,Z2297,Z2297⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z631 78),(R (R (R (R Z5012 u15 15) u42 42) u79 79) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1592,(R (R Z5786 u42 42) u106 106),Z1592,Z1592⟩,⟨Z2458,(R (R (R Z7256 u64 64) u94 94) u128 128),Z2458,Z2458⟩,(R Z3182 u64 64)⟩,⟨⟨Z928,Z5134,Z928,Z928⟩,⟨(R u53 (R u39 Z1874 39) 53),Z6110,(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨Z2667,(R (R Z7681 u64 64) u128 128),Z2667,Z2667⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3787,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,Z5339,Z1176,Z1176⟩,⟨Z2196,(R (R Z6490 u64 64) u128 128),Z2196,Z2196⟩,(R u53 (R u39 Z2809 39) 53)⟩,⟨⟨(R u65 Z428 65),(R (R Z4932 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5583,Z1379,Z1379⟩,⟨Z2336,(R (R Z6882 u64 64) u128 128),Z2336,Z2336⟩,(R u121 Z2981 121)⟩,⟨⟨(R u78 Z693 78),(R (R Z5030 u15 15) u79 79),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u65 Z1700 65),Z5837,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2487,Z7417,Z2487,Z2487⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z969 u67 67),Z5176,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1942,(R Z6194 u94 94),Z1942,Z1942⟩,⟨Z2699,(R (R (R Z7767 u64 64) u94 94) u128 128),Z2699,Z2699⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z3839,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u96 Z1216 96),Z5404,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2232,(R (R Z6598 u64 64) u128 128),Z2232,Z2232⟩,(R Z2880 u64 64)⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R (R Z4952 u15 15) u79 79),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R u92 Z1444 92),Z5695,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2382,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2382,Z2382⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z797 78),(R (R Z5051 u15 15) u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1789 u3 3),Z5871,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7482 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3357⟩,⟨⟨(R u68 Z1015 68),Z5210,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1973,Z6282,Z1973,Z1973⟩,⟨(R u53 Z2723 53),(R (R Z7831 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z335 4),Z3879,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R (R Z5444 u42 42) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2267,Z6666,Z2267,Z2267⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z4972 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1518,(R (R Z5770 u42 42) u106 106),Z1518,Z1518⟩,⟨Z2413,Z7149,Z2413,Z2413⟩,(R u92 Z3098 92)⟩,⟨⟨Z879,Z5087,Z879,Z879⟩,⟨(R u4 Z1834 4),Z6018,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2609,(R (R (R Z7596 u64 64) u94 94) u128 128),Z2609,Z2609⟩,Z3417⟩,⟨⟨(R u117 Z1067 117),(R (R Z5268 u42 42) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2041,(R (R Z6346 u64 64) u128 128),Z2041,Z2041⟩,(R u117 Z2743 117),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z3756,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1134,Z5306,Z1134,Z1134⟩,⟨(R u57 Z2100 57),Z6434,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u117 Z2781 117)⟩,⟨⟨Z384,(R (R Z4918 u15 15) u79 79),Z384,Z384⟩,⟨(R Z1339 u94 94),(R (R Z5545 u42 42) u106 106),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2304,(R (R Z6792 u64 64) u128 128),Z2304,Z2304⟩,Z2946⟩,⟨⟨(R u78 Z635 78),(R (R (R (R Z5016 u15 15) u42 42) u79 79) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5793,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2465,(R (R Z7286 u64 64) u128 128),Z2465,Z2465⟩,(R (R Z3207 u94 94) u128 128)⟩,⟨⟨(R Z941 u3 3),(R (R Z5148 u42 42) u106 106),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u53 Z1891 53),(R Z6130 u94 94),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2677,(R Z7735 u94 94),Z2677,Z2677⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3803,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,(R (R Z5374 u42 42) u106 106),Z1180,Z1180⟩,⟨Z2216,(R Z6538 u94 94),Z2216,Z2216⟩,(R u53 Z2819 53)⟩,⟨⟨Z440,(R (R Z4936 u15 15) u79 79),Z440,Z440⟩,⟨(R u92 Z1424 92),(R (R Z5664 u42 42) u106 106),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2346,Z6934,Z2346,Z2346⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5034 u15 15) u79 79),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R Z1735 u2 2),Z5842,(R Z1735 u2 2),(R Z1735 u2 2)⟩,⟨Z2495,(R (R Z7433 u64 64) u128 128),Z2495,Z2495⟩,Z3317⟩,⟨⟨(R u4 Z980 4),Z5186,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1950,Z6218,Z1950,Z1950⟩,⟨Z2705,(R (R Z7790 u64 64) u128 128),Z2705,Z2705⟩,Z3591⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3859,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u96 Z1222 96),Z5408,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2237,Z6622,Z2237,Z2237⟩,Z2895⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z4958 u15 15) u79 79),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1469,(R (R Z5753 u42 42) u106 106),Z1469,Z1469⟩,⟨(R u78 Z2389 78),(R (R Z7030 u64 64) u128 128),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u96 Z803 96),(R (R Z5055 u15 15) u79 79),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1813 u67 67) u103 103),Z5962,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨Z2560,(R (R Z7488 u64 64) u128 128),Z2560,Z2560⟩,Z3375⟩,⟨⟨(R u53 Z1032 53),Z5221,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u39 Z1982 39),Z6298,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u53 Z2728 53),(R (R Z7836 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z345 4),Z3883,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1276 121),Z5453,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2275,Z6682,Z2275,Z2275⟩,(R u57 Z2926 57)⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R (R Z4976 u15 15) u79 79),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨Z1564,(R (R Z5774 u42 42) u106 106),Z1564,Z1564⟩,⟨Z2430,(R (R Z7169 u64 64) u128 128),Z2430,Z2430⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R Z888 u2 2),Z5100,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u68 Z1848 68),Z6030,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,(R (R Z7626 u64 64) u128 128),Z2634,Z2634⟩,Z3425⟩,⟨⟨Z1087,(R (R Z5272 u42 42) u106 106),Z1087,Z1087⟩,⟨Z2056,(R Z6362 u94 94),Z2056,Z2056⟩,(R u117 Z2748 117),Z3721⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29391 ok29391)
