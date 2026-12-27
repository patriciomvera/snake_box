import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s29840 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309885) (lf 155653) (lf 155653)) (node (lf 125906229469349) (lf 9298086849239174463532) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217785703672605851654) (lf 1022425976460066828) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 7231916391796985692180) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1384581) (lf 3539315) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 1026919679140855860) (lf 103915728511141) (lf 103915728511141)) (node (lf 936862535504150670) (lf 1022413883174158368) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16175194287) (lf 8560009910810986151962) (lf 16175194287) (lf 16175194287))) (node (node (lf 14027202705) (lf 1135006071070359604) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 138552693194836) (lf 3691421747) (lf 3691421747)) (node (lf 5973401623) (lf 140752723673156) (lf 5973401623) (lf 5973401623)) (node (lf 8389566549) (lf 1153029267752779812) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698373275) (lf 116554675683335) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 9371909873022863589454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 7010438366023221690382) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 1153035867104346182) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 1035923583082487942) (lf 11677564974) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028807) (lf 1022431474152505358) (lf 7047028807) (lf 7047028807)) (node (lf 811051) (lf 1153035863748902932) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 3359103) (lf 13624254603) (lf 13624254603)) (node (lf 34637904994343) (lf 17046683702) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595529) (lf 1022431475628900388) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363505) (lf 1153040262198132762) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 927843786745823290) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 139652607492186) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287348821) (lf 5903597691702104670220) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800631) (lf 1153040263003439142) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894349) (lf 119855693889626) (lf 12684894349) (lf 12684894349)) (node (lf 12685058221) (lf 1080980466318442580) (lf 12685058221) (lf 12685058221)) (node (lf 130307766132901) (lf 8560009904213916385294) (lf 130307766132901) (lf 130307766132901)) (lf 3162383))) (node (node (node (lf 565253) (lf 3539291) (lf 565253) (lf 565253)) (node (lf 15637749927) (lf 8486484154289517969454) (lf 15637749927) (lf 15637749927)) (node (lf 15638143177) (lf 1022435872601735188) (lf 15638143177) (lf 15638143177)) (node (lf 9224444023323630321834) (lf 7969714098252183502870) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1171471) (lf 954857687928700972) (lf 1171471) (lf 1171471)) (node (lf 131403519221903) (lf 131953878499386) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916739) (lf 1022424879364341808) (lf 14295916739) (lf 14295916739)) (node (lf 9445818463007429755056) (lf 7969822190140798730272) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 118207768879251) (lf 14630838362) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 16107110512) (lf 34638441930791) (lf 34638441930791)) (node (lf 6107586587) (lf 6493974566855176880140) (lf 6107586587) (lf 6107586587)) (node (lf 1007675) (lf 1153024871048380472) (lf 1007675) (lf 1007675))) (node (node (lf 516129) (lf 126451891093511) (lf 516129) (lf 516129)) (node (lf 140200551866543) (lf 1144031961552781398) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407277777095) (lf 7674701296663068655630) (lf 131407277777095) (lf 131407277777095)) (lf 3227941))) (node (node (node (lf 204807) (lf 3260777) (lf 204807) (lf 204807)) (node (lf 11745452195) (lf 12080578612) (lf 11745452195) (lf 11745452195)) (node (lf 12249124497688531386380) (lf 1022405086678351898) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 15906676909) (lf 7674692293861860409366) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 1080959577006932014) (lf 5435957263) (lf 5435957263)) (node (lf 11215841098488869093392) (lf 17046683724) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12544308436063486509076) (lf 140752723574840) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2023651) (lf 1153035864554209312) (lf 2023651) (lf 2023651))) (node (node (lf 10268893333) (lf 17046683653) (lf 10268893333) (lf 10268893333)) (node (lf 12416614568) (lf 8053850188) (lf 12416614568) (lf 12416614568)) (node (lf 8523620431) (lf 1153025967607234572) (lf 8523620431) (lf 8523620431)) (node (lf 14093884496544902529086) (lf 7969930291925018607676) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 87650737709102135901454371) (lf 9371756731943835041836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 55530505183301) (lf 1080989262948466788) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498665) (lf 1153006176934510612) (lf 57731273498665) (lf 57731273498665)) (lf 3359031)))) (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 8486457131592242069548) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 118211393151171) (lf 140752723214348) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855486620552901755048) (lf 7674674278363839266836) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1646737) (lf 3424633) (lf 1646737) (lf 1646737)) (node (lf 130304007577741) (lf 12482723894) (lf 130304007577741) (lf 130304007577741)) (node (lf 1071970524325265550) (lf 1022424878290599968) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 17114718415) (lf 1153018271965249562) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 113258623778870) (lf 1812111379) (lf 1812111379)) (node (lf 12550840499) (lf 125358687682646) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 1044959921408114758) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 1153049058962374692) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805797013) (lf 1080980467727859796) (lf 10805797013) (lf 10805797013)) (node (lf 33539064504365) (lf 113257751511118) (lf 33539064504365) (lf 33539064504365)) (node (lf 843875) (lf 8559964868217642598414) (lf 843875) (lf 843875)) (node (lf 3383707) (lf 1153049061915164752) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 3288670247) (lf 119858445107246) (lf 3288670247) (lf 3288670247)) (node (lf 5973352521) (lf 140754333843470) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 5903651740395191353366) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 3473791) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 138546787385398) (lf 34637770711055) (lf 34637770711055)) (node (lf 1080978823360086160) (lf 1022413883576811558) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 141303419347153) (lf 8560036935707285307424) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 83418980840614172431630340) (lf 102261024309253) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 983136) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 5903624713299868942348) (lf 66526426865737) (lf 66526426865737)) (node (lf 17114783975) (lf 1153022671488221232) (lf 17114783975) (lf 17114783975))) (node (node (lf 1548437) (lf 125351037239303) (lf 1548437) (lf 1548437)) (node (lf 1135011022429913260) (lf 8855464092651374805076) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 130307497435301) (lf 7674593210272011567118) (lf 130307497435301) (lf 130307497435301)) (lf 3227925))) (node (node (node (lf 1613957) (lf 3490145) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 98964100005940) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 140754333892628) (lf 6107537483) (lf 6107537483)) (node (lf 7584194637) (lf 7010510428015306260502) (lf 7584194637) (lf 7584194637))) (node (node (lf 96216999387275) (lf 1026915281966759980) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 9298122885732774887482) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 140752723509296) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 7674692299359418548256) (lf 974931) (lf 974931))) (node (node (lf 117657878806662) (lf 15436128358) (lf 117657878806662) (lf 117657878806662)) (node (lf 93696104730989123407855638) (lf 17046683768) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020317460381850) (lf 8560009903114404757516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2056379) (lf 7674737348549831868472) (lf 2056379) (lf 2056379))) (node (node (lf 4228079631) (lf 139646433427463) (lf 4228079631) (lf 4228079631)) (node (lf 139650796044462) (lf 1135024762164019286) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108608413863) (lf 7969930266636251168782) (lf 128108608413863) (lf 128108608413863)) (lf 3211559))) (node (node (node (lf 598033) (lf 3285391) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 9298086853637220974644) (lf 12550758539) (lf 12550758539)) (node (lf 5436465223) (lf 828747000475746330) (lf 5436465223) (lf 5436465223)) (node (lf 7584211047) (lf 7969849206241004863510) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 12080701492) (lf 3288604689) (lf 3288604689)) (node (lf 97318524526761) (lf 13825212494) (lf 97318524526761) (lf 97318524526761)) (node (lf 117112149942421) (lf 972880880249536572) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056403) (lf 6789149506826970382372) (lf 2056403) (lf 2056403))) (node (node (lf 10805780629) (lf 8926265420) (lf 10805780629) (lf 10805780629)) (node (lf 101716906541208) (lf 1080990361923141708) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523571287) (lf 1153049057351761932) (lf 8523571287) (lf 8523571287)) (node (lf 1153061709118619886) (lf 1153049060572987452) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 12013854883) (lf 11543347244) (lf 12013854883) (lf 12013854883)) (node (lf 97926681079912863791333380) (lf 1022395190134030348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500754985) (lf 7674566191972782178324) (lf 66527500754985) (lf 66527500754985)) (lf 3522871)))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 56628540137507) (lf 8855473077860397006892) (lf 56628540137507) (lf 56628540137507)) (node (lf 7896134315035445444742) (lf 1022405085873045518) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 8560136008302017871892) (lf 909421) (lf 909421))) (node (node (lf 7379454317793767374980) (lf 3219847) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707655931444491223180) (lf 14362001462) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192783) (lf 1044959918857977888) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 8560117997202043240474) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10403094675) (lf 125353251864630) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 138552827412566) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 140751447810128) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7231952430489609371686) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403094669) (lf 117656804655190) (lf 10403094669) (lf 10403094669)) (node (lf 1423205656064114740) (lf 8855473096552094679118) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1859779) (lf 7674539167076483022862) (lf 1859779) (lf 1859779)) (lf 3260681))) (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 3825541157) (lf 131953073193006) (lf 3825541157) (lf 3825541157)) (node (lf 14027399367) (lf 1022407285298987028) (lf 14027399367) (lf 14027399367)) (node (lf 2056431) (lf 7674539171474529533974) (lf 2056431) (lf 2056431))) (node (node (lf 42334217707533) (lf 8926265351) (lf 42334217707533) (lf 42334217707533)) (node (lf 97318524510375) (lf 12482871354) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 1022425978204897318) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 7010555469509138186272) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117110136283283) (lf 1089612) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025301) (lf 131956697071716) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048137830297449857048) (lf 1153002877862707212) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 66527500640313) (lf 1153029268558086192) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813711) (lf 131948912312327) (lf 2214813711) (lf 2214813711)) (node (lf 69823216705591) (lf 9298194957620464107604) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 1153018271159943182) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3162391))) (node (node (node (lf 319495) (lf 3424613) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 113261777895476) (lf 3959791659) (lf 3959791659)) (node (lf 14698504387) (lf 1022413882503069718) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 7969786155846221561878) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 94566926450732) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8781442908838841073806) (lf 14227767372) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1744981) (lf 882806688678707256) (lf 1744981) (lf 1744981)) (node (lf 679987) (lf 1153025968949411872) (lf 679987) (lf 679987))) (node (node (lf 3825410071) (lf 16107233392) (lf 3825410071) (lf 3825410071)) (node (lf 66524279136309) (lf 113257751363660) (lf 66524279136309) (lf 66524279136309)) (node (lf 16913219796) (lf 8560036924712169029644) (lf 16913219796) (lf 16913219796)) (node (lf 1711436586065756220) (lf 8560226100085774745656) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 188431) (lf 810742496027377708) (lf 188431) (lf 188431)) (node (lf 5570601027) (lf 1026940569861783642) (lf 5570601027) (lf 5570601027)) (node (lf 9076870068535266394278) (lf 1153040261392826382) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440943))) (node (node (node (lf 79791760605869320014184452) (lf 3457393) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941055082509) (lf 8043744285419708792884) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364581849158054887438) (lf 1022424877887946778) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8523735143) (lf 1153035863883120662) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 954862082686615559) (lf 10805715087) (lf 10805715087)) (node (lf 132503030833297) (lf 139651802185806) (lf 132503030833297) (lf 132503030833297)) (node (lf 134704738771141) (lf 140754334220348) (lf 134704738771141) (lf 134704738771141)) (node (lf 1728691) (lf 1153018272636338212) (lf 1728691) (lf 1728691))) (node (node (lf 14563942553) (lf 1080977169192976462) (lf 14563942553) (lf 14563942553)) (node (lf 94905178124558541550600218) (lf 7896161339924160348238) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1040475) (lf 7674512145478718750734) (lf 1040475) (lf 1040475)) (node (lf 1148555360443678910) (lf 1153049060707205182) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88253503491431971867082756) (lf 119858310889516) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954873085387358340) (lf 1022405085738827788) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738633) (lf 6493992585651732906004) (lf 66527500738633) (lf 66527500738633)) (lf 3309881)))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 927837185984872494) (lf 127005338427555) (lf 127005338427555)) (node (lf 1646665) (lf 1022418280012775438) (lf 1646665) (lf 1646665)) (node (lf 909411) (lf 1153029266679037972) (lf 909411) (lf 909411))) (node (node (lf 5033385995) (lf 3441021) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 15435874358) (lf 1433647) (lf 1433647)) (node (lf 62128917192777) (lf 1022413883442593828) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510795824) (lf 1153029267081691162) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013723795) (lf 138547391594550) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286613) (lf 126458467762266) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076770979996205891734) (lf 140751984681048) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 8560136018197622521894) (lf 8121147495) (lf 8121147495))) (node (node (lf 1548443) (lf 1080981567239487574) (lf 1548443) (lf 1548443)) (node (lf 139100906021045) (lf 8412679184486756958292) (lf 139100906021045) (lf 139100906021045)) (node (lf 107598678076773038304280644) (lf 6936696425724523053070) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3244301))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 7046897705) (lf 8043708253324154880046) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 1022420479438716948) (lf 14564270277) (lf 14564270277)) (node (lf 1859755) (lf 6789122477532624715798) (lf 1859755) (lf 1859755))) (node (node (lf 9731940491) (lf 11543085063) (lf 9731940491) (lf 9731940491)) (node (lf 97318524477583) (lf 119859250413626) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933395) (lf 1044959919260631078) (lf 5704933395) (lf 5704933395)) (node (lf 9445818464107210014896) (lf 8560081971703559094304) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 7822230218758660702340) (lf 14228168788) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759956) (lf 131956831289446) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 977398781112287384) (lf 7674521151578461880332) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 113643491687329514818043960) (lf 1153049059767681072) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 4228128791) (lf 1035953267547095140) (lf 4228128791) (lf 4228128791)) (node (lf 4228309039) (lf 8412697199984778100822) (lf 4228309039) (lf 4228309039)) (node (lf 57731273252903) (lf 8560117990604973473806) (lf 57731273252903) (lf 57731273252903)) (lf 3277089))) (node (node (node (lf 1368199) (lf 3424615) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 12080382004) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 1022431474689376278) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177957) (lf 7969822184643240591382) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187857) (lf 11678031918) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 15301640268) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 972878681226281016) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007267) (lf 1153029267484344352) (lf 2007267) (lf 2007267))) (node (node (lf 5972893717) (lf 16912449541) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 981902372551442508) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 794715) (lf 7674674273965792755724) (lf 794715) (lf 794715)) (node (lf 17249050861) (lf 1153049060304551992) (lf 17249050861) (lf 17249050861))) (node (node (lf 6509830161) (lf 810742497369554988) (lf 6509830161) (lf 6509830161)) (node (lf 14161600707) (lf 1080990361923141728) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7969669061156398088212) (lf 1908841) (lf 1908841)) (lf 3260721))) (node (node (node (lf 1384583) (lf 3391859) (lf 1384583) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 1035926877187604532) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912858267791) (lf 1044959918455324698) (lf 114912858267791) (lf 114912858267791)) (node (lf 7449731119) (lf 6493974574551758274586) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879456909) (lf 1035926877187244039) (lf 11879456909) (lf 11879456909)) (node (lf 1080961229026328720) (lf 125358553464916) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9002984002601856041108) (lf 1022425980218163268) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121131109) (lf 8560118002699601379364) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 1135020364117164039) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 8043744299713359953998) (lf 105015911276699) (lf 105015911276699)) (node (lf 1040463) (lf 5903633721598635327502) (lf 1040463) (lf 1040463)) (node (lf 17249059068) (lf 1153035866970128452) (lf 17249059068) (lf 17249059068))) (node (node (lf 99517145063587) (lf 131952938975276) (lf 99517145063587) (lf 99517145063587)) (node (lf 1026937276696404100) (lf 1022418279878557708) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 108807456308923179341512744) (lf 6789149498030877360148) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473723))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 7896161321232462676012) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 1022431474018287628) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132506789388489) (lf 7674638249566820237332) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1646725) (lf 3252619) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 8855473082258443518004) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 1022418281220735008) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 17114718439) (lf 1153009475872096282) (lf 17114718439) (lf 17114718439))) (node (node (lf 7674638256168252850316) (lf 102263507337270) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 139652204838996) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 140754334285892) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 8560226089090658467876) (lf 8389566517) (lf 8389566517))) (node (node (lf 120409073868947) (lf 1026937272199315540) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224218816401005428890) (lf 981897974907617358) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401054597152) (lf 7305586271203111387150) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3293443) (lf 1153049061244076102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 113261375242286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436416069) (lf 1022435872199081998) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 8560262109091584475156) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 3383707) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 1135024762163740726) (lf 26941189316623) (lf 26941189316623)) (node (lf 132505178595473) (lf 1022435873675477028) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 1153049058291286042) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1220629) (lf 954865384510095418) (lf 1220629) (lf 1220629)) (node (lf 93091568007182266614972436) (lf 15301640288) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426882133) (lf 6493893502061884063756) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986798679) (lf 1153049059096592422) (lf 7986798679) (lf 7986798679))) (node (node (lf 1319053) (lf 1135026961791287386) (lf 1319053) (lf 1319053)) (node (lf 139100905971885) (lf 116556286394452) (lf 139100905971885) (lf 139100905971885)) (node (lf 134705812644037) (lf 1153009475066789902) (lf 134705812644037) (lf 134705812644037)) (lf 3244303))) (node (node (node (lf 1155205) (lf 3318163) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 95665565466670) (lf 11879653541) (lf 11879653541)) (node (lf 8560262142083443769540) (lf 1044959918052671508) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 8560009908611962896406) (lf 1941613) (lf 1941613))) (node (node (lf 3154255887) (lf 963864887183458348) (lf 3154255887) (lf 3154255887)) (node (lf 96218744414351) (lf 12483231802) (lf 96218744414351) (lf 96218744414351)) (node (lf 14295916691) (lf 1022431476434206768) (lf 14295916691) (lf 14295916691)) (node (lf 974965) (lf 8560118000500578123808) (lf 974965) (lf 974965))) (node (node (lf 83573018345606) (lf 1089632) (lf 83573018345606) (lf 83573018345606)) (node (lf 31339772698647) (lf 138554572243056) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696388194831515674) (lf 6789122472035066576908) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 2072827) (lf 7969849224932702535736) (lf 2072827) (lf 2072827))) (node (node (lf 1812127759) (lf 1135033558256893959) (lf 1812127759) (lf 1812127759)) (node (lf 12819316910) (lf 1026938370838528086) (lf 12819316910) (lf 12819316910)) (node (lf 131407277777063) (lf 1153025967741452302) (lf 131407277777063) (lf 131407277777063)) (lf 3260709))) (node (node (node (lf 335879) (lf 3359083) (lf 335879) (lf 335879)) (node (lf 12550791339) (lf 138550545711156) (lf 12550791339) (lf 12550791339)) (node (lf 12249124496039062568972) (lf 1022407285701640218) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484269) (lf 8560136009401529499670) (lf 16980484269) (lf 16980484269))) (node (node (lf 2214731789) (lf 98964972421172) (lf 2214731789) (lf 2214731789)) (node (lf 91882494582086001678942224) (lf 116562057658446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564368595) (lf 140754334187576) (lf 14564368595) (lf 14564368595)) (node (lf 2023635) (lf 8560262115688654241824) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 17046741118) (lf 10805780631) (lf 10805780631)) (node (lf 12416614552) (lf 1035953265466703948) (lf 12416614552) (lf 12416614552)) (node (lf 794703) (lf 1153029266142167052) (lf 794703) (lf 794703)) (node (lf 141304358953199) (lf 8560226102284798001212) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11208532131) (lf 11543167020) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 9372026978707803340900) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642343) (lf 6493974571253223391252) (lf 66528037642343) (lf 66528037642343)) (lf 3408183)))) (node (node (node (node (lf 286727) (lf 3342661) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 954857687056285740) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007486173379) (lf 140754333827084) (lf 127007486173379) (lf 127007486173379)) (node (lf 1049465172316979368) (lf 7969822183543728963604) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1384601) (lf 3449251) (lf 1384601) (lf 1384601)) (node (lf 103915460010125) (lf 622646) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 1022425977802244128) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 6936804518712649908250) (lf 17114718383) (lf 17114718383))) (node (node (lf 3422724115) (lf 116557158711350) (lf 3422724115) (lf 3422724115)) (node (lf 12148170915) (lf 126458199326806) (lf 12148170915) (lf 12148170915)) (node (lf 119311441649815) (lf 140754334302278) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549845) (lf 6789194543922755797030) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805797005) (lf 116557159006292) (lf 10805797005) (lf 10805797005)) (node (lf 68723570860085) (lf 1144027563506270286) (lf 68723570860085) (lf 68723570860085)) (node (lf 811043) (lf 1153003977508569102) (lf 811043) (lf 811043)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3408215) (lf 1204363) (lf 1204363)) (node (lf 3825541159) (lf 11677728814) (lf 3825541159) (lf 3825541159)) (node (lf 7047094345) (lf 1022399588717477908) (lf 7047094345) (lf 7047094345)) (node (lf 1941707) (lf 6125012669280108625942) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 1080989262411497526) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131955422773392) (lf 1022418281623388198) (lf 131955422773392) (lf 131955422773392)) (node (lf 141303419347121) (lf 1153012774809681952) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10182981059645083369476) (lf 1026922978548154426) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916265447589) (lf 16912449632) (lf 103916265447589) (lf 103916265447589)) (node (lf 103971162662587912732344344) (lf 6051198665889813790732) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783959) (lf 1153024870511509552) (lf 17114783959) (lf 17114783959))) (node (node (lf 1548429) (lf 126450683084805) (lf 1548429) (lf 1548429)) (node (lf 1564735) (lf 1026937271326900308) (lf 1564735) (lf 1564735)) (node (lf 134705543946405) (lf 1153012773601722382) (lf 134705543946405) (lf 134705543946405)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 15637815465) (lf 102266661453876) (lf 15637815465) (lf 15637815465)) (node (lf 13893198019) (lf 1022401787874983958) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 7305658333195195957270) (lf 7584194605) (lf 7584194605))) (node (node (lf 113811198713999) (lf 1035922481221517356) (lf 113811198713999) (lf 113811198713999)) (node (lf 131404458745999) (lf 981886979791339578) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569923) (lf 140749300523056) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 7969840204539308245024) (lf 974899) (lf 974899))) (node (node (lf 1253401) (lf 15435874311) (lf 1253401) (lf 1253401)) (node (lf 93696104703966975552176150) (lf 139654889193596) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1794261) (lf 1153009474932572172) (lf 1794261) (lf 1794261)) (node (lf 2072701) (lf 7969885253729721565240) (lf 2072701) (lf 2072701))) (node (node (lf 221199) (lf 95669054717996) (lf 221199) (lf 221199)) (node (lf 17047216302) (lf 1135026961187078234) (lf 17047216302) (lf 17047216302)) (node (lf 131407143297191) (lf 8560226076996030562318) (lf 131407143297191) (lf 131407143297191)) (lf 3309863))) (node (node (node (lf 335897) (lf 3375473) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 8043735278220454035508) (lf 1417261) (lf 1417261)) (node (lf 44535523106831) (lf 1022418280818081818) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751535) (lf 1153025968278323222) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436088337) (lf 98964972601396) (lf 5436088337) (lf 5436088337)) (node (lf 97318524526737) (lf 131955220676686) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564368581) (lf 1022435875286089788) (lf 14564368581) (lf 14564368581)) (node (lf 2056371) (lf 6789194542823244169252) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 131950321729612) (lf 12416393365) (lf 12416393365)) (node (lf 1531963) (lf 126451891093580) (lf 1531963) (lf 1531963)) (node (lf 745559) (lf 5534689832924518449166) (lf 745559) (lf 745559)) (node (lf 9445881521099734106302) (lf 1153035866567475262) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 8338730055520019054755) (lf 113261241024556) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926681115941660810297348) (lf 1022398488668962828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 7969714097152671875092) (lf 66528037642341) (lf 66528037642341)) (lf 3178809)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1035922480349102124) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 1022407284896333838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 1153024868632461332) (lf 893027) (lf 893027))) (node (node (lf 1138699) (lf 3375485) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 14630469686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 140752723378208) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129454063665) (lf 1153022670011826202) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013707411) (lf 126452763508790) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 139652339056726) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1108004270019068102) (lf 140752723771472) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16443416757) (lf 8560118003799113007142) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269909) (lf 1026938369496236039) (lf 1269909) (lf 1269909)) (node (lf 1423205656064065580) (lf 1035941172046774350) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1859747) (lf 1153006176531857422) (lf 1859747) (lf 1859747)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 11677925422) (lf 7046766629) (lf 7046766629)) (node (lf 14564270279) (lf 1022408384810631188) (lf 14564270279) (lf 14564270279)) (node (lf 1958091) (lf 1153006177068728342) (lf 1958091) (lf 1958091))) (node (node (lf 9887652990688889487364) (lf 810742494416699399) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 105015240155307) (lf 113262180548666) (lf 105015240155307) (lf 105015240155307)) (node (lf 5839167571) (lf 936839988602601510) (lf 5839167571) (lf 5839167571)) (node (lf 132506789224625) (lf 7231916398394055458848) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12147957909) (lf 622599) (lf 12147957909) (lf 12147957909)) (node (lf 134702322458773) (lf 15301804132) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311374647496) (lf 5682272791614206427148) (lf 119311374647496) (lf 119311374647496)) (node (lf 13872496543863466164312) (lf 7969930285327948841008) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128795) (lf 8053850117) (lf 4228128795) (lf 4228128795)) (node (lf 4228341807) (lf 1080980466855444564) (lf 4228341807) (lf 4228341807)) (node (lf 9003056068993060733092) (lf 6936804512115580141582) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3211543))) (node (node (node (lf 581639) (lf 3457381) (lf 581639) (lf 581639)) (node (lf 3959808043) (lf 116560312827956) (lf 3959808043) (lf 3959808043)) (node (lf 14698504331) (lf 1022418280549646358) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1153018271696814102) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842263877932630150) (lf 94566053412871) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8781505959783715651726) (lf 14362001484) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48933972369477) (lf 1022424879901212728) (lf 48933972369477) (lf 48933972369477)) (node (lf 111830139851395718072385586) (lf 7305793446681575456800) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893719) (lf 1089656) (lf 5972893719) (lf 5972893719)) (node (lf 66524279136297) (lf 981901273039798348) (lf 66524279136297) (lf 66524279136297)) (node (lf 6510305367) (lf 7674638245168773726220) (lf 6510305367) (lf 6510305367)) (node (lf 1711436586065690684) (lf 1153035866164822072) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 516119) (lf 7600869300864496861228) (lf 516119) (lf 516119)) (node (lf 13356277955) (lf 9298194960918998990938) (lf 13356277955) (lf 13356277955)) (node (lf 8781695141208057757862) (lf 1153049057485979662) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457327))) (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 33538393350157) (lf 8412697181293080428596) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912858300615) (lf 1022425977399590938) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927727) (lf 8560262110191096102934) (lf 7449927727) (lf 7449927727))) (node (node (lf 11879456911) (lf 981883683739484212) (lf 11879456911) (lf 11879456911)) (node (lf 797232803100295312) (lf 117661971955796) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 134704738771093) (lf 1022424880303865918) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056518695862450) (lf 7231952429390097743908) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14564139161) (lf 113258624122958) (lf 14564139161) (lf 14564139161)) (node (lf 94905178115550791936065562) (lf 954876377143345230) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523538511) (lf 8559955861018387841038) (lf 8523538511) (lf 8523538511)) (node (lf 141304359002353) (lf 8560181070686570725444) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 88255274378863047984037892) (lf 11543511084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 1022407284762116108) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 6789140490831622602772) (lf 66527500738601) (lf 66527500738601)) (lf 3359035)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 1035923578652377134) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 4899528773) (lf 1022424877082640398) (lf 4899528773) (lf 4899528773)) (node (lf 909387) (lf 1153030366190682132) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 3473789) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349415) (lf 16107044918) (lf 26941189349415) (lf 26941189349415)) (node (lf 62128917192721) (lf 1022418281489170468) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577312605488242360368) (lf 7969930273233320935450) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14161207443) (lf 12483338298) (lf 14161207443) (lf 14161207443)) (node (lf 31339638464533) (lf 131956025983066) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270018969750) (lf 140752723837016) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147479) (lf 1153024869840420902) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747853) (lf 117656804851798) (lf 10805747853) (lf 10805747853)) (node (lf 12685107373) (lf 9298122900026426048596) (lf 12685107373) (lf 12685107373)) (node (lf 107598678076773038304280612) (lf 7010483402019495477262) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3260685))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 11342766245) (lf 8412643134799017001006) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 1022424877485293588) (lf 15638012101) (lf 15638012101)) (node (lf 2056395) (lf 6936696430122569564182) (lf 2056395) (lf 2056395))) (node (node (lf 11610988683) (lf 11543830572) (lf 11610988683) (lf 11610988683)) (node (lf 131403519221927) (lf 12483035194) (lf 131403519221927) (lf 131403519221927)) (node (lf 6107586579) (lf 140752723427366) (lf 6107586579) (lf 6107586579)) (node (lf 8892402629997261095088) (lf 1153018272367902752) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 15436021862) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311374549144) (lf 8559964867118130970636) (lf 119311374549144) (lf 119311374549144)) (node (lf 1024123) (lf 7674692312553558081592) (lf 1024123) (lf 1024123))) (node (node (lf 270359) (lf 1080989263820882020) (lf 270359) (lf 270359)) (node (lf 69823216672815) (lf 9371927891819419615318) (lf 69823216672815) (lf 69823216672815)) (node (lf 108203214782563847118798918) (lf 1153022669206519822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391779))) (node (node (node (lf 1630343) (lf 3457383) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 125356405981236) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 972859989528608790) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980517101) (lf 8560117995003019984918) (lf 16980517101) (lf 16980517101))) (node (node (lf 1140973581) (lf 95666437718062) (lf 1140973581) (lf 1140973581)) (node (lf 62125695688749) (lf 16107044940) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308436063486623812) (lf 1022435875017654328) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007251) (lf 8560181050895361425440) (lf 2007251) (lf 2007251))) (node (node (lf 3825475609) (lf 16912523388) (lf 3825475609) (lf 3825475609)) (node (lf 94300641405253634983526424) (lf 1026940568519524428) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6510272591) (lf 8560117989505461846028) (lf 6510272591) (lf 6510272591)) (node (lf 17249050813) (lf 1153025970828460092) (lf 17249050813) (lf 17249050813))) (node (node (lf 1297089471455625232) (lf 8412526040109193527340) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14161633475) (lf 126451891093600) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 8559964871516177481748) (lf 62129454243941) (lf 62129454243941)) (lf 3309873))) (node (node (node (lf 1646727) (lf 3424627) (lf 1646727) (lf 1646727)) (node (lf 97318390292645) (lf 1135006070466150452) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405666967695) (lf 140752723329050) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 6789122479731647971354) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 1080962875541815348) (lf 14026940557) (lf 14026940557)) (node (lf 1080961229026295952) (lf 126458065109076) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1761367) (lf 1022431477776384068) (lf 1761367) (lf 1761367)) (node (lf 8121131093) (lf 1153022670682914852) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698111123) (lf 963886877416013908) (lf 14698111123) (lf 14698111123)) (node (lf 105015911211163) (lf 963883576398102606) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288977) (lf 6493929531958414721038) (lf 6510288977) (lf 6510288977)) (node (lf 17249059056) (lf 8560262135479863541828) (lf 17249059056) (lf 17249059056))) (node (node (lf 99517413499043) (lf 11543707692) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1022420478901846028) (lf 1630279) (lf 1630279)) (node (lf 108807751456828358694338600) (lf 8560036929110215540756) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3522875))))) (node (node (node (node (node (lf 548869) (lf 3547567) (lf 548869) (lf 548869)) (node (lf 6641602578041397330052) (lf 954857685445673004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217821735768226848774) (lf 1022435872064864268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1080992019110461640) (lf 8560081965106489327636) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1253521) (lf 3375481) (lf 1253521) (lf 1253521)) (node (lf 130304007577765) (lf 1035926878395613236) (lf 130304007577765) (lf 130304007577765)) (node (lf 1071971074416656526) (lf 1022420480244023328) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040911055) (lf 8560036932408750424090) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 1089590) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 119861129461846) (lf 3557187603) (lf 3557187603)) (node (lf 5839052823) (lf 1022431477910601798) (lf 5839052823) (lf 5839052823)) (node (lf 7852564565) (lf 1153035864822644772) (lf 7852564565) (lf 7852564565))) (node (node (lf 120409073868939) (lf 1026937269984591879) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227823600260169882) (lf 8412697195586731589710) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859683) (lf 7674521152677973508110) (lf 1859683) (lf 1859683)) (node (lf 3416479) (lf 8560262142076933308496) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 116559910174766) (lf 1384489) (lf 1384489)) (node (lf 5973286981) (lf 1044959917650018318) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 1153040261795479572) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 3408255) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 119854821228598) (lf 61026184060967) (lf 61026184060967)) (node (lf 131955422773448) (lf 1044959919126413348) (lf 131955422773448) (lf 131955422773448)) (node (lf 141303419347177) (lf 8560027928508030550048) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182836929063844724740) (lf 963872583764852794) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 15435874400) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769431) (lf 7674485122781442850828) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 7231952435987167510576) (lf 7986798647) (lf 7986798647))) (node (node (lf 1548449) (lf 125351037239301) (lf 1548449) (lf 1548449)) (node (lf 16980091061) (lf 1135023662652194900) (lf 16980091061) (lf 16980091061)) (node (lf 134705812644005) (lf 7674584203072756809742) (lf 134705812644005) (lf 134705812644005)) (lf 3178773))) (node (node (node (lf 1220741) (lf 3440993) (lf 1220741) (lf 1220741)) (node (lf 12416524453) (lf 1135002771931267118) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 1130531059751780372) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 1153009475603660822) (lf 7584194661) (lf 7584194661))) (node (node (lf 5301985295) (lf 981879285692973100) (lf 5301985295) (lf 5301985295)) (node (lf 105015105904783) (lf 138550948364346) (lf 105015105904783) (lf 105015105904783)) (node (lf 14698602707) (lf 1044959919931719728) (lf 14698602707) (lf 14698602707)) (node (lf 958515) (lf 1153022670414479392) (lf 958515) (lf 958515))) (node (node (lf 963853893275631750) (lf 1106016) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307581975) (lf 139654083887216) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698504347) (lf 7674566187574735667212) (lf 14698504347) (lf 14698504347)) (node (lf 2089211) (lf 8560145035292481929272) (lf 2089211) (lf 2089211))) (node (node (lf 4228079639) (lf 1135039056419192944) (lf 4228079639) (lf 4228079639)) (node (lf 139650796044462) (lf 1035945570093285462) (lf 139650796044462) (lf 139650796044462)) (node (lf 135805324288199) (lf 1153029266276384782) (lf 135805324288199) (lf 135805324288199)) (lf 3309861))) (node (node (node (lf 598023) (lf 3391851) (lf 598023) (lf 598023)) (node (lf 11745452171) (lf 139650057355316) (lf 11745452171) (lf 11745452171)) (node (lf 12249124497688531337228) (lf 1022408385213284378) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1135039063399366828) (lf 1153024868766679062) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3288473613) (lf 12080685108) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795094032) (lf 117661569302606) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 1022424880169648188) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023603) (lf 1153040262600785952) (lf 2023603) (lf 2023603))) (node (node (lf 12416393367) (lf 17046683655) (lf 12416393367) (lf 12416393367)) (node (lf 101716906541208) (lf 1080989262411497548) (lf 101716906541208) (lf 101716906541208)) (node (lf 1040481) (lf 1153035863212032012) (lf 1040481) (lf 1040481)) (node (lf 141304358953151) (lf 1153035866433257532) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12013838499) (lf 102266124582956) (lf 12013838499) (lf 12013838499)) (node (lf 55531042086981) (lf 124805308178464) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 6789122476433113088020) (lf 62129454243913) (lf 62129454243913)) (lf 3424567)))) (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 9298113870836938735660) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127008023044291) (lf 1022399588314824718) (lf 127008023044291) (lf 127008023044291)) (node (lf 1080992019110232232) (lf 8560117993903508357140) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1646745) (lf 3473785) (lf 1646745) (lf 1646745)) (node (lf 6936768500368374268044) (lf 13825065014) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 1022431475360464928) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040714415) (lf 7674674281662374150170) (lf 16040714415) (lf 16040714415))) (node (node (lf 5570207763) (lf 117656670355510) (lf 5570207763) (lf 5570207763)) (node (lf 12148170899) (lf 131955757547606) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415255) (lf 1022435876628267088) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980549813) (lf 8560081975002093977638) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684894363) (lf 116556286296071) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860077) (lf 8486529207877977800782) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876195) (lf 5903651735997144842254) (lf 1876195) (lf 1876195)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3424599) (lf 1335435) (lf 1335435)) (node (lf 7046766631) (lf 125356003328046) (lf 7046766631) (lf 7046766631)) (node (lf 7047159881) (lf 1022401787740766228) (lf 7047159881) (lf 7047159881)) (node (lf 1941675) (lf 6789095455934860443670) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 8925921287) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 1144040757645852726) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1080978823360086160) (lf 1022420480646676518) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132507057660081) (lf 6789194540624220913696) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182981059645284720644) (lf 1080966174076698682) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 17046683744) (lf 101716973625493) (lf 101716973625493)) (node (lf 103972048106303450790821912) (lf 6493920523659648335884) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16577781975) (lf 7969849220534656024624) (lf 16577781975) (lf 16577781975))) (node (node (lf 846764701211852940) (lf 126450683084807) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 8855473099850629562452) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074085041039229124) (lf 7010555459613533536270) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293461))) (node (node (node (lf 122887) (lf 3375461) (lf 122887) (lf 122887)) (node (lf 15637881001) (lf 7600896326860307644468) (lf 15637881001) (lf 15637881001)) (node (lf 14698537163) (lf 1022405086409916438) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 1153012774138593302) (lf 8389501029) (lf 8389501029))) (node (node (lf 113811198697611) (lf 1080958477495304236) (lf 113811198697611) (lf 113811198697611)) (node (lf 7010555477762724118670) (lf 102262635233338) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 140754334122032) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 1153024869437767712) (lf 811091) (lf 811091))) (node (node (lf 1677910037) (lf 15436144742) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 981897974504865868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 2072795) (lf 6789140486433576091660) (lf 2072795) (lf 2072795)) (node (lf 1711436586065756268) (lf 1153030368606601272) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 516123) (lf 9297942734051098345516) (lf 516123) (lf 516123)) (node (lf 1597507) (lf 1144034160576036954) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1153035863346249742) (lf 135805189808295) (lf 135805189808295)) (lf 3440941))) (node (node (node (lf 598041) (lf 3408241) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 954862083492184116) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465167) (lf 1022420479841370138) (lf 5436465167) (lf 5436465167)) (node (lf 7584211023) (lf 1153029266813255702) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436219409) (lf 927840488210939956) (lf 5436219409) (lf 5436219409)) (node (lf 132503030849709) (lf 13825409102) (lf 132503030849709) (lf 132503030849709)) (node (lf 16443449557) (lf 1044959920737026108) (lf 16443449557) (lf 16443449557)) (node (lf 1859795) (lf 6936768495413189017636) (lf 1859795) (lf 1859795))) (node (node (lf 14563877013) (lf 8926462028) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 131949449314380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523571279) (lf 5903624714399380570126) (lf 8523571279) (lf 8523571279)) (node (lf 1153061709118619838) (lf 8560262132181328658494) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 97926681115943860034904068) (lf 1022399588180606988) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227529) (lf 8560009907512451268628) (lf 62129454227529) (lf 62129454227529)) (lf 3227961)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 98967723868206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486466154191170060422) (lf 1022408384407977998) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893003) (lf 8560145015501272629268) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 3391869) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 786486) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 140754333990944) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510992464) (lf 1153024869035114522) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161191059) (lf 131950321729590) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 14630518874) (lf 1482805) (lf 1482805)) (node (lf 972895731106496662) (lf 140754334384208) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2023543) (lf 1153022670817132582) (lf 2023543) (lf 2023543))) (node (node (lf 12684845197) (lf 1026938371845161046) (lf 12684845197) (lf 12684845197)) (node (lf 103916399665325) (lf 9298194954321929224270) (lf 103916399665325) (lf 103916399665325)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069)) (lf 3326217))) (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 3825606697) (lf 138550143057966) (lf 3825606697) (lf 3825606697)) (node (lf 15638012103) (lf 1022413882368851988) (lf 15638012103) (lf 15638012103)) (node (lf 1958059) (lf 6125039690877872898070) (lf 1958059) (lf 1958059))) (node (node (lf 9887797105876965343236) (lf 94566925910060) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318524510351) (lf 116560715481146) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107603027) (lf 1022431475763118118) (lf 6107603027) (lf 6107603027)) (node (lf 141303419117745) (lf 7674638256163890004000) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117110136316053) (lf 13825515598) (lf 117110136316053) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 138553766936676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 977398781112287384) (lf 5903633720499123699724) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 13872496543863466164280) (lf 1153035865627951152) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 270363) (lf 138546787385349) (lf 270363) (lf 270363)) (node (lf 69823216705583) (lf 9372026969911710318676) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074083391570215076) (lf 7305739393590442262542) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211553))) (node (node (node (lf 1171591) (lf 3506533) (lf 1171591) (lf 1171591)) (node (lf 3959775267) (lf 117659824472116) (lf 3959775267) (lf 3959775267)) (node (lf 981897982089117834) (lf 1022424877619511318) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389500973) (lf 6936804516513626652694) (lf 8389500973) (lf 8389500973))) (node (node (lf 927837190414786694) (lf 1135001673023848492) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8781505959783715618958) (lf 14630469708) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 48933972369429) (lf 1022425979412856888) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023669) (lf 7674728328156437577760) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 983047) (lf 2214797333) (lf 2214797333)) (node (lf 66524279136281) (lf 116554675683404) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510305359) (lf 1153018271025725452) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050675347516) (lf 8560262128882793775160) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 516111) (lf 7822230229749414133804) (lf 516111) (lf 516111)) (node (lf 13624713411) (lf 1035953265466703968) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 5903633724897170210836) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3211569))) (node (node (node (lf 1187975) (lf 3506545) (lf 1187975) (lf 1187975)) (node (lf 33538124849165) (lf 8486484157588052852788) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858300559) (lf 1022431474957811738) (lf 114912858300559) (lf 114912858300559)) (node (lf 8523735119) (lf 1153040261929697302) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940559) (lf 1026919680013271092) (lf 14026940559) (lf 14026940559)) (node (lf 1080961229026328744) (lf 119860995244116) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295802005) (lf 1022431477373730878) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 7674674287159932289060) (lf 2007157) (lf 2007157))) (node (node (lf 1269787) (lf 113257751363591) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 954876378753957966) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 712783) (lf 1153002877996924942) (lf 712783) (lf 712783)) (node (lf 141304291885296) (lf 7969930296323065118788) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88255274414891845003001860) (lf 125355869110316) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 1022408384273760268) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 7969732111551181389844) (lf 66528037642313) (lf 66528037642313)) (lf 3391803)))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 8486285992611741450374) (lf 95665565122606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5436416071) (lf 1022425976594284558) (lf 5436416071) (lf 5436416071)) (node (lf 909355) (lf 7969930269934786052116) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 3506557) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994347) (lf 983094) (lf 34637904994347) (lf 34637904994347)) (node (lf 101553310987325458780586000) (lf 1022420480512458788) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312604388730732592) (lf 8560226083593100328986) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013756563) (lf 12482723847) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 14630715482) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 140753059471464) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121147447) (lf 8560226090190170095654) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684894357) (lf 1135024762163740679) (lf 12684894357) (lf 12684894357)) (node (lf 139100906021037) (lf 1026937269984690260) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076771388835266596) (lf 7674566188674247294990) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293453))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 11879653543) (lf 8486430111093989425198) (lf 11879653543) (lf 11879653543)) (node (lf 14564335817) (lf 1022425976996937748) (lf 14564335817) (lf 14564335817)) (node (lf 2056363) (lf 7010483406417541988374) (lf 2056363) (lf 2056363))) (node (node (lf 11611021453) (lf 94566926090284) (lf 11611021453) (lf 11611021453)) (node (lf 105015240155279) (lf 125356808634426) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150867) (lf 1022418282294476848) (lf 14430150867) (lf 14430150867)) (node (lf 9445818464107209818288) (lf 6936804522011184791584) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5838921751) (lf 14630469637) (lf 5838921751) (lf 5838921751)) (node (lf 9002857884217955877012) (lf 138553901154406) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311240331416) (lf 5903651734897633214476) (lf 119311240331416) (lf 119311240331416)) (node (lf 1040507) (lf 7969840217733447778360) (lf 1040507) (lf 1040507))) (node (node (lf 4228128783) (lf 125353252028516) (lf 4228128783) (lf 4228128783)) (node (lf 8523341879) (lf 1026938369496318038) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 7010609502809062080526) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178789))) (node (node (node (lf 57349) (lf 3539303) (lf 57349) (lf 57349)) (node (lf 12550774955) (lf 126455917625396) (lf 12550774955) (lf 12550774955)) (node (lf 59928551661581) (lf 1022435872735952918) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175177901) (lf 1153022669743390742) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731791) (lf 954858787440328750) (lf 2214731791) (lf 2214731791)) (node (lf 62125695672361) (lf 983116) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486623764) (lf 1044959920468590648) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2007219) (lf 7969930276531855818784) (lf 2007219) (lf 2007219))) (node (node (lf 5972959257) (lf 16912449543) (lf 5972959257) (lf 5972959257)) (node (lf 11511308765289616048152) (lf 1035947767908483148) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8523620439) (lf 1153022669072302092) (lf 8523620439) (lf 8523620439)) (node (lf 9445872513900345131196) (lf 1153029269363392572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805772432) (lf 8486313016404165951532) (lf 10805772432) (lf 10805772432)) (node (lf 8338874188302428700867) (lf 1135033558256894048) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 1153003977911222292) (lf 66527500755045) (lf 66527500755045)) (lf 3424565))) (node (node (node (lf 1187973) (lf 3473779) (lf 1187973) (lf 1187973)) (node (lf 97318390292621) (lf 8486529193584326639668) (lf 97318390292621) (lf 97318390292621)) (node (lf 113813078204559) (lf 1022407286104293408) (lf 113813078204559) (lf 113813078204559)) (node (lf 17114734831) (lf 7010483408616565243930) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 98964972961844) (lf 11879587985) (lf 11879587985)) (node (lf 1080961228892078224) (lf 131955623329876) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 48934106587159) (lf 1022435875822960708) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131061) (lf 7969840206738331500580) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627467) (lf 981901273039798277) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 963883578008715342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288929) (lf 6789077437138304417806) (lf 6510288929) (lf 6510288929)) (node (lf 17249042672) (lf 1153049061109858372) (lf 17249042672) (lf 17249042672))) (node (node (lf 125906229436579) (lf 138550008840236) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 1022421578413490188) (lf 56630687948871) (lf 56630687948871)) (node (lf 132506789404901) (lf 1153012774004375572) (lf 132506789404901) (lf 132506789404901)) (lf 3244349))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 8412670155297269645356) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023060679) (lf 1044959917515800588) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461608) (lf 1153018271562596372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1384593) (lf 3408249) (lf 1384593) (lf 1384593)) (node (lf 103915728511117) (lf 1080962874669400116) (lf 103915728511117) (lf 103915728511117)) (node (lf 1071971074416623758) (lf 1022421579755667488) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16040911023) (lf 1153012774407028762) (lf 16040911023) (lf 16040911023))) (node (node (lf 1543675923) (lf 8926101558) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 14362083414) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 1022435875957178438) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852564533) (lf 1153040262869221412) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983751221386) (lf 1035944471454072916) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548349) (lf 9371927887421373104206) (lf 1548349) (lf 1548349)) (node (lf 827491) (lf 7969669057857863204878) (lf 827491) (lf 827491)) (node (lf 3514795) (lf 1153040265822011472) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 2751782949) (lf 117659421818926) (lf 2751782949) (lf 2751782949)) (node (lf 7047028805) (lf 140752723230734) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 1153049057888632852) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 3441023) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 8053850166) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912791167120) (lf 140752723410980) (lf 114912791167120) (lf 114912791167120)) (node (lf 132507057856721) (lf 1153011675298037792) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10182981044251920580612) (lf 981886982274367546) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 16107044960) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769429) (lf 1152999579327774732) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986667575) (lf 8560118009296671146032) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220749) (lf 125353251864672) (lf 1220749) (lf 1220749)) (node (lf 16980091053) (lf 8486529211176512684116) (lf 16980091053) (lf 16980091053)) (node (lf 128108474179749) (lf 1153011674090078222) (lf 128108474179749) (lf 128108474179749)) (lf 3195157))) (node (node (node (lf 1351813) (lf 3473761) (lf 1351813) (lf 1351813)) (node (lf 15637749925) (lf 12080037940) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 140752723279892) (lf 5302231115) (lf 5302231115)) (node (lf 8389533805) (lf 6789140491931134230550) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723237347941498886) (lf 94566926254124) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 105015105872015) (lf 139650460008506) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134467) (lf 140749300326448) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7010609512704666730528) (lf 974947) (lf 974947))) (node (node (lf 117657945956486) (lf 15301910628) (lf 117657945956486) (lf 117657945956486)) (node (lf 93696104730989123407855654) (lf 16912449656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120410684874907) (lf 7969714092754625363980) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056411) (lf 1153025970560024632) (lf 2056411) (lf 2056411))) (node (node (lf 221207) (lf 138547391594616) (lf 221207) (lf 221207)) (node (lf 17047216314) (lf 1080981566367072342) (lf 17047216314) (lf 17047216314)) (node (lf 135805324288167) (lf 1153030365788028942) (lf 135805324288167) (lf 135805324288167)) (lf 3162407))) (node (node (node (lf 335889) (lf 3457387) (lf 335889) (lf 335889)) (node (lf 12550758563) (lf 8486430114392524308532) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 1022413882771505178) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7674701301061115166742) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 12080021511) (lf 5435957261) (lf 5435957261)) (node (lf 11216124826914660876304) (lf 119860592590926) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14295916741) (lf 1022431477239513148) (lf 14295916741) (lf 14295916741)) (node (lf 2056419) (lf 1153049058693939232) (lf 2056419) (lf 2056419))) (node (node (lf 14563877015) (lf 17046757502) (lf 14563877015) (lf 14563877015)) (node (lf 12416516248) (lf 125352379449420) (lf 12416516248) (lf 12416516248)) (node (lf 6107619407) (lf 1153040261258608652) (lf 6107619407) (lf 6107619407)) (node (lf 141304358887615) (lf 1153040264479834172) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 11476983971) (lf 7600896322462261133356) (lf 11476983971) (lf 11476983971)) (node (lf 97926090784102505085681668) (lf 124807724097604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243881) (lf 7010483405318030360596) (lf 62129454243881) (lf 62129454243881)) (lf 3473719)))) (node (node (node (node (lf 155659) (lf 3211591) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 963864886311043116) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 1022401787338113038) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992018976014504) (lf 1153022669609173012) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1646761) (lf 3187075) (lf 1646761) (lf 1646761)) (node (lf 8707709976289488486564) (lf 14227767350) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 1022435873407041568) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 7969822186842263846938) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 119855693643830) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 14362280022) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1044959922079203408) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547861) (lf 1153018272770555942) (lf 16443547861) (lf 16443547861))) (node (node (lf 1319067) (lf 981902375437156438) (lf 1319067) (lf 1319067)) (node (lf 68723570810925) (lf 1026933972792016974) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892579) (lf 7010456380421731205134) (lf 1892579) (lf 1892579)) (lf 3227913))) (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 3288670245) (lf 126455514972206) (lf 3288670245) (lf 3288670245)) (node (lf 13490512069) (lf 1022405086275698708) (lf 13490512069) (lf 13490512069)) (node (lf 1958115) (lf 7010456384819777716246) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 116557158711303) (lf 1155085) (lf 1155085)) (node (lf 91277957943849737030778894) (lf 1135039055815114806) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131955422724240) (lf 1022424878693253158) (lf 131955422724240) (lf 131955422724240)) (node (lf 141303419314385) (lf 6936768493214165762080) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147925139) (lf 102262634921991) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025317) (lf 126459138850916) (lf 134702591025317) (lf 134702591025317)) (node (lf 103972048137830297584074776) (lf 8559955859918876213260) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 66528306077753) (lf 1153025970023153712) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 2214813719) (lf 131950321729632) (lf 2214813719) (lf 2214813719)) (node (lf 4228341815) (lf 1035944470581657684) (lf 4228341815) (lf 4228341815)) (node (lf 9003074085041039229092) (lf 7674638246268285353998) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326229))) (node (node (node (lf 188423) (lf 3391845) (lf 188423) (lf 188423)) (node (lf 3154485291) (lf 12080218164) (lf 3154485291) (lf 3154485291)) (node (lf 13893197963) (lf 1022408384944848918) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 7010555464011580047382) (lf 7315693645) (lf 7315693645))) (node (node (lf 783705509597364358) (lf 1080958476085460999) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8781505959783715651750) (lf 13825065036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 1022420481854636088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 811059) (lf 7674701306558673305632) (lf 811059) (lf 811059))) (node (node (lf 2214797335) (lf 16107217008) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 1026933971449659468) (lf 1515577) (lf 1515577)) (node (lf 2072789) (lf 1153011673955860492) (lf 2072789) (lf 2072789)) (node (lf 14020088513050675347516) (lf 7969930289725995352120) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4228046863) (lf 98967589650476) (lf 4228046863) (lf 4228046863)) (node (lf 4765294659) (lf 8486529214475047567450) (lf 4765294659) (lf 4765294659)) (node (lf 9076870068535266394310) (lf 8560262105793049591822) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457325))) (node (node (node (lf 598057) (lf 3441009) (lf 598057) (lf 598057)) (node (lf 33538393350181) (lf 8412670159695316156468) (lf 33538393350181) (lf 33538393350181)) (node (lf 5302181903) (lf 1022421579353014298) (lf 5302181903) (lf 5302181903)) (node (lf 7584210991) (lf 7969930271034297679894) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956877) (lf 954862085975212084) (lf 9731956877) (lf 9731956877)) (node (lf 132503030833321) (lf 138552290541646) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564368533) (lf 140752723607612) (lf 14564368533) (lf 14564368533)) (node (lf 1859763) (lf 8560081973902582349860) (lf 1859763) (lf 1859763))) (node (node (lf 12416458905) (lf 138547391594572) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 1144046255204073548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 745551) (lf 7010429358823966933006) (lf 745551) (lf 745551)) (node (lf 1153061709118554302) (lf 1153040264614051902) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 1022401787203895308) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 1153009475469443092) (lf 62129454227497) (lf 62129454227497)) (lf 3277113)))) (node (node (node (node (lf 548883) (lf 3440973) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 11677384750) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8486466157489704943750) (lf 1022413881966198798) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 892971) (lf 1153025968144105492) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 3416479) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488437388) (lf 15301640246) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62127843418129) (lf 1022408385884373028) (lf 62127843418129) (lf 62127843418129)) (node (lf 13577312605488510992432) (lf 1153025968546758682) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 8053506055) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286629) (lf 125358956118106) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068054) (lf 1044959922616074328) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8523817079) (lf 7010609516003201613862) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269901) (lf 1035945571099918422) (lf 1269901) (lf 1269901)) (node (lf 12685107381) (lf 963886874932985940) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 6789122473134578204686) (lf 57731139018789) (lf 57731139018789)) (lf 3195149))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 139649654702126) (lf 7046832169) (lf 7046832169)) (node (lf 14027399365) (lf 1022418280415428628) (lf 14027399365) (lf 14027399365)) (node (lf 1859787) (lf 6493974572352735019030) (lf 1859787) (lf 1859787))) (node (node (lf 9887797121270329483268) (lf 11543814188) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 105015240155303) (lf 117660227125306) (lf 105015240155303) (lf 105015240155303)) (node (lf 5704933443) (lf 1022435873809694758) (lf 5704933443) (lf 5704933443)) (node (lf 9445818464107210014928) (lf 7969786161343779700768) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14295670933) (lf 13825531982) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759972) (lf 139653278580836) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311374647448) (lf 7010438364923710062604) (lf 119311374647448) (lf 119311374647448)) (node (lf 13872496543863466033208) (lf 1153040263674527792) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214780943) (lf 138547391594592) (lf 2214780943) (lf 2214780943)) (node (lf 8523341883) (lf 981902372954128470) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 7674674275065304383502) (lf 1892455) (lf 1892455)) (lf 3244321))) (node (node (node (lf 1237127) (lf 3359079) (lf 1237127) (lf 1237127)) (node (lf 3959775243) (lf 119858847760436) (lf 3959775243) (lf 3959775243)) (node (lf 44535388921869) (lf 1022425977131155478) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315497005) (lf 7305739397988488773654) (lf 7315497005) (lf 7315497005))) (node (node (lf 927837190347636870) (lf 837765197128482862) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781505959233624260750) (lf 786508) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 46734814781461) (lf 1022431476971077688) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056437) (lf 8560172043696106668064) (lf 2056437) (lf 2056437))) (node (node (lf 3825410069) (lf 1106040) (lf 3825410069) (lf 3825410069)) (node (lf 66524279119913) (lf 1135023662652096588) (lf 66524279119913) (lf 66524279119913)) (node (lf 8523620443) (lf 7231952416195958210572) (lf 8523620443) (lf 8523620443)) (node (lf 17249050869) (lf 1153040264211398712) (lf 17249050869) (lf 17249050869))) (node (node (lf 1318945) (lf 8043591158634331406380) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1080989262411497568) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7010438369321756573716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337))) (node (node (node (lf 1253511) (lf 3359091) (lf 1253511) (lf 1253511)) (node (lf 90673421238059478307651620) (lf 1026919677798645812) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 131405666967751) (lf 1022435873004388378) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735087) (lf 1153049058022850582) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805715085) (lf 1026919677798285319) (lf 10805715085) (lf 10805715085)) (node (lf 8855234388183685070992) (lf 14227865684) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 134704470204565) (lf 140750239850558) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389599349) (lf 7969822192339821985828) (lf 8389599349) (lf 8389599349))) (node (node (lf 6107389979) (lf 1135020364721520718) (lf 6107389979) (lf 6107389979)) (node (lf 105016045559963) (lf 9298113889528636407886) (lf 105016045559963) (lf 105016045559963)) (node (lf 1040471) (lf 5682272792713718054926) (lf 1040471) (lf 1040471)) (node (lf 141304291885296) (lf 8560226106682844512324) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 88255274414894044227608580) (lf 126455380754476) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1026937276495052932) (lf 1022413881831981068) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642281) (lf 1153011674492731412) (lf 66528037642281) (lf 66528037642281)) (lf 3440955)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 1035920284480454790) (lf 102266258800686) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5973286983) (lf 936826794463068174) (lf 5973286983) (lf 5973286983)) (node (lf 811083) (lf 8560226080294565445652) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 3539325) (lf 11476770955) (lf 11476770955)) (node (lf 26941189349391) (lf 16912449590) (lf 26941189349391) (lf 26941189349391)) (node (lf 101553901350691461298454544) (lf 1022424878559035428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303419363537) (lf 1153035864151556122) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161240211) (lf 102263507484730) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 138553095848026) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1777753) (lf 140754334580840) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 1153035864956862502) (lf 8523800679) (lf 8523800679))) (node (node (lf 1319061) (lf 119855827910746) (lf 1319061) (lf 1319061)) (node (lf 16980091067) (lf 1035944469373648980) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132933) (lf 7969714093854136991758) (lf 130307766132933) (lf 130307766132933)) (lf 3326221))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 12416524455) (lf 8855364992568851546158) (lf 12416524455) (lf 12416524455)) (node (lf 15638077641) (lf 1022431474555158548) (lf 15638077641) (lf 15638077641)) (node (lf 1663147) (lf 7674566193072293806102) (lf 1663147) (lf 1663147))) (node (node (lf 774698310208405636) (lf 927836090164428844) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 131404458762415) (lf 126456320278586) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698586323) (lf 1022420481317765168) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464106941382832) (lf 7674674284960909033504) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 84023517546404981246148614) (lf 14630821978) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424645268) (lf 139653412798566) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 1153006176397639692) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 8560136028093227171896) (lf 1007707) (lf 1007707))) (node (node (lf 270351) (lf 125352379449351) (lf 270351) (lf 270351)) (node (lf 8523341871) (lf 117655798022230) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 1153024868229808142) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3195173))) (node (node (node (lf 139271) (lf 3211625) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 131953475846196) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386436) (lf 1044959918186889238) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 7010609507207108591638) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 1026916381478387758) (lf 3288473615) (lf 3288473615)) (node (lf 62125695672337) (lf 16912449612) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308434414017740820) (lf 1130531062167699512) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056439) (lf 8560226086891635212320) (lf 2056439) (lf 2056439))) (node (node (lf 5973155865) (lf 16912539772) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 125351037239372) (lf 101716906541208) (lf 101716906541208)) (node (lf 794711) (lf 1153024868095590412) (lf 794711) (lf 794711)) (node (lf 2089087) (lf 1153030368875036732) (lf 2089087) (lf 2089087))) (node (node (lf 2617548835) (lf 810742498980167724) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 1035953266674679908) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 8559982885914686996500) (lf 57731273498697) (lf 57731273498697)) (lf 3473717))) (node (node (node (lf 1253509) (lf 3506547) (lf 1253509) (lf 1253509)) (node (lf 95119232770189) (lf 8855464075059188760628) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656582) (lf 1022408385615937568) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16175194319) (lf 7674566195271317061658) (lf 16175194319) (lf 16175194319))) (node (node (lf 14027071633) (lf 98964099989511) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 14228062292) (lf 1466419) (lf 1466419)) (node (lf 5973401671) (lf 1044959921273897028) (lf 5973401671) (lf 5973401671)) (node (lf 8389566565) (lf 1153024869706203172) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 981901273039798279) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 9298122896727891165262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510223393) (lf 6936651389728249266190) (lf 6510223393) (lf 6510223393)) (node (lf 3162371) (lf 8560226107782356140102) (lf 3162371) (lf 3162371))) (node (node (lf 99517413531813) (lf 139649520484396) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 1022424876948422668) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 6789194534027151147028) (lf 132506789404873) (lf 132506789404873)) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p29840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cec7cf45b18b1a16c22dac58d0b691d763a1875ca0fb015483e4029808e00a2833c65d20cd3fee02c8ffa9a9f09cc1378d4e8eff1dfc00d509981da107440f5097819e029484ac0a70c81424e03881250f4e1e32848c7311f0d3a1e7438eab036236aa78fcf230d263c7a847cdd303623a8a846cb43146a0b6c4fe508b882a16441ec86f2a1131bcc0909080a10f18e413482670de6421626384c9006d420e7668f650b023d9a840c6390c6e02b47f6507f8ce216f283ec0f508ea41da83dc47320f30f5c2095077814e034283ac05500b20b4213bc65103de09da5e5c5650ae22f2a839c5930c7208241485049805e113c824402980f200a4104506f8b1219cc392906ea0e31bfc129906d876a41b2837c2130b7941b633b86cb8e761b2a835c6ff0c9a1d3e39d874ea0d3097414847cf90e61f3a3a8c73b0ea13e6e1298f9a9faf19ec35c46cb8e9e3f5c365481d90e6207282cc74104a60eb41b648538086011c82c47df863e214c43987dea0cf010c02382ed04b20a423e6c85111161f32832c6350d791fe63e987f8a0c707bc64e5061844e32e25c0cb8100e1417e0388b81016d416612e9058a0bb01f404082f29dd3011c0248ee91e26165c788505b8cf617424d1c54b134541661cd8294a0af21cc429478f91061e3c038481f893e207c038503b80e240ec0f8505590a2222c44c5053856e08723d8c88f0f6141160b7904490f3225c43c86d293cb414c4f2838b139d414e1c6838f1495414626c87918f2201c2448c8310f4f22443d34b818f2e1e325bdc7b703b515b63a290510acf159c2a985550aae2e022b3c56d1716159c5e0456d8ad215b45bd50518e8e1d148288bcd0ae72e0c2b98bb6a0a31d1c3a28b79209f2eec2ad8b8696f315742b08b78a09b059c0a1504b8fda1f5a824c4150911411e45387e591161f9243dc88b10f61b4a419c88310651e8644787a08f2f22443cb504581fa0242821c0ff0121410605e8292a07f208c26e503d80e207cc81dc7bf0f190fe602483f88f231e4409388690f553f460388fd11069207e40f878ea07320cc40fc883103d1f0644187c0a06f03d4048503582e60242819c251071a0dc2818c2ed0d020b4a817c0ff03ba02342564f9587363e527ffc7450d163ffa3fdc7fb100a2102816c7450e521a0c3b5501f8e4e407a7efc0fd03b9219e433876a905b222c41648a1900a1fea3f3c7e710b721cc42d47f38e820ec47ef47618e820c1c1d7836c8d9722843f9873d0ec21b2c1b6502b8956224a814c101095e409e04782fca04b1d243ae86dd06f9408e7f68640a04303cc068501f827a0d3280ec607203709241b450199fa201c280bc7b70fdb220c3f65015848e18323f8c8430fe1404e3a483c10edd40462e4860a90cf1b941be462590ce1892807c67d0ed1403634082ce9fe71cac3b448958e921bc418783111fe615223c2c78511292126131864090731d2413183c10d160df437287708f13228c41c47878f0e212229bc117029114ce299808d0a6d0be626084c3006d0bd617c808705e9146e41c878910d61a6228ac51b0dc61452805c6770e7a1c841dd8760a01319fc3205007889e112c01b50058e7a1c7c33887608b7f16242df50038b1e1a14207872d0bad40063b9876a9fff0f043b54ffd848208ec2d74ffb8b1e164c10e48638f12218c3124ff98c4a224c45188629fef197476b828f05da087241dc89710753fd62298ff388a200da7f8c6f307b702ac1ed811f006d3fbe1ce8663051d3fb62c88593006d206643988189fd71a5c44a889710d93fa67c6886a9fcf19ac7f2c73d0ec13f8e2c686611f8521667eb88a08fa31f4444588589fc303e417d4fdf860e0db27eec253060e0dd27edc17306d13f6641c8fd79146224a3e9c8730fa53f5608781389fa7016410d86871f553f4643487908b870f4c20942bb80b2170c15d821c867f011c11d81e304110cd619a86dd067d3f3e02c823d056e086a08ac7a711221ed2089c11502261bca7e6c30906f93f2e37286f10a253ae67e58ead04723ae27e5c235046e3b0a76ecfcb1dc610ac76e4fcb885a10a476f4fc9808a05ac0484fc78b9210d47dd45cb8b1e172c3204fc583c6081a76dcfc30c821d1c0c34ed7847a08ec1474ed59daa3b5c2118ede9da73b4c76d841b1dad3b4e21084271da53b5621584271da93f0e3a4825d0c813eee02c8fba9f83016411f80909f7f0f0c34583c69f7b08d41ac4fbb843e00d420a4fb980b610d40484fb79dce3ed63498ee0850f0a1c17e4fb38b1e1d1439486f29f630d9c046860c9f5f10fc357860c8f7f22443df4fab84763eaa7d6c16f03b93eae02c81e3043d2036447880c9f53097414a819707053e9e3a1865f0e121d723aacfa70eaa224c3c487f310ee0db431086d29f4f184c30b86d306da21ec44587f69f4b1a3424444ab91461fca252c4a5011212aa7c5cf8b0a913e662c387070ca23e627d1c30906793e8641c84b507ca1e2441184da8b5b16342d648658e8e21927cfc7030caa0e3c3a74f9d914a1fd644b87f49f370c0c1b64f9983de16727cbc43b0c193e5612e83809f270d4439b4f918a4e1cda432c44d098a15221b1c73d0cee093c3b08625114a225c432436186c6022c1b04f8f8dee194c3a74f8d914622827c5c4cb099a00da20bc3d7082d181e042808b05f91816302808f0c0d) (ReplayFast.packedGroup 6 0x462e38090b2a313193c8af51878f361eaa8c2c08505f5460e331839d0eb9460608b8144a2ff0c041a4517d84ba0e6c1be517b8e261bca8bcc6850e5a103c2e751778882183a8bac1ef0e0e166a8b9c30110f545c61c58876a2df1c043a850238e1a1d72433d02310ce1d7257ec54f15f945b638c887aa2d70964149516984b20b4a8b3c2590c81459607180b6a2c705dc1b951618d160f043b8515f87ca16728aec20306794436184910d22b1456e1cb8fcca2b30e5c8a15127826e449a8abd0070c8142de38890b6a10f421c1c150f78d0a43da8aac7110b59454e1098346a2a319543a6514f84060cd28a6c6530e9d452e10185aea2931cb42e847e78fce0d1a8a3c5890e4a21ea8a2c1930705450e184837ea2831c4c09b84f8a27f09441c68760a27b1ff43d48124a2771e4c4495139811e022c29e513787a613e289ac6f7213944ce31f8292a2630c1c1b7512f82ce051a896c23f0441219e313862d10cd408e36a86dd0ed618d41be4185830a060c1bd90229fe31d9c3b28ff11f8544ae0b8853d225302240ee51278e260ce2892c16f06cd448e04284aea2430c2419c50cb8736432a88fc163028544763d3878aa237080c88cc6610b69445e042853ca22b12cc26d511384ba0df2888c61706e9443e18486f2a21b0e0c885c2630795442645291078f0a1d32882c64d0dfe1d32881c0a501ad440612e8fcca1ff099c87ec26905f143ee0fd828ea1f303d425750f7881e11fa877c7290d061da27fec5cf0baa189c3438ffd21de086a87ac8590e9d43ce34385cea1e320a444e50ef83c616ba876c30307161d3c815836ea1d7090430740c984ca032416950e982861462873c24104354396380909ca1c70f9c4018070a1c3222c24150df9096221286ec34f066d42b632f90aca1b7028c06750d9821e050a86bc785110d435608b90d382ca050a868c1730a75433e0b9853ca19b1be42ee8734a19709741c150c9849a1832863c843107943161cb8382a1871e343e58214a1831f6c3c64f6d84c60df2771cee31ce606e47b650bf86060dba85ec0a301ad42ee3c687db05c942e62ee90458c9e411285bc203066d42d67ec874ea16719543a750b1827e1ec43c150af8e1e16b2856c7090b5942ae0519020a153028c06850a78d163fca852c68b0edd428e2cc90a189b6427e4148854a13b194c3a6509b81ea035284cc6891fe5425e6d181b91b1541fe1258608a0e7045c0a1505f8df6149c39950538f1a1f6c17350498a2a144c2648142a08b0f942cc50338a4a1cca800c25306e93fde125860c9fbb1a243b44fa981e60352240c63309013e6e1e984149f17148c39948a380a6426244bc03b20bd223e3a48fa88eab1cec3aa488b80aa425a444c58d20e5220e0129048910301647fb487f8e8e3e2a433c74510cd21f62c4907e90ef1d047cd487380b2414a438c249208921a63a0903290c31d148004857875a3f72143c0f9050d0dc63a083708b33161c2cc4125807a04922ddc5890b7507ce01f81f283eb00fc0fa41f1807e07c21f4c04107d10f9e02083e687d701041f540b3807602ca05ac03b016902de01d80b6827f013c09f4129807a04a2063c04d018d085e0288216842b014410a412d807a04b21f6c04107d907de01f81f6825700f40954127807a049a200c0530801100e029840287ff014c1ff440580a610122dec5890b79078644b81e0909f225c427479391461e4a425c8a310ad1f8645187e0901321a440447c390d21f0a3cdc8690f35208643488608fb321a43ec481190d22082403c86910211e064418780900b220c40347a991061ea23f4c8050fd120a642588289037212c40d462590e61892428c87310e1210e44588888fbb222c3ee482591162092405c88b10a1200e401880a906f200c41b481590062052400c84310011f6e42187da8f97210c3e547c590861f123bfc88f0efd1f1e44787c68da7220436947bb90fe1b4a3cac87d0da51e4e43b86d283c31eec0f040718f2a01c23c6c79300e11e2e3c680708f071e2c038401b8f06006a3c0c78100350db63a0836c86eb1d041ba436f8e820dba1b9c74106e51d3639d874c8ea71cec3a94f8f8e763e3a2a1c73f0a85166e2c3859a8b3b161c2ce507980b641e283dc05b20f541de02a9076a09b015c826502180aa408282dc58f20b53e563a48f94a0630964818500f8e8a403a809c68b20253fce3a28ff2857708f415d4fd384763f4a7fec58d1ff93f560228fd48b87016c2e14fef84ba3fba29bc0570a6d3f363a48fcc9f8b08ec7e24fc784823f1a7d7c24d1f5d086e02c821a843b016410e421f80b2087a111c0590445105602d84148827016c209441180b6104220bc05b082d1db63a2876c8ed71d143b5476f8e8a1dba3b4c7450ed11dc63a28770844301641104207808e081a1c2c749070915263a3854883d7164c0f543dd8b220f72069c05501a5035e02a80d68baf163c2eb414580ae05120a4c0570291051e02b814681ab015406a40cf80aa033a068c05501a102fe02180be8273011409c414380ae050a2d7c58d0b5d16ce2c685b28bab163c2ea45d38b1e174a2e8c58f0ba1173e2c785ce840b011c102420d808e0832104c0470411082e023820a87e701241f943f180920fc21fbc04907ed0fd602483f486fb1d241be437f8e920dfa1c0c74907010e0e3a483829f3f)) (q (ReplayFast.packedGroup 6 0xccc087871300a236ac0298dc71852309c94045a3821e1344030806502c6059c6d18dd10afa14c2296c10f09a2014c6e3806100ca13ec285852d1ba10cce19980531b8e10cc217808d021e1c4c27c8539897a130c0a24333826e043a198c1670a1614e2087c99300a6371c087850b1ba226341988d75066637141e98fc70e22168c2d58dd286670cc46ba898d00a6371c087850b1ba213ec4c980511b561364457833311e21ebc4c28595067e369c18d92091b751ebe02b857d0af6368c6e6816301fe02447e0823b1b760c6c6d3433389b213ec004806100ca0c5438681290f5e20dc295857d0af6368c6e6855101fe129c0c78864866326340298dc7021e142c6e8899300a236ac7ea833306621c446d38dbb1f8e37149428dd304824042942c7310b2e26fa7e3c3d307e926360298dc7021e142c6e884fb132601446d58407086a10c42178fab1ba637346e28da70af6165c4c284d91aea3f5438889a8930b003403080650a560fac4048834821f01446d580531b8e3f1c6e992851ba22614046808f085e05146e2810f1aea13644c6873106ce36ea4c2d2851ba2014c6e380511b563f1c6e98149132600cc0878d750b561c441fa8dc509b226344c287310b2e36ec1978da68b57264c0288dab241236ec398898d11fe136418d8dc51b4e16ac1fa528580a6371c0b38539886614e2941c31b0b2e23da4c9c0511b56014c6e38c29184e264c0b3850b08664a060a280330236173420a527f8236050a93ec44d0909143e28785110de5264e6e880511b56014c6e38c29184e264c28785110de607a44ba821f048208fc6e98dbb0e6225524bac0531b8e309c6148511023637440288dab081e17248778dd312ea1cc48698dba92eb27242bc8974932701446d580531b8e264c2e68c27185249ee08d8148932737440288dab00a6371c7cd8dc51f563f1c6d385b31ba6165c4c289930a4626fa7ddc08d01163eea93cc23f043d49de087816102893f560b08fd4a4eb078c1025273861e099c1be50e78bae439c2e752718b6a091c2d652278df2489a356c0f121b51a8e35686a30c8122563788894a4df18fc133826910fd49b6126816f06d149ae3908fe4a47b1dcc91e52698b1e1cb4360517b8cb60e6481146c1897a45ea35fc6c10c4e1afa933c3511ead49960b18144a4c71d3486b8732a4c3103c8bc92570a3a175c826824124bf00c410d5241a4821a5292ec165028d212e4258892a4b7226c4288694912b15242298894a4b313142895257881e1cb42894b7b8f1e2dea92ac6610525494e2f58732a3b3096c12f91d8915722844558fe4a4a31dcc3ae524fa44a166a926c24305e5492e07282e101661e5c3ea5249a44a1cca089c30d02260cf2923cfe50c3a0db2922c7dd108621ec19084d50e6d490e39a9241908621ba91fc72d0b9d48f633e8ff2907f415c41f485588c6206c42a523b88760fe291cc3010f2548de21d83f2a46b0f7c22f5233892a1a52918c25106d948be12683669fd319ac38b85eb1fd23f9287ec6f1242243f41c150dd9152229c82b88430b361cd40f690dca45b1b9419b521ba43622a2915c2030cc20a3a427c84f10d946fe8df88a6a45317ac2cd92250e69489e2f58598a44b213c443522382e2488607f81dca43f3e347f2521d861a04bc19c521b90a21a5a90cc70307161d3a8a5c66122953fa67f4869490bb1c043a647e990ba1fa41a65217894a12bc07a8488a42b0c6c0f8411b823604643795213a40e1e0a8f2c16723c9484618782670705483e092920d86b2482e3f887ac842f16e410b520982ca08fc1b252078f8e085414c80cea40b038c01d804f020e1e42901c4410c1616d430692018cb2182a243c7110b691206240848690071a0c3b842e38f1a1f6c171479f90061e7a8ffc60d23fb022c29d51fb811e468a8fcc101095d4616042853a941f022c8c24a0b845a225a501ca0b0a4e14945014a0b9416148450751f782e214ea5e2c5db17893fae3238feaa3eb10843c751f3811e0bea8f8c62b0c7e0a3a8f7c16121b147b6126917689e305640838503027d139627284f10de51e5642d8794a3d7167c1f951c381de470a08ec11d0de547a6083812683cb0794104406f8476086a036c5a70c1d01a6036806900de07c43e287ad0f3a479e092800f016547860368069002200548f051e58a1605128f1c799016547860599187024d477e0848126a3bb1e9c09347bd8f8e1ef28edc7c50f5947661868036a3af025406351d580d201bc13982e08d9f026c07780d08d8f1b1c36791d39fca3e767ce836ca3a30974865839b06120c3c1498295239f090c1044feb9fd61d328e6c713026e0ce419e91cb848a081a8e4c0fd1f59207e214858101d6207a8e3c5a707f147164f28a6313fa0e2456251c3813602fa8e0c4c50a2d46fe4218734a37b27ec1c68ac29ec33d842bf8ecaa3771c4c17c84f8a37318447f251b78f2622128dac0df01ba3ad28d9c0eb01c236528d8c4291a1d46be0b5833ca35b341c65b85b91a2d46ae0b28366a353435c3a851a7810a0d9a8d2c09b019d468e04683669f3710bc7cd51a183be07c28cfc283040d4676621831d1949466615e80f305e50dfe1c1910b06fd460e12e91992305466e12e8380a3331b741c15197896613728cac163028d464e07880d4a3231a14320518f8a9a2c6a8c6c26322b5) (ReplayFast.packedGroup 6 0x59447cc1211fd9220636c86ef074e2e441418663034e0cf40cb858f0b1a1d745e2854f0c72164c135874b05de1ad444088f90296056c0aa8369186d23e62c6859107ee23fc830928b11f230c46218c3b186630ac61f48f98b1a16441fb88ff20c240f436c86ef067a4aec8d1805111f20c7464b48ffa53233fc2118d0e91f316342c7805111fe23dc47c85dd1971418694e906119494aee2c6859107ee03ac6508cfb063a3eea8d1d28b0f1a40643e287ab23460c7409292b7802a07c28d1c6d90dde0cf4631810923be4ab464d836902e6327c26c8ca2a0a30c748d0503da51633b464e8c3919ca32b4673929d25320554615c59700a2077c075903c978b1ac43024b918b1a198c36c83a70b22153c1fb8639255e1bbc2c7826b0e960a4c14781970176069c9598b911326091c19c91a30c152f0e0ae815518812e465e1905119522e445e28cdd1886091495b4b918c5e052c0ae814f02aa3104615853d066210f435d8b90978b4a2c5e28c37187630cc61a85cd084e0144074831525731e3c3fec7fd07252f1694592b7011e01e404582451fda14f465e8cd3195604145e28cdaa56f16342c98209062a4adc89e8109020e312a95bc0571fda041489e52b590020e4a959c6390b1e164c94fced7043d4146945858f0b2633b465f8ccf18da30e4672823701d209142e681550212109c18a81250f564064028821f19592f0e94586ef0b1a164c36c834f02b60ce41048029067e023c04582251fda14f40828bc319da32fc61c8ce5195a33ac5e2c0e9084e01448284bc382b60d3c94592b3256a0c6494f8bc3186a014421680e920a61a3c3d78bc4a56b0e4c3fe87ed0f520d74092873118814ace0ad928b198a33fc6218cb91a2e03a418c812500a2109488e52b181de4692957c04700860a52956c155254244f689e8392a557406439887ef06b94aa667686ef0b1a164c36c8315066e0e4c8cf87ff180e1e6c953c0e3254b025c05951cf8b1a164c8e752a382da13bc29e4bc781da037c6104bc5a516163c2c6860502be4a7c0288bc5187e310c61a842b01da1a4c8294bc58b1e1634302831919da339439884d9175d2f0e66d8ceb06323102543c58d0b1e2f1c5e28bc2950b2a1c54252a1a54230e418b8c30a5430c6418d8c9ca53f32b418c8c32a35f0d848d78366a53b08cc1168c96a537010401f8c9ea53310ac2138cfaa077077c81d528fa51e1e2a94bc0e301d6300a505c05114154a4e9458c3f19f6300c65a8155084e038c949529582aa4a4e028822d25231e3c3c5879923cf1e9c8f3528f8f4e04b2946c4f507ed4a2e01e804118754a2607982bd05f52e46317863708fe2e42849c03d21254a1e19685cca50b343c2c08d16a507026c06949558d262552654cca9198a08a465c4ca9846e08b4654482180a2208465c5281a4ea323c2bd8c8ca4eb15fc2be8d0ca29731042c08c3e9723163c6218c3f186a30cc3498c3d08d216e45c850d9987a140c61550a3810e02141b45047811a023c1b44fe98c8a3fa25d7c58d0b1e2ecc5d5cbab0bb62eba808c5db16753f462c6858f15fe2be42ee8afa950f176c5434a838bba2a0a7ddca5314b60f945274dc7883a1e2a6d5c58d0b1e0934305808d06d117362c685930b992f665eb8bd50bd62f625ebc5dd0bc62f5a6d3cc6b18c60c6c61649c988f2104a4e0c597191126fe074905293631b843768516935b347468d873119c126a63118542932716342c982470411263632783e52145261668084d91a3525d664484d9191d0fd62c6859109d60fd2444c07d010e03ec080888892ab0a8c171492f9a36344c2c08c92922f10dc1f948f1886e1eba469cc9b0b2e334a410c58d0b1e26a44d685db13611ebe07d84ae8bf703ec25345cd848a08222d5c7070b2e0c7a2b9c75f0ace15ca2d1cc8318fa0c6c617452d85da1ae227bc773201d13ce21f86b3020212b2274c17f02f600da199c66b0e2e3f92189c7112295019602780651b15043e7e8852a80cb309c61480511b56014c6e385ab0b9a13cc08d806523ca3742032c10f0b2a0ccc0288dab241236ec6138c2900a6371c2d585cd09e6046c2e48dd30b6e019403187310bf6208441a852d0b460512087c33300a236ac9048dbb184e30a40298dc70b561734279811b0b92374c087833f1b4e13dc6e887af0e6223fc4df831b062e07bc6ba8dbf11a613a41cd86f303d20c4a27bc0511b56309c61480531b8e16ac2e684f302364792279c0531b8e01446d585ab0b92374c2e68333021e30a461386dd0e1e482419f8dbb1b4e13dc6e884e509e637149418d74915f0cfc93a88378cc216b23d7cdd31b8a369c2d992848b5701446d580531b8e30a461385ab043e00c40f487af0a1e3eec0a247af80a6371c0288dab0b56087c01891e51ba23eac6d38333021e1c3c9048dbb09ee374c21a860a89ef1c3c94287311b8a23fc27b831b1ae916ae0288dab1f56369c0298dc7011e022c2d58dd10a16105401981448b5701446d5823f1b7609046e9808b06661cc447f831b21b235d2199c10f00a236ac0298dc7027630a461387130666142c2878dd105fe07a418485ab043e088c120823f214e374c6dd8731122e24bc4e489c10e420ec41a69047200916ae0298dc7021e0ccc389850b12e90cce0288dab00a6371c4aa833302ca059c7dd8dbb1ba217243988dd28667))) (q (q (ReplayFast.packedGroup 6 0x9ac105411d823e047296fc09525bd4b86045808703b94b7e06d80b4a5bb01042119018a5b710cc04851bb81ea46ea96cd0930d9d4b5e04b92c4a37711e4068429788760fc2146c28d0c5a0a5a018c4410a79009e0158027003e00c48dd51a38876468a96ac5a70c154b4e0ed91e70f694b462e4821ea59f05cc1b352cd886a1052965c4410a754b26102883704114b1e1e9842f07e14b16073845b01694b0e04b80b4a5831cac7e852bf883a0ffa95ec24d01214aee0b892b981e2077295ac7b503b54ace344876ea55b1ea409652a9887a14ea8fac05323e94a8600f802701210cbe19783270de5479e3cb91e6a417482c096529d87aa0fca94cc24d0c154a560aa91de813f027c0508640a52700f40ed87b50f6e1e9c3c78009024d468e2d383f28f2300f43c8513d807a05642148790a2530f3c2dc8400a12711d423d8640a07b10f42574fd18d121dc215ac2b505821902615c10906360492610c085011a129a036c43b00d916962d2833e8f1b1e343f883589123049c448852a97fb045c8264be182e244a48fb4807844e077c0fa4005900e406400283fe97af1c34384820897a330cc2dc8c3c975f140c62f4b918afa345a5b6c0a31fd92dae8ce8cec950f31dc2c08c7487d318e41f4497595760ec454a48d3a542326c667831d186d146e06e8c2088bb042489e43e9852a473c14943318d263232025c6630db20e9c3ae86e10dda18e42c6858f0b2209ac2a783f700960fa428d8c890662069c14a829317e22f148e787ff19220cb46468c830d6a47e421e8431191e322c289873109fe2a1a198c04b074e146c64283e90cc61b642a7854d0eba30bc22e8331062a0c7418c8c7d0b9a320a22ec58d0b220fdc64486390b1e09ac0ba819705262fc416c8bc519221ffc64686b523f2234c22e843d12ea2ea45b4c5e3174d1ffe22d80e7016d0cc6025851b185e163433186d9074e16442a783f719121d7431c858f18c204241988c910c0a1abc5e28c8d051e320421192b3048e03b463f860b00a208a42208c8f02b2424a198c51b074e06b405d804b0b1a198c2c8854f07ee18e495786ed0dde1ffc19881211fda01ec03b853c866318bc31b86ef0b1e164c36c8167066214f4645808f087a0d9c10f8c8d08fe0ce463f84690b72299a3ffcc2f12ea3f4228dc6630db20e9c31c86ef0346067c14a82930486473c892833887d3012c33183a70c7209ac3a5879d10021ffc44082950526090c8e783e9224a146a1f4c31507d122060cb81a318c11ffe3cc87a90096198c1d387ff034602ec0d38c85185e04244408c8314170c640ab8124910305d431c92af11021734615828e910330bc08487990f521bbc36c8315067a07fc092814d235631323ffc7ff0f3a20040258663074e18e414a829317e2146c12191248fff05d43ce88010cc60e9c31c80af052a0a4c12191cf0a360cb489281ac8a37198c31c83a705260a548e783150db21bbc025826b0e960ce40cf83e987263212025c58d0cc61b641d385910a9e0fdc2a68639255e1d742c7859304d61d2c5c88bc511020a5412191cf07d2064c196812f0a3633b46368ce517f6333c020842701c64a9c0ad82390f321e3c028804b195a420415c821c8a37198c1d3863911020a545c891cf0e961b643ae854d0a9e090c1f48193062a16342c883f704d6146c6388bff01c6025c1c980b30f361ffa28dc74b04d60e9c5c8858f0b1a198c36c875d178a18e444082950486473c2a6854f07d2064c196851b062a282c1c987ff0f362dac13586b503662da2505c74b04d60e9c5c8858f0b1a198c36c875d178a18e444082950486473c2a6854f07d2064c196851b0dde432c18a8b6b0ee61ad417683930ffe1e6c5058b6997de31d4071845b016d282e1e292a717f9146e9548c7887d30c542c7858d178a075c2c883f70dde1b6413581ad067205d428d83e90ef6282c5b48bff16d7234c2c6858f16d52da62c6859107ee163c5b48c3b11a62dae5998b31165f178c5974b6996d2055407180b3001e44f2505c6e10c5e301c67f80e316d202dc059845b012a343c612810105f60af43b843e98b1e16345e2859304d61ad417688ff043a0fa46038cff1a1e038c22d8b6a87d34a2c94980eb14160fa4657929518750fa60758a0b08b60fa2505cbeb17ea055450543e981d60fa45f58b6b816e2da695a879c87d3163c0aa83e917ea282e028822d25710fa605b87990f5220140928009002e225c1f485f30bc22daa28dc58f0b1a2f142c883f70b2609ac6768c3919ca2fec213815501c6146c35a82ed19ce087422d8a0b1959146e2c6859107ee339416c858f11a6117428d8b6317aa2e9c22d852719ce33ac21e91f88a3716342c883f719ca234c2f18bd716ca2ea4293845b19d6339c0b9843d0a791176469858d0b1e2ebc5ef8bd116ce2f8426b86690892150c22d845d0a35234e2c788d3175e0f945b68a7f8bb62daa469c5eb0bba2da41f28bac9103163c2c686630db20e9c3ae8b91178a16442a783f70c724abc377826b0e96065c05d81a705060cf4440903d1856234c9508a7f19da3394540859719392a062c6858f14f929fe95086d90dde0cf4956810511d23fb2469c58d0b1e333c66e8c9b11a60c7453eca7d1502178c53f503d8b1a16441fb8c3b0db21bbc19e8c2b186e4a847dd4c2b8dda1bbc124836900ee) (ReplayFast.packedGroup 6 0x421c14b817d03fa42129f0c72b0a254f7e37d83e521424eb29eec5d922f148d62ec9234a7b71f840e38348a7b30a340d38334908312cc42053d7a0aa457a8b6c58922d94f5629193d39f164f463aa84daa79f1a041e553cd8bfa0c4a9e5c16520354f267fa93c78c6e1bca393c3070e021c9a7fac30b1fe94f161d090b6a7874bec379472789661c9a862c30921891d562ec83df0b591c9e393875489a71ccc26991d6a783016402d85d6a77f178c7c553bda77622643a853bb8e3a0c04922525983024cd22dec6690bc61c642de461b8e56496224bc49701c61a6430d8460a773042409253b78bc61c6439a47238b121c8a9dac26504c200da9d9c48f25d94ec609180af035920a625a84de8f77136c41487ba9f171bec7c543718a86188c1b853698df64da29d7c68d089a19029d6c3e523ad3e2e38d8f8aa7570234045860e90ab0f9442a91d6a75319142f58694a13f1bec1f291d7213e137a9d3c66d0bd619141f2848f23ae213e4278694a74b1fdc2a1861f10f54d26303936c8f8b17449a485d68e471c8c43d401b8f8a006a99bc30b266d4e8e34187290ba1210629184dc907b1d0441e884110f622843108374a48b1bec9224e439b420744721533784b64cda9cdc62b0c7e0a529b8c58d0cc2446c9b8939aa743098410c81eaa73f011c021828ca73b083c2e84297890e0a5c2d7539ba2360a5c18953998066061a9cbc11d030d4576388915ca72b08649c853938c561aea8b9c71d22e54e46396905aa71f022c04282f2a71b03e405f538b83220a529c4c6570c494e1e12482f29c7739040e88d9e9b3336640e88e3aa70b0f5422a4d7f837635fa6becd7d1c7207446cb4d7d837606fc6be53839cf6071c71c4d6d9baa07446b65101872a44029c0c1bf1af54d661099358a34f021c8d343818782098c1c0537fa4de22541c1537d870a18d431f877126f71b8c2a45379896a4de2914c64524514de62248542a6ef19142f591d7109e1a5a9bac79310994dce869814302660ce29b8c3d50c814dbe1ea83f6a6db09241b3483f8e0a19142f584b507ca11242cc883f0a854dae0fe8036a46b48d42d653698e36148c39b53678bb207b42d7536580b6103401b50e18c6a18e431f90e0a6c7092c17e4f4b9cb214147a55361896a150a9afd2c70b5a10d4938535d82020bf29adcfcb209a1472938d2710c1a16b29acc7190cd2178c2de90df0e694d5e66c888726ab1cfc25a8878a6a716bc7cb85b4a6a30d9c19d534f85ae4d3607982fca69749bc44a838490d7218c4355349886a183a9a3c65d0d7948b636a922ca1f7096c87d53458bb21a5a9a1c2631f994d0685e80d7014a0e0a0b0d25d028e058419c533f8d020bb432e86b9051e17640f6933aa67b18747f2533b8c9a1bfc2cd4ff58de20c347fa8548a67346bc19b5315806a0f6498a533783f607aa99ac30921954cce3a7902b0ec14cc632e932f84ba0a3a996c5eb237f46fc199532b849a183a90dc66b0c8a0ccc2f5921a8fcf084c3f393298bba41ba98cd0f51126187498c532784b219743205325886a1042921c7070bd64c8a918d2430d2d4096331825d204943d687a8fe4a2e34864815917087130c0c1c4923096d317ac5b4532386a21c7439a529382aa4a4a843c749210d06163a48184a64318ec990531f8c8e4c7a98ec647263900160298004a41f055c907481f82ba207a845c05b211522ae39088aa8f3f108c3cf51158e024452902c14f2409480e1269202a3ff11048ff46c78c321b1a98ac683264549ae335926aa607055c981504380ae410a615c157185544a62139128a0a3089c828521582aa049a10bc22d042d433611892148b171c6486641e18b1607828f5c0f926294556123915488ef10fc8f54131886a11da013c131004d01b6123806ca5a3090496852278e5645828d0c227234122263148888a3af191491343e98c520fa28c1c39d230546d606d91d6a33f090c8cf51b381c246d243ec0ed23651c7e38f887c90e708f443948618cfa218242bc74110ad0a1e124828680cb01340324fc7885e3f1a941c0ef25050fd621c83f490071ca4401511b8e22446a83dc43120f53f4e0f18fd28b8710bc2e14fc5808e3f12455c3b111561fca991c72921cd4c8608e80ab030d4c7e884926aa5f70c3497d531da1ea49aa448c15911214c6e176916a913f228444f8750a63312ac1b650238746408a98bc6110c2e474a81ac2492069174e34385d2a62b090c14182fca627092c3075311885203b43c152d58e1e16ca8aac43b25a91e7e073845b07da1e7c05b4205840a455410341f3845a165c0ef81f2a61f023c044868d0cfe0bea063c013018d0b2613282c921294c363158484a6171a3424151c78876471a984c249141e0d9a983c65d0d75201602088050f1e00341f3530581e6436a6bfc1bf1afd47868f08068a6070c6c0965301858a190297fc6270c6a0a3a97ec0f501a5170605580a90c8111de2e0847708254bee1858036a5f313ac96352f7806a081a037c1e300dd4bd607a84a68307060c01b52f38ca6112422f504382c6410a887c749221d4bc6185830d200d4bbe0be81791fd94bb6223845ea5d716442c786ed0dc2144c8c2c43108250b560449184859b0b5431a82cc8b3b226c82b859ca5d303c485452e78c8e48628f4c14d23d14b9680c88350a5d4b8e32c85ae823f)) (q (ReplayFast.packedGroup 6 0x33a44f9913f164e191c73a862124ba052452c84d3061a4f1289fc259280a2c8c2c68659275e17fa674c3070e820e3489f8ce90fed501618387410b0e21ec3c987f7109a44fca0f89f2a74b2cac3be8abb060e0abc1d58f2d13e64e941c383a114b20d443a086210c2e184ca028760a74b0abc9be876715760c1c15783ab1e5a27cc32e937d0e8a1bec26883c304b20bb41478ad703da194c84e86211136296482b937123122c8a9bec3c7055d4dee98b90f4a6af12d441653339126187425587f2a623226c82b933ea47f1a348b352198d0e48fa8dfc72d1ff926a642c9104907b0c1c39f8177107a4e944d4501f889a4dec7ee4fa582320522130c747089a21949d782c504c23e9420484e897ab0e34a084bbd8cf64d5a5c5c20327b12d7e2ec877f237e1ccc34a869706aa0d4c988482da6fa184c30c8b8b0e991d4637d83e50ea1134e38e84d3055e0eac37d8b5f177a42742598523027a22643f2882d1086407c2838f8b17aa083c1fd85d90e521752310c73b0df60d441c592192666226431093ba89a7191c39d86fb0e9a44ec44d889920ae210c269531d8cd64c729cec6830e524e72a17c7dd063d50b69b285d690831bec420483b8c8e1d322a1c83b096a150c30f9354a277161c89d9104a85310241ee540f8a7a1462a03c3bb243d4ec629186fb27613ff62d692c71ff94dd69ba93ac8d8f0d441d883070e2e1d0445086c72775215642a8332a7cf16242f193bea20f441c44353578cb2503a924c66b263d1f4626287d110c93d0e12c922a935326a41ba44d38df617ac2694f2d84a20e34a0d902b06d91d462f5924923ad0abe3a882af10cf14fca1442af9ede3cb41578751073e219a796cb151e5a15c45964f2d855e1d44268877327ce14cc583852326ae2a541cf8f431e594d5e583852309a214cc54a871d0df60bfc1848a5906c20d449ab93689e873db41dc8a2a9e5b2a5479683091e853cb65938f6d22fa28ac4f982f505b63cb29f3d2c1271315bc5745319888e4e227a1ca5906c20d447a150b98df642e23e8c72d081e495c5fe851c855f0abc59685710fa22c52734c61d06e91f462a68750855f0abc58a856b0ade2c1c9608ae8855f2aec26882af28261db42998b070dc6148c73442af952a0ebc4018b250b120c1c3a087510ee62c9c33485e3277e2c1c960940715d228ac12980c5042641bc3e882ae99ef084c2de47518ea22cb467b93190aee15e4583940915d14c663a88f6f965a3a5e2b88b149ac30d447a34cf796561d445968779152a1c7437d8abb060e0ec467b8f6f1ac22c5425a937c9ac32cac2bc931915d2219474b818f0326065c1c68ed11c2e35840aa80e325a54df639d887910f6229444c91b88ea34f545838751207f15ac58a47518ea22aeca0086e503024df23a8d3d5160e12cc595873b152a1c7437d83072802200c3728b250b12451c81f88990246506c882875113e62c8c1c3838b22ba2962734cb07152a15d409e83af15d239a422685370a914f563959400907b0ebc183817710794f4e84c8ae8a77f1bec25993e68f9b163c3028d1c84ef191416d91750f9a09da3aac4b327a9138642188250df613843aa8732a7631e4c411888527a5474e1da867704a6474a81fc6fb0966148c3c9903ea13f03d481e4bd5977a4efc5ea48558bd6161c38b873d0df622a445390571086134c43d483f8c92112425a883f213e21540ba93b0a8571c341d2875ca853153458a540f8bfa1ae2431c679088e218a8c5c38d281e462aa13c6350525509632c85aca37346e43a64f6f89a214cc3bc8b070a463dba0bfc17f08a61522a11c65d052541b61c682510caa41b298cc3b707160c0c98b9319243150862f58bd499d31bec25985230e3633a443d541b871a462a43bc38b10ed458e2559162a0eb1df48164ff58b8206b2301c181219517fe33082590d020bb435e86b90526180c2fd41418cba1cac26283a104b20bb4833829320ea0a3c05e81ff03f6065c0d3940b10ca3fd483b941b05a204840a08fab254217fc20393e8a83f096499f541d8c9e3ac2a0dc63f08a2114c9578036a8331c242d754178c66502aa0ac72b0de5504e9f98fbf1fe550461289332a81f40ac4344297a7c60a5aa06c1990a9150063b694010ee1502e2628548a21b0604886540983022192a03c68b280550169dd87f6a8071cac3b854018cfa1df2758c34f07ca1bec405882522be41140f68731066a048c2704e4f881e1cb434290e69b5b3ac472781b71b594ffe1c293fd8dca1dc2923c5fd22f12ede2bb8bb68da71cf4369521f8cee3f925c5d21f11252e0e3c2875091431fdc5c146d38d8e1b4c43d88a11707229c92346c78c421b1a44fc89f0af215c45c1489f979a15bc5c54877913e21da9fdcdbf037e3b32424c68110914fe67b38f5d09b2384a993c681264d4fde28b8515098e104a9fac23d05e53a5e7ad81991d2d4ed628b85150dd21bb426484c700b64ed274bcf5b1d2e06d40d28ed0a2b306048ac53f38e561db28f9c08923e54fc69228898a7df36fc0e88e64a76b4ed432053ed86120e5c7b643f9886e0fe29f5c17103b93db61e08f6ca4731c7491c53e98d06173a9f3c71b236e3e2a8b3c6630096459a9f2c43907f14f7e29386fb275a17ac9ef90570d92223439953e38092011c2da536b8b1a4f8a14bd36b052d4f8e8878309098e) (ReplayFast.packedGroup 6 0xa3c14981ed015e228423085d909164c1a5a9c3130bb21ac439a834f171529ae4bf85ff13521bec37e854d14d6155c53649a98ae226a25a6c55915ed26a64bf88a710861c744d48af514ae0d4439b8527162926a62a685fe92ff153c2ffc8a50f0a17fc37b839312fe42744f4497f935217fc4bf8b4d0dee22943c2909d220a2b625a6c6f7114a1e1445388430e3a0c4c2ec87330dee427456b852715a127f684e8ad492ff17fc12b838b0dee22943c2897e935317fc37b83b10e3a0c1c4fe8b4d07a226a456c4b4d8bfe27f44d4854b162d28363c2910493fb095c1c586f704aa0ec438e830713fa0d3c5388a0d07a2293a506c2550e3a095c1c589fd069e2834538c137229d28362a58a5693fb1bdc4528785114e210c39a85d9062625fe84e8a4e90af0f4c1f948378e1e20da2ffcb2b0ab22c7c2ff854b055e2e922ffcb4d0bfe2c7c1d8875f0ef20dac1e28a0d04aa215c2a58a7090af0ec445287f50a962cd44bf826b13fa215a4bfc8a7108625fc58045ff8bfe2d3658f854b12b32c444ac8b008bff17fc58f854b0ebe1de412a83b106d60f1c5068a718df2229c421871d1602149c39b941d15bd28361b08d6114c517fe58f83070762229c45287f5108609541b5854b166a17fc128837513fb05d4432856115dd17fe3af8779078e16343a3897f141a17fc12c8661275d25fe38e852720be176437d871d0e6e27f41a8831314c517fe5068b5716ee17fc24684a51ed525f624a86490d31219e2ae8b9a90ab09cc925482d8cea4c622a0c82d09621d3444985491f1a12ac2a047f3910e22143c28f8d23711dfe4218b5e8a833f940ba8e6889ab19fc8ab401b807e006c403446580a2013c1a643498b0e193c1a443d1a13a20b42a088931f1a12ac4334393871a095a1a4c7410cee094c312421187620ccc4538843104a1c7410887090cbe0d245a986fb0a4e134c399856116b217642f18b4d22f22d721a4c65f0e120ec419988a50fea229c42187e50fba22a442888190cd61d2c38e83070e82192424a86950d321764a0c85ad03da0f7c22f84650c46187c07283750fe609cc95287990f3a1ea4400839306a21bf419191730e6e0d2426a814d23bd08461d8830704222d6c42a897d12fe0f42108c649066622a4428866b092a3fa434a85d90bc629c45e741e18efe08440f04b5f8a4e3ac439b4b4f892a48d434a4a758dfa4c8a538c5610aba2e148bc8bb887a30ec419988a920ae229c38e83070e82161c37c921b265a3fa48eb887b01da0d541a9849907a2438a1b1c44906c528262928f92940f1be49294a03892212545a749cd8e8648fa4acc55d0e4d215e183837510ae09444e648a18df2193c2cd46d38cc6408a363d07d05a109562b2838704aa2cac12bc71d04ad12e688e812884af1bdc89f425584ae1bf412a84b889fb29c49c88a7489730e942a78a5284af153c1d8875f06d612e418a835106c2095c3bd83c71e8d095e1c383b1060e1c7445087e509720d441a3820f10864c8c39b82570a4a1f7418f81ed0bb2095432d941909fa0e9c5038a030b164e4450444fd84a207bc4558b990ce24e445d344b9874a09545294257870e1c741d883070da6228442187e50fba09541a8932306421cdc1a48107085a13f44484255a6660e1c37d917f07621c74183895912ba1b4c45093170d8e12e425a84b3096e210c5318b1f16224d649ba8b430cd60ccc42a88ab11522cd412b825510a22d7c1895375870e1bec8bf93330e3a0ec418386d3096a2c7c2598b1126b2228442191d3146a1d7c34082af0ef2149c39985d90cba14b29acc38713fa094445586710cea2cf43e88aeea6670e94999533d8a4e0aba999c6fb070e0ec438e83070da61b1c25a854d14ad4956207851ca2ff1c7489fc30707624c5c3a7933326f541be12c82d098d31cb434385d0970709ec142864090cf4cf41ba47958b121e5483747bb8b0e0f943dd475584ba4952393c2af1529134e37d8754855f134c15785430e4e2c8c1cf8fa68e4f1c9c58a913f10ce0abc2a190990e562ba456b93a709ee2c9a433cf6f0e4f219c157462186a245fa157cb83165a0abc3108b14855f2e0c59684d3055e1c9c1bb854318d22c1c674d4171fe531a626982af0e4e0ddc5c18b2d0a86407c2ba8ae897073a5c26982af0e4e0ddc38e83ab17063f9433a8ae910ca15dc5834b838e4e0e1c59586fb1706229241fc25d05e518862a1856b0ade4f4c583454389a6150c1cf84d30a860e5c37d8b2b15ae427444c87e5055e134c39d854306ee0e1c38e83ab14b20d841a8830127760d240e38c688a87134c1578621162a1c9c67483c10eca1dcc5158b270a8620fc52c454395ae12d439f871d055e0eac37d84d106a20c049ac8b2526ea2c8c384865f1ffa17649918887110a4f6c2a153758df6161c9ba483f95ae1c9c6748773164e134c15787650c422c544a2894309a20c24386883f1646197c9b5913f8ad62c1a41fc4d3128a250c38e883f0ea2063c2919087160d33a63108f6e8e4f188426885508c43134c4a2894303024dfa14bc6590e220a5a269c4d3162a12d455d871d055e0eac37d883c89a715342698387055e4e94595937d15760eaca098727160d134e55d871d055e0eac37d84d3162a12d441e44d3855e0f0c9d28b2b26fa1d1455d83070e3a1bec26894130a662c1c2598523027a)))) (q (q (q (ReplayFast.packedGroup 6 0x1c74386854d0cea161c309861f0c3234643ac86c716a6205c437855316362d3c56a46c78aa62c5a33ac71d060e19d44d4450786ea1ca437d871d060e1d0443c93bf105617649f483fb027a141a1e8c4b702821bec38e83070e822c3458883d116121c2432f82af081a2d4c309861f0c32205c4378b4f15a512de293872686eb02640a0837509662c4a1bac1410df6026438e83070e822c4c5708523096e0dd45a582af0a9a101e2a98b2086eb0dd432c809902822c4c29186fb0fe642742038a648a5b1c4420644d38e12197c206c5270df621e4296440791321c44412884309a50dd60a086fb09a2026438e83070e822c4c5a284b30a460f4459b85330ef6346443d88790f262264443882326d2136c1a883df14ca446c38889ff2762506c32f8b4a828329ac363867d06d6500c1e1837514d61b1c183871d12be0abc37d85270fe623a433e940307563cb4157867d28061bec2038899220a427445d8141149d101e26284d10fa219f439593c128060eac157871d0fca210c82f85d9272a4e449f4820f1f9e101c206834d0276145c29e807f010a13a42539393281523a633e940306d60f0c33e940307563cb433e940316b61fd445d814120ce19744748a5b0b1a09842b18a50917722dc4fa88bb0b1a1964130856313d51fd63fa910496b719f452e814113ed2d6632f93e2966b0204023804500fe0d9c19a46c794d60daca0986c70ef9257e1ba8a6b06d6257c5ac941292bf0dd4535872b0e3a0dac33e84f728060abc4ad895f15be0f0c5af8b350b1a19641308b5a96bf229c59e87d116b7158c5774b598a9a1df2535ca6b0d8e1bec04c8b4b14ca4cf43f94a6b94d61b1c37d80990e3a0c1c5a582af075e3cb44ff8ae116b20c4a535c6c706ea026438e8b4b166e1934882889b1132206442182af20be177459f87d115e22b843ddc3e50f7527f62fe85b0914f177485c922520bd1fd62ee8a6a8fc3022488b47bb891a4bb23bfc6690bc6229a363c54d06e90e26815866686eb1bec1c482af0a4e1fcc33a871d060e295c1ba8a29075a3cb44f883a10efe1bec4fe83130d8e22621bac7bb0cea1bec1c48375055e149c3f98a570cfa1d14268871d060e0ebc79689f104b20e849b8877f95aa2c5c329909d0efe22621c4c7bb06ea0abc29386750df60e22363c5d91086417a1c4c67d0e561d1438e830706d62c7c3b988610cb60eaca1583c314ae0d4439b8887110a1fd43f08389068e27c410782ed22ce096436386bc96b3176484e8a6ba1ae417a422c71d0bc633dc3a8d0df20bd0dd63dd8675163629ac15783750efa42642ddc56315cd0dd615784b10f7619d438e8751162e1c241ba858d163219a42f1905f111a216c2dd83fb0fef1d1439586f30a3a3f2c0b3927e86eb149c3dd867509a21c745ac85d920be210c42287f716b21764183880307562d6c2c18375036a44425adc49515a90dd643788450fee1a542c1861d036a0dd25acc65f0e1246fa3a8c2af0a4e1c743a88ad494d71eec33a8b1b0e561c7418382af13521624309861916321a0c5358b578efa1da2535c7bb0cea1d04183871d0df6149c1e88b170e561344384865f14d62d4e32f87090a4e1bec412884309c129ae4378ffd15aa176491949a98e821bec58d852707a22c5c43d87931132208c442893d09b6417c58f895987be1764856493d8e9a42743238ada914f490482f486794be285416d89ce907b1c7439b835114be281c52d47f38e3a0d441c591a90e6d1eee04c8b210ceb12d437d86718e3a0ebc41e4667860e41622a0c74d213a191c5b7452d8f26221c41184e1a7a2417a25bcb370f762b821e8c587236e281a1d8c73507272cdc2f58b4484af19b424893a884ab1cb492a4099813208462b28e9683c32c9c2ab8b1a813315341d8871d01323f9430894070666095418381e10df608441e8825707260e2c9ab89f114522c6c52b82590cba0bb456a828f245642740f693d7162d0f465e5821184220e4c0f086fb07621c7404c8fe50cea199c308940706661d7c1838779055e149c3f985410e6618ac22685d913d62bac2968a2284230ec438e80991fca19d45779005167a078426887d112b107860f083d107621c7404c8fe50cea184418382110dee1382108c09907621c747f28675200a152c10843d197960e4c4f9855713e108465d88ba516ee1f4443341e1876202641999005096e1c747f286750c22501c12a875f060e1de427083d103c22c7c10885ffa0aa1d321e8c55716560f4456b44e18a962c04571844d0a8112de37b86f90dfa2d0c59e8b35279a298a232c2ed260d0d261768f4284232c7c58d8a29283e2c5a0f0cb1b163228a41768bbc8133026437d8a6a813326a42ff8a6b09a21c3418a8349060e1c741d888a70fca119445287f5108622a412a8741055e155c82f85270a9a27c449e8ad50bb21cdc2b0821104a215dca0e865706aa2b9c58d8375160a2c5c923865b09c2506458c810903da16243389147024a189425b87a501320782535c5ff12ff1534450c54f0c9f2d3457a434992fe17fc2a683490df6150e57a855715ed0d263af85ff14d6198ca15877b0a9a229c42182550e3a2d4c1a485430aae149c58b8ad5283a1cda1a4c71d04aa229c4218a6b0bfe198ca15875f0ef62d4c2a6897f1152206482b8af515a22be4224864f0692289412c868105da) (ReplayFast.packedGroup 6 0xe5c0c083830c7e15225b4d0d721c92d7e0a08abe96b7050454b484b8e32191c2f192628b7b191c2de884b0e992d4e9c78fde969f2c742f58b1696972ea45d985dd17592d0e5b48baa967b1c4c55a4b378d1211fa535c433082929960cf84f893531974820495f8b824e5a49ec0fd05f921068c391e8905310fc95e42b1847a079c158821a8fcf089c81d46cd8872012402a80f3206919d679b8e0709b23cc225cc159021212e22ffc0f905f916be2bd8f3a86470c8c2c5cb4b0a9a141e5908559165912ee1cb910c864707645638323164206044b3896309760e5c9bf44bb8a0e0c8c590871d0976226442186f70a962cb47c88b02897744d457043238ade0c8a231cf9f071e07bca17889887270f2c8be432395e21bdc0ec8ac70e3a2b8484e889b1132224c82b885b104a210c3c48323168a118c1cb830909760d3c2a08b03275a2cdc38890b7224227fc091884116260e4c8868a371642098c9bc8175218912ee5a286f70e6a4edc2ec8b3f22f229ac58944638dee1c7428387350e6e4edc2ec8b3f13521b32191c6f715c2427444c88430fba226c40c8af10e760764563871d0bfe176433a850714ca1cdc18089a9162645e459f858b0bd245b459b86590646502459043238ca6259422484b509762c0c38785ad0b5e0f7c0f692f308c60c8c073913c8ceb1bdc84e88991086226c82b865315e219d41a787370fce26a458947e795e21bdc84e88991086194c44d90570cea0d3c3f383970bb219fc40c874b22f2443459f8b210b162cdc32c85ad07be4bcc24587790d6d1f9e2ec87110e262cdc58185dd0fcd19d61cb85d9108620942a08b030cea1c4459b85dd1d621f9e59f93690d9b45e458946758a822c0c1848397066e0ce40f68123127a2cdc32c85ad221a0f7c4148b208bff1bdc570909d1132210c0ec8ac70e3a29d439a8a65069e1504581905f165915061cb81370e2644821c9c6f70cde33dc16d8b3f27ba3faa1c4d33b20aa44121a4cb81254d076604c83490d9a1bdc51b839303b227fc32a838d07121d3a1c9c3ad01321bdc43b8a6483b30d2404c8a37075a259c4b1814116061b3437b874b06d60f1409b83a10eb22cdc1c9864d0a820d3c19a81ed03b217fc99d41d99606258c4b38759166e17740ec8b3e8a831b3404c81411606258c4b38759166e19341c98349146e0eb437b874b06d60f14183871d0fce2cfc2a081d98cf62c0c4b189670eb22cdc1d081370e2625942ec85f30be219d4177895f26da44940a58165165a1de470b8ed11cd607641d8495f866a0ce403786e520b519d632e87790d710e4e0a080991606258c4b38759074204dc3898349146e0eb4366874b06d60f143bb83930cea3dc41a78335067207fc03686f10c1e11048a04759874204dc88d875922ba0fbc8ec467581322d1436683930ce90ec60838790869302641b586cd0e960d241b0850712be0ec41d487791e810ec61d882ed0cba02641a48a650d9a257c37b874b0d021de435c85d9235229d21a4c0990d9a1bdc3a583b10ef20d2459e89ff0caa504259ec25907422cf45708b3726223e3a1a4c387071a0d244ff8b3704b219342ff933e967b096417683a12455101e224862487630ec404c814116062c4c2a58407165929ae37b87371353149459646758c8e1bdc38e8541a20e1cd21d8c09906d61b343a587770cea15041b0850712be3d041d883a90132257c28386f7060e1c745328b37168a4b9c387866111321f74421831f26ce1cd21d8c09912be141c37b871d0b2a41ac44c88430761257e1c58a648a831b3437b80990a820d4c4ff45418cea026412c8541166e258c4b387588a831b3433a81370e2612f437b80990e3a150444d889920ae210c4af83df09f2147c5038b4492bf02648eb8b448f9b16343e648498e92212249ec70522bd23a6382918891771d0c8b3486f8e0a411242fc65122e920f61ce902490571104864482380a2484a3f9c7491fe11f7e37c90dc8edb021c25746cd81321b345a547598cc20e8409b911b04060a548ae83ef01764bea366c54f0ce91b1e328917503de1f7a33ac14101322c0a338c6510bba45d4912858a8c2705543c845f9814e4e121a4c38707160e34532834913fd14b636a84f68a0f0d4453244d3887a129a1bac72927d10d4e32a8bd4855f1da47df876c82830dd41a984b302820abc52a437586ea0d4c36686fb0e820d441c593bc855f0d4c25984b502822c141ba84b10df61c74157852715a64274329889b11322064421873709a6141c58444d38df61c741ba909d1132210c82f85d90ca605041a984b309a5141ea0e87bb281a13762268ae487a3079c111437582820d4c25984b5162215345824355856e4fd21a9c6fb06ea12dc3f9871d0e820c1c89d874b0282134429983d10b12184c68c874d0efa226434788251086137426d87370e66109c1aa83530bf2217c3d38125020a041c0a48c5a87a30abc37d8375096e1fcc38e8741060e44ec43d8899213a24f456c83d1149d134e1898bd513dd125e074849687a3196429643758e4e05041ba855f16210dd625b837507a20504268865b0ee650ac29983610df63d5c2a683510ce2295a1e8c4b702821344183874107a20abc29984d316861df49f38d190a0e2cf2269c67506c2134c66c854d06a2154c52b44d38df61c74183874110f2221c269883c8ceb)) (q (ReplayFast.packedGroup 6 0x1b2a7c7c72715ed3d0e21e90369e5b3a9c6a582711d753b6e3938b289d8f28a416d89f09d633cd478282711ac93a5e313930c9cd312dc39b484b8dee212a72fc72b098a35825d9c44d176536f634187292781229e38c88a69ac3015c02d851c99ef0c041a8924495831b949ad493b958224ec593855f03022194586493b95d6158c5934939927224ec0484c5b80b64b6a5e9c143281d28761de83bf14392efe0c08f94906705948c047e9906614c2063c0710f1e20543d180c7080116fe3f485be855719cc1554bb38d1212225d5c17b0e8e18dc22993c296ef067c19e4b618e8e4f1c2a44b5f82f61d1c262872b2792502a5aec5870c9a3fe483546cb8b1e163430546c5a1ca415447446c38d961b0c3628f9c8d873f9436186ca8ff3191c3a743ad8bae17441eb932485570eb433382130ff20aaa59ec17b00de086c11f83369593091c1034abd9b7a3b1c0db8e5e954f0cdc11f91ae954705ec19e8339048a449251cce65036e36fa50ccfff05e9283604e803692f31a3c3bd47bb82f6011c022833a8f03159c827475182f60204023804500fe4d4226fc5d717321742156cb5f153105ee156817b09be157c393470d9b3e073c72040618f521e0403081248a7f050455944df941a25e455e82ad02f61c3439387510282137c44d88190c9a14fc14c8a19177e2ecc5bb87bb1565286655e82ad02f61c34393875102821fd45bb8abe92f328641568abd02f61c9c38684df113620643fa864d141a14fc14c89790f762b9c5df8b1892f32ecc5ae475194322af4156817b0e4e1c3426f889b10321fd432689788e1b1d443868a9e8ea32af4156817b0a7e1c9c3a8870d14721f4a520c67d0786500a3a8c71d0bba1d449944a3994722d84156817b0ac61c9a51cc2ad02f61c9c506853f05321c345df8b770ab22f4a110ced70441286e2f585dd167128365068b77160a28660bd82ad0ab21c9a506c17b133a0ab24d9cdbb1cba06dc762486990d22a6a4cec99d156d21a60a08ac08a7f05ec156853f10d226760a08a9090d314fc55386d5156e4584513453f957a21a40bd82ad0e4e137c44d88190fea193455386d5133a26cc8b0853f02822afc3e88ab30f762ac229fcabd02f60ab439384df113620643fa864d0a7e25e654c89790f762a2a4d9cabd02f60ab439384df113620643fa864d1366286c3e88a190f762eca4d9c17b055a05045bb8a1e933b21a44ce817b055a1c9c2ac817b055a2a4c0a08ab8933b2a9c9f68abd02f60ab439387f50db61b542b1855914722e1452048698e1a21a451a47138e262a8a434caa702f60ab438693ed0fa72b140a08a9e8e27050456447118d1e1df237ac0510fcd16661f185f10b3105ee3898af70ab226cc2b1899d0e262bdc553870d0daa283459e871315ea1f4c55e8aa70e261b6c36a8fd1089a0eac2a4817510d227b436d844d154e1524389817b02fe1f4c55e82ad220a226442186890e221bd436c865d1db6096c49c893b09d22eac30d8afb15e617744c64b4d8efa4262506c77d1fb921b6506886c967b2d3459e4869871a21a45edd02b20d5186e226861a97ab0dec9374b4d96ee1c4c57a87131699263638d903290df197498d47f58e321fd2364c86f20ae2234293905f0d922632566cacd10dd2a9e1568aa715430c8c5504bcf81e60ae49fa4b878ac62e1a5dcc14115152ece3898ad117660ab4545814115612ece5538ae110062ecc1e08bb9177e15bc5674bbf8db61b545c24bb9976615ac5694bb396ee2b525d5c6850e221c4c36d86d508160f7491d85ce954f0ab45538ba98aca1c9a5d1c3bd15252e2629183e521ca43c488a4b618e1a2bba5add3ad159b41548724aa78aca26ca521c099157d26ce3898af6933b1c4c571497995262a443e88a8c9147102423f485d82b6076c80b8358904b0b7c16e878c902f26748bc89788fa71c4c3868b00855b0ab436bc5651651137e326885c89b714848cb42ad96922ca42b182ad163a137c40b867d157a2ea432687130dea1b6c36c86d70daa2ca44ab895315fe2bb47e8844d0756152442e81751132224c8c58825095627ec32e93270c8228cc12d900115ba13a436883e51756136c587851f08124f8226fcac3055a2ddc58e42ad855a155459442ad8e262ea4156817709be2d6c2f0c55915ad137e2ac8ba2855b1c4c57f8bb3177e2ee4156855915990ab61e084b517662ea440b867d157a193434786f50db61b542ac89b31712290c5539261220a2d845ed889b11320f945ad86730e4a084c82b88190fa6216c412859925e6137c26d81cb0b7e0ab42f0815911452efe1d58bb9a5822bb25d9c5590ad62efa30dc40907ba4f9430d4bb1811202340ee4bab89662eaa5d6c65d25fe1af25d5c52109b5205e54e8817077a205c5d486f524922d025d4c70d168d2e9e5078fde902f1c345a388170e262bfa40bc8170e1a1df240bcb4116922af438887130daa205c882889b1032415c3268fdd094a2e9c2b18b50974f0f9424a886f0f763de42ec85db1f8e0dd45c9481796822af43268b490daa2d847ee83e517124ecc40b880b10de176c8778bda957b1c4455e8b3295f31c8489f4abd8e262af43888af8974b11342a44b99886a091c3074b8b8c8e21725c2c68524c11f1603781ff0f892d6e9bc8fd921c92af6393871116b615643888abd0e222c5c5bbc6dd0db6) (ReplayFast.packedGroup 6 0x14450a878b01b2030c2788bff01ca038c3d940c385320364407843d086210fc67e8cf919fe140c2dc80c3080a3f6460d4019995e2ddc62a814d236e00f40288a150f1603643e4801919f51f2607680eb0f67292466040199b8e2ffc5bb8a1518aa32bc3e4880f09e210f4218843f19fa33e467f8503042e16e400c840289e3010c6578b7718aa05348db803d00a21ecc50a878b02461b8437686ef0dce163c36c8ff119fa26c48458cf909e20d146798a99198203a406f8c891836015404d818b11f13fc66578b7718aa05348db803d00a21ecc50a878b02e63fc427d853a9fe305cc083814d027e0d146798a99247e330250acc550b1e164420c90c521ba33fc2108cf9142a104a6e3ccaf16ee31540a691b700a200f437086ef0dce163c36c8ff11b8e02340b9816f19fa3224071878b083e26c48d64ff1811203643c590c501ea03fc7f850c58b1a163c9294dc796ee31540dd923496ef2ddc9098cc096ef05946578051007a18bc31c858f0b220b641148b7705a249048628089019603c407a8413191233ec67c81551b8d43160b29241195e08a4028803d0b1a163c8628c8902aa4952862c16503b92dde5bb80d901ca037c5ff91a518352dde657822916ee33cc6578051007a16342c790c524ab1e2c20c9147253233fa862c63902b233f45fe83c3218a0d82929d29911fd2dde0b28caf16ee0a849b68cc096ef32bc3ea9213198208a45bb8cfb01da0b94923c58d0b1e1a3c349860519fd2dde6808caf24263304114862f07560594028803d0dc2163c7d78cff228e1dc45bb878b2483036491fc0e9246b07746444b7782aa05646448cfd259e0d843bc824516ed484e0b2936ca373039c3c551b7845208b4660921319fd3fc660d81b719112a6654c8c1b01e60af486d8c71035e3eb46444a99836e29268e48c888fcf0144116878a833b03f40ce8343245631520cec19d242633fc3988cfd06b705c47ef419d833a3f7c64f834f0dde1b640b48c3b06760c6c524419d80060a6411580510b1a164c121919f239e2ffc18a835b0fde340401d80fd05f61ac435a8cfb11fe039c80c40039a02000c0a5815b1fbe3222001d1b719fe06743f3858d0b1e46e462a8ff101b206ec6448169152e2a642ee85db00061ad454d4ff1833a3fc411580510b1a164c8618fe5233e09ac5ff803b0f161e0c3cb87c7042a004405950c380a2327c94d81df218546e68f787e6833b06743f351b78b1a163c5e2419d868647bc62a400399f60d3c377858d0b261b640ce8315000603ac0738c8917fe467c0d083369fe316342c784191a0246dc91f8c55083233fc47f842102021ad467c84ad142b11e40e88c1a8fcf0d3c90d91b9068631543f38419228e42dc67f47e79a0248d4644834f243646e41a08cf31876327c18d86ef0db20cec0ab928b045601442c6858f142a296c52e82bd1836037480c87e70fde09ac1ae8ff10bba33fa91fc58d0b1e10648a391b719fd451e20c9147084248ee81b8cf8a46b0d3c90d91b906863154919c0fd2457058c0ee521b8dde1b641408339239d46e661d81570456327c0ef831b042a1f1c3f58358833b08ac8e78c9f03be08543e387eb237232240ce921b1876055c1ac521ba39e46e40cf8c88a37333ec075815b193e077c94d822b00a216342c782150f8e1e0c20c91b911fd067618a91cf193e0c6c0ce52138b1a163c5e28d009f73106485b88fe800733ec115805106b61fac3f787c7042a000c0ef9019193e23fc20e804704863ee467c419d862e30ec0ce8ce4a3b3068467251d783462ffa8dfc58d0b1e181485b868f05ca33028dccd01236f092c3588608a363055409251ada11633e28d4c22b068608522efc9f50bb6177c8294c1781ba03a460b50558c7218a482a5197928e217c45b518b84823e428bfc5dd0bb62d02606d17f035e06c46064ff18d623fc28c4c58f0b2608f410f517f989a070c6085175808a164c2c880a3022200da8b9c09724953fc67f8936297a3163c2c98241043d14c604a924a825346b429888310f4e04a45e88c4293ff27fc5a24b778dde1b641d28b76a2af455c682514fa29e322a8b6c42f07e5459e8b3842d085634328b3d1b11a2d457e2c68591122d455e68785b91969453e63f85b91921167632686ff0b3a44128a3c427085a33f289fc58f0b2649e289dc50325c94476124935ca22f165c65151159a3a34042cb8ca693832704648511195422d22886c2d10795409631c86ef2049441e0b292a121a5437e22090b68d931c1436450dd849a3e4285bc24b0d953f962c685931fc942b6640826f1909418e5fd8ce508b6339a4c2c985188d417e5f88c8104e231f2625c20706560a4a607cc4b181e06dc630505998c6319c1388bee9017202c44c8f9ea0ab02ec14a504f846208d464c5045901a0ffa820c3df09f140ee11a80e905cd40de2c785910a161052819d2ef070940ae1c79062a04b4bbc1c149c1938231f2811c6390c520a4417682ef1ff52176074885ca02f341467c845b180140060ae8b7a9ffb329c664827118113fe66538ce10636311a7f8c58d0b1e0224043860893ff28dc16d89fe9fd31a4c66442818b1a164c1408fe58486081a198cc91066232021a4cc8917fe31c4071815506913f6623380d496db045c5b64f9d8b1a163c04384a30c113e4e180834684ef093c13b4f91887e))) (q (q (ReplayFast.packedGroup 6 0x334c0ab81232436327c18d8c2b024a31c40828b7716d9067600c8cd302ae036407680e101ce03ac6608c1b17fe32240ce809b195e0ae4067406980061ecc0344349847a089e15c8ffa80d300f40018cfb00520064669815720320144657801919a61634034833f193e0c6c473406982461bbc2c786d91f560cea014c4190852107491d8cfc800700646698157024600f4377858f0db201a40018c71021200a418a833b024a486c3d58cc10fb2089c60d804d01be406420c8fab195e070c1518c55237e451c67f422781ea000c63881090032334c014831502461bbc36c833b00d2163c9078fab195e0d0c62a822724563222113c003044d00a60018c71005206d464441a18bd62a0a014c01919a6055c014819d231232ba014c349193e000c63881090032334c0ab8029024a1eac3cd8cc103422ffc13881f4834333041a48c9f000631c4084801919a6055c01481250f5a1fc43d587c300d206841bb826f23b10dde2c6858f13b627748d08377195e2f4467f41a1869218e431481a1051d0dde00c8cd302ae17741ae434981fe16342c98209011607720fac09701ca02ca014c00318e20064669806902ae048c01e86e10dda1bbc373858d0b1e164c2c886d906360c6464f8ce5008e486c10489930052082c19f828b1982023c67f826b195e2ffc0728051254a1e643c791f5228e33e44e490888007000c0c78c888007000c07180dd17fe306c021805516da0d22001c01919a601a42c6859300060c5418d8319193e3394023802904160a2c1358bff03ea02cc0498fed022e0d260dd8c5483eb1e643ce87db069101a62c6858f044a08e411a8cff19821acc21f860880070064669815703ea070467981db0b1e164c20987990fae0ddc0348873195e000c14c9305037e306a034c01902461bbc36c833b193e334c0ab8cc109e201a40cb8bfe80d300f413880b323ce22cc00880690f1513c631c86290522065414743778032048c2c68593243633041bb820b067e09ac4448caf05c20a6415190db18350dde00c81232436334c0ab803d0dde16342c986d906720ddc1ac920f0fde002400781072032065462a914717fe33fc059826b15910dde1bb80470c5e18e42c78fab195e0d0c62a805716da0b441e144138032334c0ab87ed0f520d74092812d0a4e041c67e8bfd18a907d600c8cd317ce16143db87b90fb2030c64f8349062a07d21a4c01919a6048c90d8cc1046a055c01e858d0b1e164c2c8899304160cfc1048cff04d632bc04791f505c233e4151841308f2306a0fac01919a6048c2c28be70186327c90d8cc1046a1edc3f687b50f4e055c01e8125025a0d741ac8009020e0434085871d0df61e3c62a88790a52451c443873281871edc3f687b50f7e1e9c0ab803d04620c6c981812506ba0d640048015021a042c38e86fb0f1e07c40fa87930ca221342cc40199a02006440f8c8902aa0d24061803d0b1e3ebc67f8cc1046e03a427886390b1a18a42c7819703322ffc14988f90bbe27da50ac19919c9207e0c7834880330d2400c87a70b1a164c40f8bff008602748cf8195193e339418e818b191205540928105020e3fb402b8c54903f030c00c87971492285460d8095103e02ca50aca15069200643d38055014647246448155024a04140838fed18aa2dde03f81429493038c5244a99857a436a50ac3150b9a327c18e8ce503320d2240fc26b103d0d2650a8c8900321e5c638834917fe2a648e48cc09533039447c92a4942b31c41a48bff018600643cb92a704d623e4660881f8492040417e86b51a010d26638881f069113c602884f0903f207c6608a1523b2042400c87a7024a0c5418e85cd193d28560b780c301f6010c00c87bf02b2053467e8c55087a3f048218caf048a327c0d08ce504de414240fc0c30086042400c87a70492207c0928159029a33f462a843d2085207e2c9858d233e327c18e91d889e344fc65743499912089e0da8c70818700f489f8caf00a21ecc1138cc10452030c6448155142a0a641518c1b2562207c061913f195e089c660822900a213c401e8bff11f20d2240fc227198244fc657803d00a200643d98229018632240aa8cfb142a0a8c60d80550532491c3d385930b22436c05190bd011201f4042803708ce041440f921519fa134429e4a1599f6491c27890ba8187089c66080190f661e5c8eb88f9254a030a47cc58d0b2609ac13891cb193d089e00c87bf227e32bc3d98797044e306c50a8bff012a2a6464480b304d63f9447c8c9e9533089c60d81bd19e62a640d88c5521aa31c250ac227183628540ca8c71034206c46444a158b2616348cf8c9f00321e9c672831d032e068c6388c89136304248d8422780321ecc3d38055142a327c4d88c8902aa089c021809b1fda04140d58ce50f930c740924227807a44fc65780190f7e1ecc50a8c9f044e13c402889b1191205545ff87c919ca2ddc135819906912dde64f822701e609241799199053233cc86183452426315250ac055049200643cb858d0b26011c2e68207233e0c541358bff23ce4a940a68c7116da31524d8c0190f7e44fc6578c9f03462ffc47cc1a519ca1f2613a90508f6733ec07380eb17fe068c64444f18832431200cd13f0031030e0c78c70803300f4657805116ee31540a691b7142a1e2c00c87c919f5006600c8caf16ee31540a691b7007a) (ReplayFast.packedGroup 6 0x3e08f80c10a36000c8af91670552003c2edc7311651003e0078d06823f0304001915f24e9003e11c80c101c600ec001858d0b26014c8fa878b0f321e9c08684d1242a04b4981800f062a328c08f80b28b472fcc9438bf88a5713ec281927718b11276214849d207214aa2cec0e901c62fda2ccc05300a232c22c2c9e5165515ce76d8af68a370574278c15b19b5122e1128ffb20c1120e075851a86632e7c2ee8b9c844f2ca43938a6c83e3345c5d78d0883431ad43be41958b1e2a040d0848a8183120c00180c1182216342c8923722be06542c68591251906566488c8d085630bc0ca8bf101ce07c4113815702b2320c3668c8e844f089c63e834918fe077c0288c91046600fc024858d0b221e2c3d3833118c213c48ef4331869231fc079805501462db46268823068a2a6464341f1991a06545f880e7185e3244215822718fa08cc01f8055009218bc31c862906621aec82f8291119e07c45b68c4d0b1a164427883b083e3233c5f88c2f18c24a943cc81f10f1d0656617819503e305641fa8c8e832b01542c885930092026c01b8105185e3234648822718fa08cc2b980ed19020d2463f81df25620af40ca8585024a1eac3e181f104d6470a2c2c3152796168a0cacc8718fa0d2463f81df020a026c0778c2f0dda1bbc6268121068a06549038c850f4a1f222b9c57300aa16442c98049013600dc0828c2f19223234215822718fa08cc2c683f709a21e422b9c58d0b22014c8b68c8a844f32441138c8322be16342c883f5191e1cc42b9928d243515ce317862906621aec5a042279922457c646842b0b1a164c2c882450b9a4a1c1038315065630bc01e83f5191e0564113919f07ee0fcc64084d1085e220407682371916014c25c4227807a09ac21586390c522fc414980e723ce1f9c1138c7e8a5f09347e445059fd23472245c58f150a2a02085c62f0b1a18a42c78605216e1af2060c0030182042c241c0030b1a16445d883f2882708a413982a324950dde1d08206854f19441c690708217163c23385c3191611ac20940c18006042c06082a919150306001915f0006115c0cf81a301820aa461e86370c5e120c15380e1009a01242c68591180202541f9807b011e10e46838159031e06948408c73204a04141fb84d10a9e477c1bb87ab04d61e6c05942a98b1a16448b642a78b1a16448b68d048217000c0858413033e115c8af8d0f084218dc1fd862f0182120c31c858f091633d4153918922ae32d416b82a914790a9e67a8d0f018218bc31c858d0c52163c35d8cc305a60a9c51d8a3d0bb628fa245cc3f0c6e18bc06084830dde163c2c986d9091621cc8ab91c919ae486c650833b0636299a245cd0f009a030431786290d76330c5e3823709160fd468681590a0a0ec43c88c59020a434a282c58d0b2213c626883f689170fd466b8d0f0b1a163c6868731172645fc5c743b1829a0ec2200c58d0b1e1002209d15f19191006359907e8217000c085810d8b1a16441fb410b8826000c245863707f618bc060848308ae16342c785930b220fcc047810b021a2e32085c58d0b22000c245863707f618bc060848308260fcc04784f5185e153c26883f508ae32446478be501c201342c7859302162e54086c21f229d042e0ac803d083a1bfc882859d113208cc89e8071002e0434085881508021c8c95f44578b1a164491b4413800618dc1fd862f0182122c24180e1009a012431c86ef0b1a18a42c9859103460fd40c781a5033e02b41c183f707e6153c03d808d011e10ec01b810506ee3f7c149437789a21bbc2c6858f0b26081c8e683770826328c89e821f20c1104e2098ceb19da08cc89e437797d630e4618827506ee28041c589e688270c741bbca4d14d20e344e942e396f215ca152c2a509fe140462b42a59a0e141462e428b80ae045c2784029886640da001c003187647bc014412382462ca2014cc55000630ec0cf80291911067621e92a28053000c61d81af036e31c40148c1a824716342c78bd880d31abc302402980aa45d200cc52b096e14ba001c0030032334c09182350462330490d8c9e8007000c00c8cd302ae00a462a8107033a2ffc14581250f6601a2145c01919a616342c9831506360c6464f8ce50516082a0cec02918aa041c027800319f600646698157024600f45f3862f0b1a18a42c980e700d2049418a831b0632327c90d833f1326082c6608caf19fe23fc35d826b00960d0c349889715560b8c5578457054a0a6c5ae4069820e013c67d801919a6055c01e858f0b221e943d587b12032106447f841d19f2105427d813f06862f446574029800633ec00c8cd302ae00f402b802900d21eac0ce8377183601343c587bf0826327c18d8c2b024a31c4082801503e213c45ff8275142913c62c9859100862832209c00319f60674014801919a6055c1bb8c1b00d21eac09186ef0db2104c18a8339024a04240cc8c7088270064091921b198201346698157007a16342c9833f1326082c6578cff04d625521bbc00319f6067403487ab0052015c00c8cd302ae00f42c6859306ee33042098c9f008e2db46388109024a0c5418c833f1326082c6728caf19fe09ac14587e717fe1e5c0fa441380d21eac1bb8cc1000633ec0ce802900ae00646698157007a0c6c615812518e2002400a8b6d0f16010c3df8bff04e207c21bbc0570032)) (q (ReplayFast.packedGroup 6 0x1dd43218661168212bc13688d0821f1f2c26885a30ebe01f40218039008e012404187170fda22c44d3896908021c3c2da87930eea26dc33089af095e1bdc463866b1fd6454416c82dd05be2264758884309261ccc39a815f0aee043a3f6c5a30e2e1f2c3af807d0086011c0248083128e100438785b50f261dd43218661095e1fb44b788bd12d61bdc8a8866b1fd6226416c88431d6215ec39947ed8e7a010c02380490fda12fc4e2826d8cd612546b28f051ef2344434a845904da21aa25fc717008a012437b91351132210c399898d0a3e13e425f84bd0aae263a3f6c8d5119a44d433587d7892a496a3e5c0470092176496a89468f9317642f585dd133245e459c47b9892a3e223c9c04700921c3c32c85b48b471e4c2d147b38a4a1c6c39b47938a9624fc2ac89428e47071c6bc46cd88b64b7a2fdc6f109f1177e0ad8e0a8bb71cac8e045a392a6168c2e6891b028224122e6c08300fe020403e893887eb0e741fa45a38b46258c34583c104c606649ff45a39072258a2cec64d0caa2322295c90f11e60d444d0451b921225cc1a888ec890724644808351138d100e5b48f8a88031c245ac43f7874e0fd612c8663255d0ede217885680bf03d41db405d80ba00340058009000e017c18e806123c50ede218847909510d2686691db18550b8615182e085530edc50f428b81c24b72143c00107be2612060c0e3050e03040dd8bec8183038c14380c1252e04a460380dd17d20d245fa83e7180216e4154805516da0a2a154c0010b1a163c02389b90b2e2fca145c0e3050e06d45f74287818203ac06c82870906026c0cb8c75051606cc67a42878182462406e82a907ee0fd460e8001018204a461285930b1a467c6098597182a16e420082490b2616348cf86ef0db2309c35a8287235d10066118c250b1a163c60c873117bd0fde21e85fb05520fd4317863709110fd606080dd055210c43d786b5184d0f9e23c83e68553065c04d80c1055240821f3c58f0b224612154c0c102520aa41c2c1b518f10aa62c980c10b1a467c04d846708f203640da834900021b8431786390dde163c6328c6318e644a40ef828b0b72204c3b8838518de2afc3e59111076a085a145c2bd019d04a621f8400823f0f3c1ff410d80260f9a060c0e90dda1bbc60b859d00aa026c0218fed018204ec0cb81a702410306628828b036a319a035c225046e08e4119806b197901a62c6858f00d1000e07481da8003000c1fa800080cf461c961401788424062007c12d0f4e4ad2000c00308ae003c00080171a2e08b489f8cb6802f0004007811f0002005c116810d001e000c8af80c1025232d42c08066825344fc007406b8c72163431485931932312c2e6406780d6019c112858d0b2644fc6198bf520c21734103831504d64b4a00bc10d000201ac0338225001e000c8af80c10b1a164c9428c43002e1734103831504d604a49698c0683e303cc54c4129801e000408fc0170b1a164c8cf913f19510436000800f250e005e89f90608003000c2c68591251a00040f88d07023e0304001915f1a1a03ac68b8bc3188200f48fa852a8003003c001915f01821bbc2c685930b221b640008581002e03a494b8cc3251a467c0d583f3067a411a00bc0c100021604007800322be459c0f8850302ba16342c8810d007a1e2c03887a7102a0fdc26882a90c122a1c00b81971805005e6829215240a04b400b8c59062a100c9049156821b0304000800322be16342c8928d22950006007800322be459c0f88503018205741a7858d0b220fdc1f984d109ea168c000851b021e13ec086925d21b10436281815d09a20d3c28d878b0f4e04b418a90468003000c8af916703e2168c2c6859107e601ec1fb84f509a2003c08680c102ba01242c781ab0a9e40949498c390bb600044da8929134a26ac1c585dd227e04a22edc5032001168e001915f0182163c07580e90906330c1a49157164914ae3db81db0181146e01e803f0076168c5f54503a27e1662154c4fb01820574001915f1a0a014c2818c5902ca460463a86090a5630fa0f8c2a900050436001858d0b2245b4001858d0b220fdc060815d0006457c942810d180e343c07591671a12014c01d878b0f4e003c26884f5021e310c27d81f1242a05940828144821b342402980c10006457c68780eb250a05748b3858d0b224a3462183f7007a13442ef400f8006457c8b380c10b1a164428d85db001e043468b8d0f180e4a14075928d18860fdc1f9803d09a210bc68480530bbf043c3c581f10f4e0a2c94a8c78821b000c2ed800f0182146c8af91670b1a164408684d109ea177c66d8cd717f230dc2c080eb007a0fcc2178cd500a6043c3c585030f4e314c94a828b18d5177e001810d09ea13442ed800f0182146c8af91670bbe1b346868c41180a03ac0cb8791021231da366c7310afa2ca22efc0030b1a16441f9842f22be03040298d070bbe3412304c1090f21043608680028bbf1cc42c08b288bb718e42c686290b1e164c11285db046e08e4119822d197a326c655820705024a7a2edc2250b1e164c66e822b043e32e2007c11f0182038c28d800322be459c00785db09a213d49498c428bb70304071803b000616347e385db1a11003e001915f001e047c06080e30076146c8b382a919aa176e0298b7a801f047c001858d0b22003c2ed928d1881) (ReplayFast.packedGroup 6 0x1f402180470092020c2578943092a1dd47828d650046226c89a909d01321d4c1d889bd04ea446c468402380fa020c00f868f095e010c4a184950e961d7c3ba8d6500923de422c80471e0a344433580230c8e1cf401c88510c4a1a5434c85d90b2e4b544de88df053a0cca011c4950c8e00e402380491152229442887850d2a1a6404c87530bb20b641c392d5273e237c16d88c8803f007c01188fb0e0624c484e88931f1a00e4470900b1229008e00f8b4102f6083c4c48931008e01244d784bf0bb24b542b089bb0aba1f244b8401f9262194c10780390696007c29180230b2a1e4c1b2898b11ba23041c787170cee43d41dd890a80470c141a588b7003e083c01183651f3e224c7c6900b1221008e011838f11c9008e12786771262083c39e906b16ba226c2249057004611647cc831f11dd008e835889b0f9e24c4127865304f207bc472401f807223641a58931003e204c329867700462324495824f071a0fda011c20f069624c400f8813004622dc37f85870ca641b4481854b0e420eec1b18926804700e446e88c113060a9c491401f80e6007c00e80230f260a5a1a5c045008e0d2c0bd851b072a3e8a28dc34b0a36246c024911b1262194c01c894720e2236228dc38716690d2e49886530a360c141a5917111c914a6957825d12350d2e1a5891a8a471bfc38183648a3700e428d83b511b1146e32e803908c6214c46b4463877624121fbc3b50d850ec637b870311f90d96477879311e90c8632c8320841f083c482434b8cba214a107c039041e2362190c047009227f2182c03911b1083e107900a84db216441d420f90b24394498410f8a9a24fa058c04f0761026637f909c8073043c01c830507ee168c4a980990162240c128941b1136241c82b85870e7a2e2456690b9105a24342ec891322f22422058c09900720fdc182881311c607bc36289068133168c4a9809908c60c144a985a30e2e00e42c3873d07ee23947cf838f06a20c049f8403987ee168c18289530dee1c5c058873d00fe0124040852b1132210c01c8365041e260c48888f506a20e3c1908736841f00e4295889910861f9428d85a3060a254c37b80b1008e012429185b30b621b5436d8627041e239429588991086168c18289530dee1c5c1a5826d0e6d0d2e18283f7071e020403f803906ca14ac44c85a312a61bdc38b873d00922414190c7dd06a20c04922832109b23342107c7171216261c47785d106a20c0410787370696147c09d85010a2e25ea291c52b1132210c18289530dee168c38b85d90e6a09b447280398a562264421889b10a20c141fb86550b46254c37b87170162011c024808101060c540bd88130aee121c2d986590bb2183439a8733069e147c3dd86e50de200e4491892d123e148c3358695124a123c3e589208073057c01c8099121622b448a85290cd6209434b4577930624440a0892a8a570c141fb865512a61bdc295451b860a0fdc32a89530dee442418283f70caa254c37b851b0a571d3c1c38b35060a0fdc7cf88e48a37168c182895307ee1c5c058873d113214ac28d89468a572264421889b10b6168c1828953200a1bdc38b87350e3e0d04482451b8b12011c02485d90bc616c42d9865902f624544c488fb071e33da241c6590b610fde45b9067129e09642d1830512a61bdc0218047009219ac32383f705224abc16c83870ff2226c42886970bb217ac2d8894687ef043c18289530cc2251c5ad8930860b0c1449843f580fe011402380830a7a12dc6fa8efd06323bda182c95b0802251c4a9810f07ca020403f836700fa0c14482814107ea09ac17e83f706a22394231c81312350fde021804700923bcc6ab82711e490fd62d183e50086011c0a083f50cd64ddc45b82d904b2198c14843f5925a0fd44664305a0ce22dc087808100fe0d9c0228047060a0e9419a430587ca020403f836711ca011c02481ef1de609b61a88904821f1734058c0b104da043c2d189070132247c40988eb0a9e25bc326830106a21be4231874d117a22648338843248625aa058c54f021e09b441185dd0bb20fdc05883050b46204c5218912860b05ec03f80450092020c8bc853b09f21bc43a840b18fda208c087826d07ee250c241830520ce02c418fc54b11e50c162d1855d0f9102c61368943021e208c3f685a30e2e44d444c87dd0bba176437c80b122f2232c48981ef071e05161a88301063d02c6040807f06ca44d444c88430be617c437c801f028a0c14058854b0a550c1645a8a09118502c60f791351132210c37c8045008600e402384631a9a37cc39b8e4706020c14058814d0a4a013c85844838fda268a1fbc10f04da208c2f589430b4601f404184a70aee2134241851b20ce0fda2bbc26d1286168c2b089091026026449044838b4601fc0238081109a146c46a897703de12341b284831de9146e2f585a3226a226c44c90570fba15842bb838f1f32242428d83010b5521362b088ec9047043c2ca88230b461d7c03e80810106419c30784af0ef6010c0248d691efa116c7c448238fda09b408785a30a9623144878099124e204c479881f90be489453a481386121d423f6c5710b451f2e03f801f081e43a21fbc3f7138915de4b89067117d09b62d18b290a96155c4d0410f8f96168c3af873d00fa010c02380490106043c59489bd12da100438785b50f26))))) (q (q (q (q (ReplayFast.packedGroup 6 0x173600e93b48b7b00749b545b3803a4d922d8c01d25e116ae00e92fa8b4b007481a44e9803a13a22d1c01d21fd167600e90fc8aef007444a452b803a421a294c01d2109148e00e87f2830b00740c2451b803a422226cc01d21010f6e00e83da89af007443844c7803a401a17cc01d05f112fe00e8fec892f007443f4037803a00da048c01d012112366af82711dfd115633e93ce815702ac22a434b94ea0d2c44244878e8a5052241c01d0dd60c44187825d09a911c637686e30dd21b6c93d41cfa12e073c0de8e4480c300f40304463898a186a22cc649092d0a6e0b7829a85c3037c170444f8de22b021dfc03f0de9006e028801a86d318f41b441838152060a145c04d05150aa61df82a8875b18cc1d644498dee16f200fc14d003d111e0848a0a823f106c08f4043889e010a01cc17b0071017613a805c80e71dcc039440181123e721fbc4c728510fd60bd912087d705ec88743bb82f6487219bc17b066d0cf60bd833c867305ec19c43b582f61f7a1d8c17b26e5006e0ef801a87471c643bf43698c5a43820b0c17b02c10d963968b8486c71c1c363435f8e0621da1a5c6fd24710cee37c9228866718dc990411382f6044a00fc1070249004e22d88050f3202d40038013003d0c860bd85a480ff116c03f431f863e3b440ea8da2863f07040df8dc2860b007431c903285ef06f40e78e3e855708a486082e0854f01dc03a81dc830700741338182853f077c1a4429d82f60cea14dd0a303b909e60788fac84ef18047eb421d84e607d2107c01d1051043e6ae8d690e62359a069c59709b229ba056c3cf08360faa04cc423008203ac0ad878a810741ec351408181c603ac6b2407f81c64b0a03ec42308563dca024c03d007634a2023c8430fca1c741a88a75068e17649ce404582f60c3419e404384ca0334056403987323e8a010c701216a4d8200fc04108b6108c871401d803e007401c88d91236008403f808106cd0086482820f004201140238335070e2f6c3334021803e246c00e80490042446c4a34021803a011c0248021090e251a010c8b70042083c1c68305041e00740bd894712a6196437b894f0e9e19bc16d810f11350086107801d008e012432184870b39007e409801d9262007c49a83050086008400e848d135d007602188e500fa020c00f84a9003a00e4069807f008a020404c80c51ae20c6c1af8db68133010c03e8083003e12a400e803901a6011c0628da48043083c32488e50e761c0c3a6848f0c9219e4223807d0106010c00f84a90132007401c80d30042020444d8893103a214434c86950bb209dc2388c1f07f6218c1ba829b043a36a213bc48f0c9200e40108081053e0a8c431821b1965007e00f89630d12010c01c807d003a020c4a180cf0ab224fc257927c84a706f40e78e368087239400f8963010201fc1b4803900fa0084041820f0e761c0c46c895304a6176402189470f260c8449c821d1292241438c804500920c041a8879504263c4426b8df88087254c12985d90b2a0aac48d82770d621a9413c8043008e41a213bc2530bb209dc482906b21ae29d2129c2a7128e0bdc01c80210102094c14e894884a700e446c8021010216dc10e825285ef00e446c802101021ca410e894904a724141a882528557193401c88d922e200e41d988d8854f011c0248482841f083c4ad429d8436416a13cc8b71016465a129c2131dd1083e1298b3511ca083c129807f008e020418a829d04f23bfc18d83691e8109e618a820f00fe020413c429d862a083c129807f008a0204709827986d209de199831e84db3cac6aa82751de1083e1298099080200e403e8043008e02043b98b3505f60a3404080830c1e00e446c894711ca22dc4a9894f0bd6083a129c3a5073e0264200803900420204041821b04a61ca49d1860f07862182129c39f01020e1c04c84010106182c136865b0ee619f435c82d9007223644a4891b120a094c155426d870e10041d38953128e286c01c88d9128e239445b8277129d083e01c807d008e020413582db03de0bdc7774099803e258a039c65b0cfa1ae200fc9530e2e01cc4548851007201f4040801f05f609b420083050cee011c4a789470c8a17ac34b82db116e02649cf8fef11ca246c1c3829c80e701cc182410f90a2011c02493e30b66190c9a2401f803e256c13c810f00fe011402180470102083c1c3826f04e62cd469588e506d20c646a6420f8802251c087830500fe01f4040808312a61c5c10788e506d207bc14e891b073e153c1fa893884f3043c13c838704da100459a82a704d600e403f8045008e020482e894706d207bc77583191be10cce0228047062e0c646fb431f808a011c77d831d1c1d0a9e13c8387166a239213cc01f04f2256a14ec30323a509e613c810f080209ac01c804720ba23944a381ef1dda1d6c778427984da083e1d28b34821f007c107895b0cb6043c29488b6821f0c141da820f003e256c59a840100fe01f4040808311ca251c4a983030b0e1be438b921f114a153c49c9355021d083e00f820f12b509b600f895a841f0e9c45b4099807201f404083a305f64e7a00fc30508c6007a011c26d0665007e011807f00fa02040418939003e19ac380931f120901ce8058904804700e4011807311263e3446d900b120d01ce011801f10761bdc4b64023803e191c347874b0ebe) (ReplayFast.packedGroup 6 0x389c09686090f4e1ed40ed84991f110aae3d788f1054710f427c40a9842a004411a91270dca0eec2a082d9062a134434782a302ae21b409687ad0fe20d742a7854b05420aac7df81870786028c05482d085571a3c3be876b0d12129478f83411ee10a8e1dd8541026e37ec6ed8ded1c220144074815b0286413404680850a96388c0cb84af030e34bc70f80a3007609cc21482ab1ae508560088235026e0cd42a0831509a21a3c7d5806f0a9e152c10a8151059a21b48f487ad0fe20a8c1ae42cd826e37b4166819705bf06bc6ef42cd8532141416381b91c2908568938137066a3eac11a83bb0a820c54268821502ae21b409687ad0fe20d74347854f0a960a8e150877d21dd0a860ec8aa11572155c55d421580de0a647e986e51f56173c02c86f10dde1bac09b8ddb23ca45041e983b70b5616a4164809f0a0900460088215034a04dc706805909a2449c19a8f3f0dca3f4c7d582a30346173c72d8d5b04e603944208093012a025c2d58db91d22102c9744215834a0b340088137066a3eac15084d1026e01bc14c81a3058e141411a82d90d1e063c2a7877d042a20146b48097249647a43d5879b05be02c413992c309263d8a282c2351c2234bc6b982730a610a860a88235026e0c54268868f031e0a848f487ad0fe2153c436835d20ea1f1a150c2a11c290b3600882cd034a13440bd81370a8214140ab8315025a1eac3ec803d046a0cd4151806f1cc60a641638d89009a037c80c91d5034634ea282cc43188a21dc6ed42cd846a004416684d102ae0c5409687ad10021fc4436835d034a14123e3caa10eee0ef47b84505826e0c54347833505463eac7318505112a40b2282c68f03b20e443a587771ced0b3609b8ddb1c2a22046b982a3031a07246ef42a382c60eec0a1401180221a3c44a8f58842b03fc3dd81dc80230a8c008810705b2215c18a920f06863c8c00ac68f1129004609b8dfb05460b6442b8315002238541a18151062a0d643f587c70f6215041668015042a0a641e142cd82a204fc2af8a9480230044708818d054307146ef401182a20d0c7de87eb0f8e0a848d48011038a377c0c588551a5d0a8e2a081370a0a38346ed8163026e37ec6228c4305b222046b982a3059a38540a38143110a0f1a166c3ab06820b3450b450590d6150416c85051cb63c4c43f82a10756220416683af143d22060b192b88a0b21ac34788810a0a39dc44ac54f0ef9141616c8504910b1cac18686c091031504347888506820f1c44048858ef63c8a282c1630a0a050c1d283ba8a0b1d140bd868f02c6051c0a1872b169a40bc3be811b0a0a3e22440c77b1ee121fe0bd8cdd19be3d1472d887782c60f1c0a381430e56046a435c2d910ae0c54268886d1cb6058c66e868f10d63d62438c7990f5204aa436c157241a04b2435c17b0286051c18684c3090e1dea42fc4330a16059c29d45178a2e21b442f45178a2e1d1c3a287808a2f145c2b2886a90db1d143a187788a2f21b437486df02c605c428b486d8c7618c495c848490d71d1c3a288638ab22e1a42fcd150afe3252194c17b06521bca42cc2832719215e2878857046e08a478948578a1e3c2c1168f268a1f08ac11c82351e1911ae2878470818f0134235841d018d214e5a0849509222d42426c5890bc60d2a425c1b50e47212c0e58722909736340e88e2890832104059482d82ae1e42246c423002509b61368d4f0919112610984488d2b10dc257445f8c92214440c845f12b21a52414c3c32059083e0b780ff041d208e3358822904b1a1c45d482384a20e34455401d80aa007240ec43723f11bee0ac815d02be37922d3c03d252113862d392f723450aee0f182bb0876169c7e2929d1705087e37d84e083d307a410f480b81e602423c0c78110162f042b58bcc90273b147ab85811ea519be3828fa126f119b6337866d0cd228f2405c571176d09d613a859713e920167448e9f0d263a8a3c0c5650abe15645dd45678afe15f47c342e38ace0b8a29ac08b0a690b8e171878117991fe6162907d0c811fce381838b15f11fb618582068fbf1314243465588a219523e7c6fb1cd11f2e1a8871d0e6d1f261f290a111d11eee04691228f2b3f142b48faa8f2734c422d8e208eff06ac0d28d4b1db2116c7704775848e093414e47598742449a2aec55d222117f61c68ab08ad317f4a12455d8a9612f42b48b050aba152c58a45698ad212f42ab8b06862f09bc18b89ce8ea309c495347398492091414640618cb619f43b986b6801b00340058009000e01848f14733866e0c2c10d472181b64a9238fc03b01ca4062383c0e725851b261c192110dde0c4426a4257945617ac3648a2b0d1e28d43be825714461c1c84c90ef144e28bc292884a8e0f159451b425790da095a364c54f144a1b2451046ff95b60b6c51046f584860cda368c43108f24bd21b7c6d106dd138629384e08d8f027c05f443f88fe10fc90b4661872a4cd412e830922ba1984101938a8d8b1be492787388d87171c7d544078e7e101a254c437095100fe01d803f00823c048f58d628d33432c7e18311098d1a5e558838b149d19e612291aa83eb03941148b8103e9007600e8f428cef00748124667803a2d7a32ac01d1755189600e8c5a8c3700749a54601803a2f522f9c01d0eb1135600e84d484c3007413045f1803a50b22e8c01d26fd)) (q (ReplayFast.packedGroup 6 0x8567db8d691c4e085400187ab21061e6c13987b922c91e160aa812d0f5600f407480b12032398469c827300191d4613980b68a0b153c170804900220b6409b83150d1e1df47db80e90fd606b4402832b0e3e1a4c11b8e211aca3e1c75881550a091c7e6b48e2713621eac3cd87511e111416216800d0b4d0b8602482d9032e005440281b51f6d02ce02c8784809301240d280b2803f04b400f81591ce90856096801f02b239ca06fc5ed0b4d02ce17081370d1e004402483a50a0a1df410a8def06560b6418a84d1213e3b9c11b8da31d4e352c79680df012a02cc3cc87a90f824adc09542158d1e141421e90f909a2085418a8155025a1eac3cd803d05c203a4347801100920e94282877d06560664275908f046e019480c84271d32358c3a88f00842b1c7c3478049074a141421e877d026e43e410a471f81d21a3c0088049074a14143be832b074204dc18a84d10356427c38f803d02aa04b43d5819909d6423c11b80652032109c6e281b11d311c7e86a87c709d64b5470c8df70d2234c2282c71f01ea036434780490356004419583a5062a1344282803d0fde06643be8817046e01947418ee5085a12e240bce811d4a35246d0810904e221c439047ef8a0a00f438f80f501b21a3c02481ab00220cac1d2831509a2055409687ab0f3606643be908f046e019480c842d1ace3c1c3a88ea08a0b01241d281370d1e141438f80f501b21a3c09b80490356004419583a503321f1c3be82371bc234c47128df700ca00ec3a8815d085a2e023e3cddf036235ca38fc71f23f60042026c04d1b051c7e34784ae827f037c0728d2081ff041c09f4049809203fc7d6801080931a3c2a78011026e0c5426882e1035a012421e84eb095e036407a877d21aa1c7c3e387d99c8a07446d147c7807a05543f1812d046e1eac0329019084e3d746b18e6d0fb2371238fcdef03763772024c2e10d1e129409b831509a200543f787f122821a5406c80f50f8e01246f7871f1c851fc63718fdd0ab91f1e07487f1007a055409687ab0f8e08dc0329019085a359c7b38e750fb237423e3c7c700051fc60df8d748fdf04dc17081ad0fd7435400847e39cee06dc6e9471f846e1c7c6cf8d79085a02c238fc237009a1c7c2168d471d9639043ecc273012a21023e3c1bf0afa373a3c2c5ab006e078c19e471f8b5204b43d590190e3e037c69045a982b2053472042df8b520b7c6b5472f829e05746ec45a9836e06f46eb42e18d1e00448fd87ae842b37740db8d7483b34cdc05d82f8802f39dc0e88dd2802304dc0bd831509a21a3c008869303b2005c0c781a3034a449c37882a31c123a346ac8f3b021221c410e401783b20044349868f002e22547a940178a9e07640088237026e0c5434785a9094a085423382e103321c447628e0f1aba3a4c0aa803d13621e943d587a10f36005c9538f4d05b61b448da8dba8d23165c13889f485c3076434785a9042a152c2a08137062a13441dd81ad002a3b147078d5d1e820554139812d0f561e6c170401780a6005a08ac9f305b628aa001c155025a0454001400f82aa003a10ac0e901ca350a0ecc011026e05ec18a84d10d1e08540ab812d0f561e6c0ec854f031e068c0d291270de20a8c3be85d58d260b646b28f65043a20120ecc1d900221a3c2a785d50efa3ed22eac54b0a9e134410a8157062a04b43d687f103b2004411b85410d1e1eec252871110da0d74150873121324aa477245a9826e05ec0d582ab0de2449a298c0f50d2908560ec80110d2604dc0bd868f0a9e14c40d291270de20854151c0ff054514c634785058efa37ba24cc2c700dd0a8e257869505450bfe21692aa83b3004411b86910a820c5426880e902b607641c383a507420bfc01e812d10da1eb43d387f106ba1cbc2fa878b123a2574a0888b885ff0bfc0ec83a5026e1a3c3be81b51bc10d360da8c2c85ff06640ecc1bb03b10b7e0dc8d6e859b173c7e985d483b3449c37881d7002208dc34982d9026e05ec34781d9035a0aac16681b51c610b36347817b026e449c37881d7035a0aac1dd815b062a22544028e211eca111c3d687f1209a42441ae41d9a24e1b9417f83bb02b603a400882370d26150418a84d10d1e0b3401e812d10da1eac3d687a70fe21ed41ae81db0bc61cc438e872f0bea1f9c80c804d05be07641d5834d0fc61e142af85631076153c40b89c283b3013448e894b03b20ebc34185cf1b021b4473342df8286413404680850a9612bc0c380a31b91001e3cb800701650b360088693026e1a3c16688951bb90b3609b83bb0a9e050c3dd82158efa3882054c2c70785004605483a500221a3c3be8ee70d1e0e943be8199036a3a8a054c011026e0c54268868f077602a47618e0d01d2055409687a70f6a076c10a81bb1cb5085682681431eaa1eec2c08f5081530eec0088541026e0c542688235042a02a416682df10da0d0c75481af1d090b7e16f8dec859b08d409b831509a2152c0cb82cd10da47a41a187ab1d523c646a8879b01d209cc170c0b30126061a166c151009e08d43478dfb1bda38441668d2f068603a4139803b1f7a1e343f7841909321f6470f82e1095e03d46b942cd846a37ec6f6834310b902a610a8011224e1bc409b817b062a134434780a9035a153c155877d05990d063d38098859b08d416c88051e3e3edc02880e902b6) (ReplayFast.packedGroup 6 0x17341f646259d8a352c7708da302ae123c096409381262ff416940999aba35946b18d690472026205aced51dce3b146a58ed91dc208e4009c1570025024e0aa812d0f561e6c0c38093016a173624a800e891f1e943d587a10f36123c8da45c38d1e16d49a685ff0d1e153c3be8199026e16e4347854f0efa0664275831509a21734084812b0f561e6c30885c28b9b3a0c2e681550ea118462e681b11b9a371403f8d268b9b3a7c69f8d930d9a3a622e3c15b0b8b08e421380128b87352c3bf87071dc116d634782f509d6153c09b8079010e092c2cf8243043a066496a86eb0dde0c3433280150b6a0ad405385b101a116e66f78d75036237822dad04d0a2d16a67df9301078510862d48f8908423e022d4c42b083a3e0a2d0d1e9025a0564728459f8486092419a448f891e4b7a063c5b9018d15b62b680e301d6354a2b6cd4101ce3ad2064c0c91b2a036c6a040e18ada03842cf445788ae3672070c0e701c234822cfcd4501b636722b6c0e301d6037469245178a2e15b40db81af1b2515b671981b11b15145e7418da303863912282cebb1b6206dc729445785ee3b3a1e2c065078a39147738ee11d8a0534083823908561e421e2c065007a055409689b30fc61eac11c901908560b4e6e681b71ce10b268d9887d1b5d0a862f1942084cb214c2f58a02843b090c124829c83ef04dc2829126820736540e88e368193038c06e8d2281731a74308869a815b36c475d81b11d1100466a58def10823912001c011019209343478fb100060054877855c80070044064824d224a0044064824d05b204dc0bd868f015a07dc22091ed105605cc00186e5061a0c941858327043613ac29d85b51c9e189c25290e70be2189405c8103014606b2001c1f701920054008813709d6000a0fbc0ad0022032412680150a9e04dc347854b22820f7c21d806d1f2e4cac0fb830906ce01dc2f988290b8907de19e838707420872056c0110192093496781f6800705cc220853b0d1e47b42ca882b062a13449348d03189232540aa812d0f56202400180ad1a16103c252851683ef0044064824d026e1a3c8a0845708763e5c99586870b3e07dc37583250ea6170c7fa41f7a282004434780c908764cac1f7859f049a3e5c03682d9026e0cf41e293a1072e06ac0cc91a7049a09948a0843b08ae04dc883812103ed099603b836683ef093421d91070d0e00dc1328043078e0b4c16780a70b8e0b242e6856c819316a427180c90d1e00542a783a103ee0e1c00885a90882150409b817b09d60a841e283c30dca40b43b586050c4e49c21e2c17b0eea3ecc30642a1862a134415042a985b628ca150c68f211a27fc1e282a90b423d1c70b86f7046a4c7443641f781920e842a080150a9e07dc372854b055e17120fbc0c9002216a42208541002a04dc0bd868f053a1dd4036860d1f66152c0cc82a103ed17162d082a1a2220a8454a8557152516868888b4713f62b0c4118a9c83ef11043ba860d0d0e05ec7d9829d0c1e07f42d086cb05b20c5426886ff24d21bcc29d85c70b8a01dc0b381f7024200dc1ee844b05c51bfe62486ff19c51d4e3a986050f723e5a3a9c6870ea5170e37286eb0c1e18341f786870b86027c2d54751a55a1e6237fc2350429170e34393c081931a3c00885a9026e0cd412384410a82005430680c9105204dc008868f066a091c2d484410c1e29c406481150aca27fa064c137066a1a3c00882470b521104306801521de0322078ce9f1dc206bc73840c985b216a40088441026e0cd412391270dca1a3c3068687278201b430785a114e20c2c1dd85410b861bfc0d6817123ee07741e380f101920b4c2d585b30c7e0f7237fc5a90022110409b8335048e449c372868f0c1a1a1c2a5860f0b421bbc375854102f6257a2e1c6e50d0e4f0418586ef0dd60eec16c91c30d8e027c16a85ab0b660f7431f86fe8b5300542a085a90aba1b8c15745a9826e004400a854f0a82152c347914108ae01b419a83a10b520a7437282ae8b531a3c2d4806d066a0e1c14e83df043a1d4434686870b863f2c171475180da0a74375843b0ea21d4c30686050f7301e41f785aa8ea71b9421d93c10b560f4c1f790eb0bad1d4616c826503ee0b2437fc3c705a517562e082f88b53167c332435d82aa16a210ec68f022a42343238753113620641ae89e9043a27c21aec68f05b61bfc514821d892a4bca10ac15724160d720fbc265212a0b4206fc495091e2ba2024c60d1b7a0242008c2d9026e0c542688011009207dc00a880501be08543498e211aca0424072812b0f561e6c2ea92a506563ac210ac3151ad2389c072810902561eac3cd92a5043a09c4784832b1ed1037e0d180de83ef063c06fc049002a037c7db82d9036a201206fc049002a3edc074821500220b6409b831509a2065c3a88693046e38846b28155025a1eac3e187b906563c1475881f7001a037a3dcc1371c4205546b2823701d20c547b284eb04e63de400684270b4d1d4618a8d690332389c7db8155025a1eac3cd80e90f723e2424a87511ed11ee67db87b90d26000c71047b99f6e000c7134785836e38c238fc1e91f560cf2282c24506790b863968faa842b012400882d9026e0c5426882e10a0a00547db821506560664402871f0d2608dc7108d651ce23e1c2169204842b3edc10a8693046e38847c3842d0f09))) (q (q (ReplayFast.packedGroup 6 0x4605880e1002a01fc12480130a9604dc0bd84d10d1e093419581ad003e13e437486e30dda12f42ae809905ea0bec135820300ea04ac34188330022005c2b3803e81333ffc345833317064d22019c0990159007e347801f141e4db403f401f80fe09248d580b1026e01fc12680150026152c26883150532007c1ef8001065606b4124868f26920d9c101808d07e64a74017803317060afc8c68186849b031c03f81370d1e0cf41d09348803f31246058c291a2a123c00f40c7816201fc009854b026e1a3c378830d064a0c248a081ad018e087621d824926920d9c30780770be5085621d860e818f0924347934906ce0c4c04680c6816301fc12480130a9604dc0bd868f0bfe3f8406d80bb0de2450415587530de21b9434782490bfe3f8418980b106ce0edc04681650a324a7498582e282571bb414281fb0ba9036e0d591eb0679031e1f9802f030d02c637787450bfe3f8418980bb04fa0a24345864107aa4a7403d85aa80ff1a3c0bd813700fe069489386f10546004c8a086e5066a167c07e81a30a96153c18a84d1127a0bec538828505320edc3be806d21e6108438f8215021e02c406d8d311c4a38846ba8e0f1c36389c6fe803b02be031a087c6ef0dd6015415a85b10bf1036e06d8065016202b206dc15702b23d5a058c0b1021e359424d8b288163039c06d8dcc815b00f4947407f802604dc0bd868f00fe20748fc84f9011e1bc43ac935c80ff1a3c09b80ad00260c54268801500fe167c8938335035a1bc48a0806d0162020410e8065025638947078d311c4e02d401d81b2843b1bbc375805501e64d3405182fb050a16ac1ea82b48257134418a813700261a3c056801500fe449c3789141066a01b40588155007a0204032812b1f0e3d4c7c481b384720bfa095c015002601942688315026e1a3c056807f224e1b943789141066a01b40588155025a1eac3cd803d01020eec2cf812b203206cc53883b7059a085638f80991e4608ac7ac41b389a20c54040868f00da181c0a183c481633b946f78ec51dce08e4398821480ff004c00a868f026e02b42a0831509a20e840cc82f50c0e09349a68bcf057a0894125821d061a01fc6f78de10366385a03fc07f010202c474f81b31ed502c60aa812d0f4e1eac01e814304ca10a480c80b100a23932132cee30b6a3c8203fc03d1dc23b947558e831dba01fc02884b8849b093474f8ee103623732126c5b900ca038434782f50532181c18a84d1007a18940aa812d0f561e6c30883df09ce00040959019044a0bf4044824d078e0c7a126c31502aa04b43d58065007a40643d3868f0d160934816876b1fee1b94847829d04721f9c7d58f14849b05ec15b824d0286051c1868486849b3a1c11589b2825710a42498dd125be359a086ce7f1b3a070c71f40b58df6177a056c1ab23d60cd203fc0e701d6352a033c68f04ca00fe1508b2880271a3c009843d0f7612bc0438367007d018e6668cc90de500fe009868f087a12bc07a80d900ea021c8fc84a502f604dc27182a30f7613ac001831509a2225401f84010a0a1834965885f199a1cb434286c10b6210fa01fcf391d763ca47988e0700ca08e40aa8041084e4a3a009c01300c600fc1269124807f00fc347854f0efa004c0c781a309d6000c09b831509a2381c6aa8805021204ac3d5879b101201fc79a40638026063c0d181a509d6000c09b803f002a3cac79a8f291e62381c6aa8e89088e039c22d8066807f0d6c009c4d1026e000c34784eb0026446c01f91ed0a9e1df40318e07062a3aec0aa812d0f4e00f405680b51e723cd405bc5b51e1d02d60b9823f06cd02b675d80eb1e6902662fb85ef0bce2f7a031c13700260e842cf92cf007f13ac009911b074204dc347833503fe45dc01f40119b46352c04a8010807f13ac0018137062a134401f80151c0e3aec0aa812d1e723cd47948f3101d61eac11c92dd001e1254499403f80260e8409b833509d609ac2a7831509a21a3c1418711007e018c7bc8f531dc23e247108d6502b6020411c8427001a4a42031c0ad0102018c7078d311c4e171c70c40638102055409687ab0f36018c2e680b680c7055409687a7010202646ae8d690cca018c2f58214815b352c6f780e70169024e02a880a8027004c0b9922f0d1e153c3be809309d6000c09b831509a202b479a8e071d76055409687ab10121e6c6aa807f9e723cc4215845b021a4b12009c0930a9e000c09b868f0efa381c049800309d6004c347854f0efa0a2c09b831509a2170c0aa812d0f561e6c03f9127066a0c2c12382071e6a16542688155025a1eac404868f0efa3554798842308b60fb203fc68f0efa066479a8e891aaa01fc79845c38d1e1df475d428b800602b60cb91c30159004e04984eb0a9e000c09b84d1051615b400985c302aa1c446aa8f391e6a3ca42e28f308b87380c7028d2d1bfe171c70040138ada3ad47598ed51d5a378c75c80131a810a2e04984eb000604dc0d5819723860a2c00a8805036236c2145ceb51d663ab46f18eaf1d7239e46ca8157088e0a2c3d545b588561f9a049c68f012616d48d382fc81271a3c2da85ff026e170c0d682fd01b24d3417a829909d6152c2a7831509a2150489383bb066a0c2c10385950efa024c7098e211a6238643c9879f0bfa2b7a049c625012619960aa812d0f5620246b18d650846) (ReplayFast.packedGroup 6 0x6ec06d45059f8a0e8419f44ed90ca1542032c0650fb11236095854089071bbc24140e781ce1232275cd7f1b310876896821c87ab08f41ea40b582aa02d2270c175109503fe0a680fe89730554397449b848e1382247c43707e10c1637783048877397c33343f788960fda1f9c3970b790bf61bc852285d3080c3e242d58be64dc215ec72d0be1094e6d682531af606e46ca428b913e1594431401f8c6218ec2444017803e005a0f5c63f03d6131a142c84f0b3500ce17e803284cb0bac1748090843b01bc111830b066d061e210820c827f34f40e38d348127024c74181c71c8903c607a90da812706d42b6403394fe2d9a006c53309de44bc01983f321de1a3c049800d0066065c09f83f301e2145a032c1bf0376362a019c13f001a1a3c25c83f321de1a3c0c38197238600cc10e84eb00c9061e1f98186843b0194145860509da44620c3c1970a2d04fe0d1800c80cf10ec721400da25e00341f990ef0d1e019c049d2b30972087415e82f523e6283c04940678a660fcc00680f117c243bc34784b909d647fc033826481e303c48528fa880cf20dc033400d8d1e12e4006407d8ff2222a006d12f030e2f840e483f321de1a3c29982d5079e47fc275848f093600cc85490db01464acc3449013058e4b3c42b800d14d6152c142400d89a211fc006862b0a8a42bc09f807d0c25061e89783f321de1a3c8ff83f317c2141209fc105020e04240c38e32819304fc0644103820606ec9c0456d837638ca29dca391d990b4e2d5833c80cf14ec3f1806705a515063f18ee68a773b9c0338ee08a0b123c3f185050d260b4a267d315099d14e60f3821a8a6b1b6437786ed0a3506c66068c0e827f03a409f410d821a14d40d887848a6b36440d78d8489cf27cc1c78a5881e30af47d44033891e20140d780f100661a4c73b44e380f601dc29d449b8936381a25cc43d0f7614ea24dce270d263882249c68b11750b4e1698ee081bf037c567849115ad123e7db8eba85934844164443f9496294c523814114c110ee0df81bb1b1110ce04e80be88430ce43f6833488231f4c58041218dde1bb4090425b84b6125a200c5ab06710fce00a8532855b0ab457d43ed91a63eea1eac2b705f508cea068550809b013c0264065888214d43064017802e019477582331e4d0f3e04791fc87933b4c641882d185d0f1611e81e8864f18a431c8294864b18a431c8292863f18ac89942ff8c4e509a17ec5eb0bc62d8a17bc70314c1004e3a293a306ea004c2e542cd8c8a1be49278a0684af095c51642a9855227ea164c38104350b0634582d0857f288c16d89ea856b00dc17c83dc85430554304428b8882405201fd2c903ca00fa0e4c2a1051501f60e4807d1efe106c7bb41b7837206dc6e0404d80a60132095c12b165e2cca132c60704c903ce2f58a12812703cc04982e9019e035401780a7055f105459b401780ca005a151c051009e38d2150c0e90ad90a2e2b680ed01ca3512142c02f2731099616a90270a7509361bc86f2843b120421980b0842b270482f89f483b300041468bf7197e331413a8c98839f061c19980a3090901f620e807c839317b42fa85e517bd006e2cb83cf0035048609084be825717ac808410fa52a47a471840db837e35da063cd8505ee399a058c689090a12042258414801b013c006409988de3d22040c1b51c59019611b822f046a007c77c4017803e005a01fc5930de5007e11288af10ad005e11882391ddd004e1eb8410801b014c0288e4a800700fc00f88810026007c00a868f02f604dc032800d00060c542688f371c0e3cd475d80eb002d01fe3718fd0807f134418a8003001a004c347817b026e007c00a8065007e063c0d281a31e6e381c7298f351aaa3a24214803d0b42013c073809709721eac42082250f3609ac13692c3258a12547988b2909c217dc79c4065894a03d434a87f109f100fe00a800d0026000c09b84d11e6e3aec7038e531e6a10a42c081070a022242019c03f1d11007e09b817b0d1e007c019816300ca14e415140658066005400f818f034600340098003026e0c542688f371e6a381c0328db11d123554214815901ce04b424780ad053208940e48f2f235615041e14033802a007c0c7800d000636c474481c31ca5007e01980150d1e007c25284670f7600340098003026e05ec18a84d100fe15748a082ab1e6e3aec7038db10d2a35540ac812d010e1e943d091b5037a0a6479783c92356150203fd0991d7636c40d891811d1100fe75d81af1ca500ce00a800d0006141200fc003001a004c09b831509a200541648f371d763cd470380178b02003a008c1cf1b863b440db8e6a801b01fc8e4807f0492004c2a581370d1e0054008805501e64d3417d83a10be60ae415e9337231a005c0d680a305f2450440e868f049203cc17d82c1057208541db85d307be00049a6933700aa028c17c82bd04d605ec18a84d1003e0c9c00686df17060f5405584c7022e1dbc28a8780801b1bcc64a8c0b1892347c2108081001a0554019401f814601140c34017857201542a5813701b60a240ec810f2281004603f8013026e05ec34780b100222074252911d23f213e41d0807b261e1ba4378833d025606b2008c07f049204dc34780c70022005c17a91f30742457430740178022005403f8013026e05ec347821d09f21b8c2ae8fff055d)) (q (ReplayFast.packedGroup 6 0x8344978edb13020d022d2cbf117de2fac06082a08217092431786390c521adc9a7810a84e3012c138875c8b43040421e85a4806718a431786bb0dde16340ec8033066e09bc7ea80f30b4109ce94382728fdf09bc079c58d0b1e27d48bf80f314211fb622092a283eb47140fa47238c7218a4147800107be1634391477f8dde16342c9877f0415034e10680010b1a336c61b8cdd01a6326a3ecc33d06c11e1602587848d0f1bbc14e86868bfb06d463642738c5218bc35d8639052616342c781d9006617f43188273180d1f3600083df130a1f643e647858dde16342c98ac9067a36aa1a4c785053d002e028800b1956325c619834918c9146e12486e10dda1bbc37386d92356466428d47d98b1a163c5a187d88eff1dfc19c47eb800201040608b7a82174e1c17a808902151f8e64881bf184900ce00083df0b1a163c83187d319da00cc5b247d98b1a163c5a5431b8dde0ce41f4800107be32fc61c8c9d17f6418c18d8cce8fa7000464e859719d908b63e98239045a32aa3e9ccdd045632e23e5c23101591f1e33b91c489db13b42694275864e00042c68cef1a3a302413a8ca68f8b33bc623831d194d1f0e00080410182056c3099053186917f6000858d0bf91ee646987a18a9e3eea2c8c58d14b22cac591902b13e509be137827317e513a62c985910aa213a40d6437780020f7c37086ed0dce16342c986d906ee00fa3cfc00107be042415083c882b705540ad8c36868300046498d13194e311c63d8ce104620d04615479b9926311c1508c7a8e4731f44e090ad13e909c612486b526b907d6000804119d631b43918bfb193a32fc656842504e201440fa472f864e00042c6872e865700041ef86e10dda1b9c2c686d9048a0cac01f4691800216345fd8c9d0d2233b23cbc57d19d51e4e0c085508f23030464080e517e10b8e97582e28f0b000495287ff18e91dfe00083df0c52164c122820487cb00042c683e48edf030464680ed19011dae00080410f162dec3cb8c8d18c24b5c5f84723990a057467543bf994e0efc65d44f18e46413c1178c9a82bf057c2788c8e8eb316342c9899307422b223a9c75b0aa11d4612383368e63300c6878ca104ea339a397cc7d190a2fc413a8c9082bf057c0ae8c828e47413c65e46ab80a2013c627469580f601d4257428385064932198cb290e4e0cc2332c65b24a1148631786290a421ae229fc07b00f21b2a290d0dd0d790d6629f8aec843718b40f3821a85cb08d4172904b06b1097e290866484130bfc146831f1fc60822016c7490d2a1aac3204025805a0094015825f09a9183635f92010d79182692f814282a3183430481511d811c462c78747089a464227cc6d509f112e638e84b88e171bac24e85550b691bee5a38a6306a22a7a343c7cd1ff2065213bc65b0d0d086e13b821a8c7718b4832427784ee088a24ecb290e22296222dc45b093912e638c8aac88571c2c7b041538972054a154c2a916810d762bd8eb682a70d7431d81531ba9108e21187231f0a109c7ba44238852108a05ac0b50df610aa306c15d0c1910ae760815702b637aa211c42308563dea391c425085a3dda38fc9e113b2155c4eb47138e064922312c04b0c491c461a88a948e1b2b0c1a88a888b6b16d4576470b8afa15ec764462584ba198c17f831f0c8116be2d78f3c8b130e742c445218a42189230fc6fd0f95186630f861908bd19167638b1a850b1914142441b80aa016c20d470794a62bfc1a88a8e8dff0b6c512466f976a2dbc3378be28b13273493984c6880f162433984068dd7295c549835116391b8e579899d161d1b7e5498af502822c7212bc257146117ae16d8a2684af095c51942cd8bd60b321eac3d504964e8a366cbc90e262e6a27cc6e309f11b1e5dc8ad0882310445a3437187ae02aa023c301008d0dbe1b783708d3b3d9c2808e648d3717640f692e288fb11f420b469584c620fa08ac115164d1a4e1ce919a8d0f1c2c3ae46678bbe39f40e98e288ccb2dc42938b7c88270254209463b89720d746f5432f82f649ea106c6d90dda41040004187830e0cbc106463182562cc450d8b4086530c94194828c8c4b2dd42928b708c1f1bbc7f2833c895b023404284ac8bef17dc58045678c4a159c30746258ace3b92308c62b0c661aea0dec1bd0e19183e2bd8ee08bbf071c0e68e3c84b71d1c226825b0bbd10ce94e8432876b17ac1da460d82a6057c71c460982b6053c72c46078942128c7e44433876e106a0dec1b9037a361a0d9c15f036510c607d843282a3054472043dd886e10c41ee4539847e14e22ffc62d05a10f965918af707ca2b5a2fec9ed13ea0f944f445f98bf22bcc2938b0e8bf314942908afe8bef27b41c68ab48be31a7c35480fb0d8d17be52b838f13e117b65958abb071629622f2c0f509a5170e34f85c28bbf197480445d58c5618cc35e45d382461f322e6c00107be329c65d8ff9222a201a2e5cb4115360d4452f431b863609c44e8410b8c5e18a408586b68b8f1df450c45c582e6406a2e1c6a90c8116f6220843d0d7516e68e1841b8cfe12221d9c001084e106c684435f87660d7a2daca8d06a229422d0cc9118f206bc62f429f97f22fbc5f58bf3053e2fd22cdc97516591656262940c8b03072c6cd456d8dc21bb437786d90a832d842a8452387ce14d2270cb290e4e2d5206dc4e10e46) (ReplayFast.packedGroup 6 0x1c00a800b04921fc4274403f802e00a400b80010082324c6238d1d181203040aa842704ea473c7f2831504d6479c3f3913f197500a690d82748017001c00a801700020f7c370862f0c6e1bb4377858d050200fc14e940d00161d6c3b49111222a3fe453b855714e5002e0cc86370dda503400382810dde00fc14e800b002a005c00083df0b1e164c1d4830510e608b402e88050ea63ee4268820d00520aac5f84029845a1bbc14e862f0c6e03040ad8063005211fc096870b186d018e060800100821aac2d2901901ce1eac0878c3e80bb00040208c931a3a32ec2e680c102b6109c3df87e6807f002c0038281002a005c0cc851b227e41843fa86e10c5e1dc400087790216324c68e8cbb0b4203042138051050e1e6a00bc00107be1b8431786370dda163c86f8129216e0834940843516521c9c5cf84e10a2611fc80b8b9707fa2dca005c00705020054000826b007e066402e800b100a1a1c8118c931a3a3fe4060815b084e0efa005c007002a0a04025803f0332017431b86ed281a09ac000804107be3ee400b855105da408c268848b053e002c15580c102b61ada02ec129068100fe02580070c6e1bb4a0683a10b8a018a00dcc930afa346a00ac0070dc218dc37686ef0c521b6407c81ab032e2d8400d803f002a1ad43ae91c30aa2083426985b9005206c200ac0070b1a164c8cf81ab00ba234c377833d00021e84003858d0b26467c0d58015032e006c00083df1f72017433b86ef067a01ac26891c511a61bbc19e858d190a327461c8c6d0fa6333c060823111ee0a82035c1970ad9017637786d90dda1b840cb8b610356001c02e82710b42018e106855080bb001c0d5801b0b1a164c8cf80150dde0cf42c7901b02e6470c106928106621f8a01fc58d0b26467c00a86ef067a00fc4698195070a324201fc58d0b26467c377833d2039006e37786d90dda1b840cb8b61000e16342c9919f0356005419e804b20aa04842a8820d00520ecc2e287ca802f1df440340158dde0cf42c6858f21be2f14094820d25021f1411340078002010431c858d0c520c5c00d801505261e443bf872303b21a4413789f5002e109c03580f30b2e1a3c5f98c3105ce05543ea8007137d005e1378001194a310c603919d045e01740aa85a707c6478200ac01b062e018c00083df0dc21bb437786e70b1a163c36c80970672005c119877f007e0cfc135804b011e065c05d8b610aa212fc09084d1041a041401483cf0766166427d80150d1e1f0c6428c2f1906453c18c8a790ab213f200ac3b309a200041ef87af002a1dbc3e183c884670c5c04b86ef00360ce431c8629051e234c33b82238002163452d8fbb0fa6153c8e2409780360c5c03186e10c5e1bb437786290db2065c5b080970efe091402580bb017a1544090820d220e16f43be409780361bbc3ec401b8446025c00d81ab0f220664314862f062e018c3ad877d0d7616342c9850506ee082c654808f010e0c5411984d1041a0f3c25384fb08ce0c941d985990522056c16043258dc21b9c1924291800201041d985990f0602b4406811f1879088e031875b0ef2025c00d81ab0f22066431b86ed281a18a431783170efa1aec00083df0dc21bbc373858d0b1e164c10a829d09e2056c1d4916104461544268820d069a0c94096c00100820ecc2cc878b0f4e477c6d3812c812f006c0d58791033218dc376940d0c5218bc18b80630eb61df435d800107be1b8431c86e70b1a1b6413583a1052200fc19f8889002e023c2a884d1041a0f3c25384fb08ce025c192c0290a45025e1d985990b4a025c160cc610f3e30ba04bc0010082056c3c787830f322034953811f18e5006e0d581990c5218bc18b80630eb61df435d86e106561de4a008361062a0e5c192913f195246ac31c8629052200041ef858d042a1e4437690d324ba0f0c08282c107ce0ecc28193e1227213442d28613185a30cc6218c31187a025c00d4325833206ac314862f062e018c3ad877d0d761b8437686e70a6a0f9c28e8233041a10f486842338dda018c3ad863704650c5e03180010c721bbc2c686290b2601a418b867706920a4c564833d07da1bbc2c9858d0c7218a41498ac9067a0c921a4c6e10dda1bbc2c6858f0b261b640cb8b6106922b24123804b0c161544220820c86930c5c2c680010dde0cf41a483ed8a9e1e141f64349862e1bbc19e86390c520a3c33b806300d20c968e28591190a15fc673431780c601a42c7858d0c0a1a3c00083df0c6e1bb436c940d035606643ac875309a2083422092030d96090418b905f036a416218bc4f10ede00041a4829f0f3a1f6c155815b01ce330c81d8cd6855700046468c2f1906055c07340638c5e1bb431486d91012202c03186b90ffe1dfc19280fb055640f43e640638c521b6437086ed0c721bbc86e8f910672091c1478ca700c633bc18b8ce09017066464981b518f51c7e31c8629052218bc37087691ff23ff438f48098c5e18a435e88078ba6344c2bf8c92900b1ad40d0804b205109c631486d904e11fd61d28360864f00041ef86ef0b1a0cdc19391c50fa6418c56c47cb80020f7c377858d0b1e486c19c88d311ce29645308a6314ba296c3fa89c10bba0e24060815b19ba1f2c62147ff9a3a00041ef86ef0b1a163c88a833d0f8a29f23f8d2cf04191ade5c08348868316342c790df178a)))) (q (q (q (ReplayFast.packedGroup 6 0x203a04ac095031e3a2204ac163110248ac9108f350682067c70392e123563ca40ab8db101ee355404a80d9007a04240d991b50532053c3cc92c50e423cc413581a51e5609b4505849b0f4e3ce430480b6829f067c70392e123563ca40ab814e8367067c70392e123563ca40ab87a3029f1ea40d9814e868311b46d8431d8f6e0d5c3f441b3a772111c18e8f290cf23bc20a7c1a51e55030e06181bb1ca5030e1a081b51d12064c08b90d31e523cdc2be814f069a066479580c3032e3552061ce07007a3cdc6658cc701c6076c00787b50186134433a87a71de2282c00481b3238e3ce21a6ce071e520c640cc8f2a86933b6c448434182ce06d48398e88829f053c0aa8e5323de381a198c65d0001026604c8db508d236da04cc46d01310cbe2808f4a865715fc2be8f4e86230c440bc90ca864f14b433241b18cb606c2141c65b0ee650aa07cc0f905050c9608d904c85c712b40a3423d847a0b8a18dc4890a6211fa18bc74904ba042c1bc888f00de0dc42eb4305873a198c12e817b0612456c99a86d3024607ec447429d87963e520d4c1a905390bf62a78f8e839f04740e742e78a9e13842a68ad30aa62b5213ad10304ea035a171c06f0e650b7637b926285972ae41c689f084df3b140dd8e5c80bb09bc049403380ba00ca160c25d0736432c0cb942285770e2c52b42b182f64ce2156c2ad16750aae32e810e854f131c451803683d31b7443782ed0d021974367801720de0cfc76b856903d10a960ce907d206109c61388b18854300a41c9429f8dbe2ae2148c40f21ee4124240862b010a0482143c39707e90a0638e8620804305dc380830307161d3c01088930c46458a13ac0a7021509ce55886c715b909c65498213145109be86d806484c3426c165821a804b03d4854400180020092016c0010059096e000825a830f00040c3424d80020cba119c0010b8508b600085f080fb000403e4227800211aa111c0010b51086e00087f8842b00043ef420d80020aea105c0010d31020e000808283eb000424341d98002257a0eac0010fed073600084d48383000413041b1800221220d5c0010b8106760009326832b00041f5409f8002027a0b0c00121250476000811c82bf000496c415b80021a8a096c0010d81046e000811a82270004089412980021392091c00105f90486000888a821f00047e1410b80021902082c0010de503ce1ac8a8c81a305240a3802b010a0342073c0010e8a1d9412640d38d021192060c3ef040d00be017803508a2125a059c3bd24d5028632e825d0015025e8fd90c880d702cc99b40699c7606fc0dd8d8680c717ac4f740338066199c0dd8e2e80bb0704333405980b207340e081d51b19016602c85811cf901660da81bf1b1d012e04383d480833e940b0403f8562086a019c1b50bbd00a632e848280371c5c25c401781424e1200ac17b07e5002e3a486c8800f1c143e4400180020a9c000853f00b6016402b86e10dda16342c78d6109c60a944cd8991132a265c2ee8b91229d00062c686290b1e1b64003800b034e06a40cf801500961d742a78fe5178a1cbc402804b000216341f2857f0e61005637786d90dda1b84003819316c2067c0058017033a068409486e10c5e1da400d80150492181c171401b8036174a00bc6ef0db21bb4370800703262d840cf81a9034e00a42a8813707d100564d6801b1651002e003819f0016012c00386e10dda16342c980170a9e15340d381a9032600cc0ce803f09ee0054105812f09b20f9c2898780807f00041ef86290b26010401f8205011e1db2020c0010b1a2ca43938123174213845028981173a33146488d1705ba0f840ae87ea80671e4400083df0c5e163431485930d7623fc1398033040a3f1411291392502057c410876a807f00041ef858d042a07643cb87ef1721005e00580070c521b643f6854f03521d7403492810ae5002e003819f002e001c00586390c5206a41498029033a1bbc36c86ed0dc2064c5b0858d0b26005410591cd0aa1005631c86290526163439181d90d2209bc4fa801513e5005e00586390c52001c0d48293005201a400b40298dde1b6437686e1000e064c5b081a90cee15442778137250216142fe8c84802f002c31c8629000e06a414985930b1a2b242c786050cee064c31786ef0a421af419b918b033a07d200ac001172215f488b400b834e001e003800b002a068c2a681a5031e012c7f2803f11a618a436c875d0b1e16345e2860f1fbe0d6c0b1938f01a60484021870a802b002c0038015002e069433b803f24360174014403fa3f6135a00bc00b000e00041ef86e10dda1bbc36c90df14ca063c2a0400b800e1bbc2c6858f0016005c02581a3007e1dfc0ec833d0d2209bc4fa854f06c2234c4ef89dd13b2274445389d4807f002c00b804b00021bbc2c6859315921e1419e87b8802f002c31c86ef0b1a18a400a8293002e1dfc0ec833d0f8e1a4200bc00b0c7218a400a8293000e1bbc2c6859315920cf400b806924da1f1c18d401780161bbc31c8629002a0a4c2c9858d15920cf42c78605000e1b8437686d90a42063c5b0871e802b068c003400b834a001e0038015002e002c01f804b1fca183c02088d30cee3f9411140418096183c7f2858d0b1e09c42e2820d25020cc45b58226807f00540058007002e19dc01f8041243601760d083268083) (ReplayFast.packedGroup 6 0xb43478743018e096416a882503b2039c10c82b7058e45ac05d81a301fa0dd41eb8341007e089c06d40fd8d1e4b4487584412756412402080da81cf1a0c39493a30bae10d45cc9313051d031e3418729074e198c025802d0d1e153c3a180c701ce4e8c2eb8435258e446c995931327b1039e0738337066a08f437881a70651039e9848539051d031e025802d0d1e1a0c39482e88097198c10f82ef018e1a0c087872906221534016868f0a9e0e9c3a1883921de1dc43ab804b0c4a3fbc05d819700de484410582bd0759012e341872904ba0c440258a0f017a03f409c8295035a01bc18b80e72006133a063c21f05de0e9c12e8311005a1a3c33180c7265e0a540d181970702283c958814301b5031e10f82ef074e0d842a7857304ba1534016868f0e86031c7b68383031e065c31291f3141e47e429e81cf019f156437540c7843e0bbc7d5825d06220e9c33187430dba1b94378830f0eba033c0eb80e7032e1894063868b073a42ac16b40c7843e0e9c3a181970c4a063c331875d05de039c2a7802d0d1e4d7c2b9831123e6283c98291f902862f4c1738495018d075e331854f074e0bbc016868f043e4d7c3ae857306221d0c1c0869303aa1d9c17381491fc6082c24a8445094a19b413a845f108e04340eb85830ac6097a067c2ef043e0e9c188874303ca021c045824325c2050c31280bb032e0e0406780da85df44442a782a58aca15ca10fc54f0ae6087c2a6836c843f15342a78573005a0bbc19383590cc6153c01682ef064e09cc2b9849527be15343a082a514ae2c5c58283030e121c6c259840d0c32087a193c2730c9215cc24a83a30a9a0c9c2ac86de864f2afc55c84b70e7e12d42aa8ab3149645e400e85d906c22a243868cd906950bbe2a68b1d054b153c150c5590ae50a762528f52805b00b417e41e9984248820e7c32b1d8215ec75f402d864e1d7c1df83a70cc600b412c886f039e0f240f48197001507a62a683a705da1a0445d91f104b207a416041cf874e21bc1768681117647c412c86630e860f1c80682a522d23b5c7d581e30d761b3c5eb871101ee1b0c0e7811b034600ca016c3d5064e1d7c1e583bf074e198c3a183cf0a9a09741e48393053a0a8493986dd02fa065c312829505e21ac435082ef005a4e1496443cf864e153c1e743d5864e1d7c1e5854f107a0f3e2a68571053d0c9e1df83a7064e44421e4c25d22b60c241e582ed05810efe8c78afd168221a45a083a70cc60efc0ba86932422460c3bd87670416155457543bf95fa0f241df918287931dec1828a9b0e3a172c56d87cf218e4de21dfcafd0aae12dc2a783a70e861b4c7d3883d031e065c33783c10c4a0d8450791f30b9647e429e88128767058c910407d81ea01f21b6c55915e90b5612c82d485c31a04184817b04c61d2432e82ab05da21bc99790fb00f60244367810505c20b4200ec40f00390d3631a862d01ea0482183c30706d9087e413888d043d00fe01f834c800300fc0004305807e0c1207bc03f01ed0a9e01f82a6854300fc15040a1807e0282017c03f005d083e01f820e873b00fc2c44265807e09920f5c03f03d50e6601f840085a700fc16942b5807e0ad2005c03f0015082e01f820a805300fc0144183807e060a1c6c03f0a5d0e1601f865486f300fc30d4377807e18021b2c03f0be5073601f81cc838300fc0e04297807e0a5a1aec03f0ba1005601f801485ab00fc16a435b807e16c21a0c03f0b550be601f85a2858700fc2ce4255807e15da120c03f0a55061601f8528824700fc09140cb807e0612048c03f07b5020601f84d680f700fc2634079807e0be201bc03f006d01de01f809080eb44e4967405b8afe3cca02bc3411d69015633e810a807f00fc4a2805b0a9a155c4a0403f807e01d402d875f0ef201dc02a80572442145a03ac079007e01d403d8545094e106c34a405b92ce00fc03a805b00aa01ec2538bb300f325042ac89448093157c2b9403f807e01dc03a805500ae0774032403f80aa016c2408937007e01242b1899f1cbe15d44c840498aaa251201fc779007e015402d848100ee01d403c807b128a24dc4b38dbd0ee601244a6895712a2178c2488f7f08de372a01fc54f00aa016c24089370ac215ca00fd3830376020200ed1790882400c120872d0d0a4f0401f825502ce024400e848101960d9200ec03f04aa059c8bc80310e5a1a149e084412006090404884a3003a45dc00f870f01b100fe8bc84bd0062142426486e920061cb434293c1010a05c401f847f090218ac2638219024100fe25e86e90db645e480187d10f761abc353803f0aa21d740cc80da807f0584161803e86b32ae42a98ab686af3cec2bf8ebc85fb0bf4594431b9f360c6a1a8ca9d15162a3c9ef8a96868315fc1ae42fb8ce60d02025c04b05f50d360bd85ab02090d0639282130b7d096e52a8a9106a22c3a0d4c1a9066d000632e87470002096a192c3250a961042192c32507160d042a58ab486830c941c58ac3064a0e2c34b9135096e2264421861f15110c961548a570a9610fa154c5590bd906de74581c71ca9031e22b81b7018d09b676281b51d2506ce184839906fd027e5998a5b06a22a5a021c09f0085053e154809481ef1d0c32d81cc81b30c94286912e8187068c18f409581863aec04a80d91ca6071c74440d98186063c75d40b7a3ba)) (q (ReplayFast.packedGroup 6 0x2e497a92c7079a1e0c23390451ebd014e00c8f6700fa15ec7b2907d0afa3b34002869d1cca031c233847908f63d7c28a80b7080a0ffc08f85b7079a3d7418d8917038e19640298e94816f0014732800f1c26041c0a680b6818f001473292e9013502e621b8225021205bc03b407d80323d9c06e8f5f001e384c06c807d000a39940718ecd035e3a5429d81b91eb607c404a80b9096e031a071c12b01ba3d7c00c8f67001e384c06c807d27f2001473284b7018e070c08482791b7d037606c800f003204bc03ec0191ece0014732800f1c26041c0a68cf11122049c2148425085a107c08987a51eca3d747b48f5f08ee1ec409880ff01fa3c6c1a283431eb63d0403e820f0a75036600c80050d3902e6114822f1e36126477f409b838e3a5200cc0051cca006495d805f800a4fba029c0051cca33c497486ad08f6086c0e98f5a803306ec766400f833e3b340c98e95000a06bc732400580a63b340da8e95000a14da004c0ef1d9900160298ecd01da3d9c2be8edb00a63b3404d80531d9a03b47b3857d02ba13ec0048f5d000a3d7c06c8d5f01c6116c02f8f64801300147af83d3085e14440298ecd01da3d9c0ae857d09f633c41db83f10e1e046c05c8f650852006441887a70852014c76680eb09a215f427a8e13242a0024869800e817300147af805f80a63b3436881bf1b7d00160298ecd01da3d9c2be8b2901723d9427d80ed1ece107c06c80531d9a05742be8019105e20341ff83cd023e3d74202883501ce001407480e301ba3cac6af805f1b7d039e11285e90212039c7b48095234608bc77f40b989f603640768f67083e014c766815d0afa0064417880d080a16dc08f8f5d106a204407580b9093e08942f3868f1f2e3da2077c0e30272357a076c0531d9a06d45fe8e9481b303640298ecd036a14dc74a40d988ce014c76680d91ece15f49fd81b50af23a5485e90a716590366233850b1ebe11a42378f650bca36fa029c19f00a60ecc8ca812b1ece384c27d8f65085215ec077407188f23d7a029d223225e142c7af8f6508d21074029850d09f6058c678904d01b247bc08c817b1c2600f4919809501da04a47ae811f102a0a6c7a0810f02ae01c2094c439025214f2087cf41045608d411c82311e363cac7b4810f1dfd04be26892c727f104267a082310211003e766803d02ba2dec7a08ecd02ba076c18e800e821304bc77f40ef82120d2204dc1b5032e3a5202fd1c304d6026c0778cf110b209f41448eff02c24a0c279829905da0ae47b484a900be3c6c7ae8f5f03be07cc3de8216827333c407580e901ba3d947958dbf238609f4144815e825f3d04678822b046a08e478d8f2b041a3da2095c18f1d29044e20f84251ebe0f4c7ae410f83c60c846788fcf1eb61b0c08e811b1d2a0714732410d82b200f421491b8818300d406040fd87a604c423b92d10b92079c83d810a81cf10dc080910681bf0b7c6f340c7829a00f4027841f227502f63349230817303ac234800481031bfc4f6407b80f62aec2a68559157101ee5628abb00f6156455c8a89158644d444c884301021cac3a594010e8a152c55a85270ac6187c5598a4b038202bc32c84628103020455b407b8e961df403d40af898a05fc01f40818abe2aea03dc081012e157c03d40978a9615ca040c0810ad601ea040c07b0abe2b2a03dd0a7156d01d634187450e5a103c00e90490f760a42025c495074500b60258663005a1a3c03a877b285501d602583a700ea1b9403d81ff245a0cf40d3873880f7012c33183a7018e01d404b93370a9e15cc016872b05ce1254299942b0ec61d94372868f0562080c30280af04b222ec16782d726de0bac23e807b067247ec257808080f704cc097826500f6129422140af874e012c03a86e50cc61caca158765015e0ce40c9819f24ee00ca057c6630096153c1d3857300ea0c14016868f0dca0ac41018351018e181439582e7092a025c8d391fb095e02e203ac0c700960e9c3318075012f08747d58259051e3b5c1e282b0810318c42fc8f8480eb0e9c016868f0096031c03a8081094a025c2a7857302f6153418280af27360c7c0ff80bd25120ccc06f92331fbe44ac04693f70ac6097c73781c71d35037e34784a5035a47bc08640bd8c661dc2057c6630096153c1d38573060a00b434780c700ea02bc24983510c0a02042528097017303f412b8213055902be0bd831304064d4c125828c81031a243b8874300960e9c99b80750102273418283c2810305ec9cd831f00f60eec08e8080812f153c0258573060a025c01640758096153c2b98305005a01d404bc49504e501d60258075040609fc0d3819703464cdc1d380c7005a1a3c302804b0cc60c54135874b0e8604ac05784a5012e1a2408540af9c3e3b7c7b18e9d02aa117204bc17b0d1e1d0c252816100f6046c03340758096069c05d80bd015e031c2a783a70ae600b4347833d05a60cd437891fb00ea025c18980df05b2167c7f091070d1622ec22283d70a320b9c324849508c2206c43a86310171037e02583a7034e153c19a8075005a1a3c063809723f61ebc18980bb0e86044c0d193370ae60c54135874b25fe10ac08782a701be039a087c74b05ce1254073c0fd01ce04ac78140fd82563c72073d1a10f821ff2040c32d23f602040d640c790061a0c394866300960e9c0bd854d060a) (ReplayFast.packedGroup 6 0x18658b8b1d0bb22d3c2ee8b1b163201cc430806120b604041aa4091805a27c2047c02d13dd021e2f180bc810731a490c82190b6501c642187dd14ea4d9c02f406d81e62b8a031c063012901a618186fd10f5019e185933703f60cdc11f82b080a7000c52b4043872e0624021404d80e23d2c27f8e56808b072c0da8d9680870c245514041837634ca01ec68d0085009e12a90ca804b15fc2bd8dea8037004400d863b1f9a115401e80450022006c0208309026a0cf40458027011a1afc306849b21de009201ec011003618ec18483830d7e01340c9803c804f0c24008863b07061afc2ea86610cba4d1c5d682ff21f619ec8aa809d0c16009c21a82b4809b023c043877500ee0e343a8404580360c24008863b07061afc0c983390eea4b3a020c01100360c2431d8383030245ec2a8401b803645ec074819306b9006e184833d00360e0c13180f90359006e1848339018e006c8809343271e0d9a012c5670ae615748a0401b86120ce486a81f100c9004600d801106120dfc0c087808037006c0c08024807b0d9c19c401b82f619940748309003619f40bd866501ca0ce48fd803d0cc20aac94e80dc807b006c184833923f6469c7b6802501e20044394867d01ca129c441830906720cf4122817b0cca05e42a880dd086603040fe8036804b0044020802506123db41c1803d01b500961848aa30266488200dc0110e9205ec1848105004a039402282c305f2010433e801b1eda03c4807843102f6041426084d1062a1ad43578233015611cc0fb8137224e013489280c902a60364033810300d208dc21680ac804b1d240bd8309020a0094022c4cb201e0d740c186a90a8e0152012c17b0cca1542008c30902f6004433282150112154200dc30902f60aac04881fb154e4cda008c045004a3f343a48011033a0f2a008c01b008a0c24012838300221ad4998942303fe03ec0c8807723f60ce2022c309004a0e0c00880e50e9201142518053046615141b890730a290116022805380a6006e0728309004a0e0c00890730e92006c934907b0a29006e8bd83090035014e3a4802502b60c241c18fcd0022039422a83cb20e6042c051805301c6037c15840458e920094184838300221a7c35481ab04661abc3bc806d094201dc071804503d607e407b406d8a8a129c0559385011e064c01a82050679009613183cb0022450c1338269030a18fc012818102f200dc1ee807709460a2a012c26904ce0c248a18045006e021c047801103ee064c012833c808b044402282450671009603b84a704020fe41fb4011804a098c036803d010603ac0b781650021020e885802581ce0c241c1806d011603943a482b101be04cc01286810672059405182d101061452051c0a323761452012c681200631a401286b305a1037e18483831f9a05ec3a482b703c63eac5de872d040e0474170406d98420c24075816b067a05940b786a90d5e1ad434f814b01ca0c543a4836b22f21de47d5874b0a9e12ec160864f045a06b4076826306f600f412980ef00da037c55e81071c9236042098d3681df03bc036c1bd096e01b2077c0df157a04943d68801072103b63a48fcd02c24432075c13307e903a609b855081cb0c24072833902e60c2419c833d048a0d9a073c3cb1f9903960b6843d026e14f2071c23f04760cda063c2490de9027e1219198811312f40fa406d943a2d22029c6270bfd00660d1801880371e4c1c1401980ba097400c86e506fa0e0c00d83ab0e2a0a4c32194230eaa0dac02991111fce15c40c08b1d076a2c5a029cb451276078200dc28d0eaa097400c86e50706508c029801b0112091c0369177018d022600d805d04ba508c0298089051a1d5419f80190dca0e0c38a81ed05fe09ac0c0809f0c6245243c0409f8eee3d6407180e48037097400c86e522890066044805d051a07b412e942300a60bfc3aa801900360cfc26f86050eee3d6437d8389013d006e99a81930035006612e942305fe1d5414687490bb2039c26f85cf067e078c0bd9335032a04741ec801881cf0974a1187550c61006e12e94230eaa0a3417f808907ea0cfc26f860500ba07b4029826b01ce03a4530801b01cb298442b8777012a3d646b48f231c4e444437d809f0b960394028815723ce19ac37b8285021a0b32074c77701c63d62073c28d0eaa0bfc12e942301120fd419f84df0c61038e00283191c4d037627c8550818f13e43c9408984ba1ce402e942300a61ddc1b092cf224a0d9c3dd85670ae6000c593405d84ba038c3728383031e097407182ff018e1b941c1872b0a6e1d9441c8089234e0172044c25d01c61b941c1808903260fd2044c0e304ba1b941c1872b0a6e1ca441c9423063e1d5406e90db0112021c01a820881c70bfc12e942300a62d5a044d0db217a03c404482ae81bb1814318806681b335b40df81bb1ad5031e9fe911281734b3c19a40558e8a015205bc65d052902be549813d1609026e06a867f024101f63a380ae80c7018c586407182760cba02fc6fd0289010e0d5804280a71d24312403d8c7a0d3200ec01d24ad00660be8036801f1b742fd400988f6086c1a68160800b003c004818f000a026c732400f80be01f400c8f670af63d940078419083e01c497a400f80323d9c03e857b1eca03d42be8ecd000a1a74732800f1c26053401e804f00a613449fc8437091e))) (q (q (ReplayFast.packedGroup 6 0x219208ac6eb0ab21272072c0e5022a001c9f94115813a1272072c0e50dae4442072d11117521c1a006c68f0019005e00b80e48037006c07240ff81fe0392039c07301c9034e06980e480ab015407240b7816e039204dc09b01c9044e15580e480030004072411185820392050c0a101c9043e19880e4820b1844072410384660392075c5bd01c9002e00580e481d31e5407240298052039206fd42501c9035e52080e481ab067407240c5a0b6039205dd00f01c902be34780de812b1ac407240938d5e0392042c6a901c901e635280e480cb19f407240638cba039202fc65901c9017635a80e480571aec07240278dee0bda006c02b004e003451485591455009e015818100ba009c17a405d801a00ac515805d0302157c51380df19d10176015805d00be040a02ec05107360c4412e805d00f2065c05d81a725620b0c1c1921101b61b747d2844f006e413489b405f8c8a156408a402b81be404a00ac1a506b9003606f805f018a0054015829901ca0034008876900c601e404982e30acd00661cd801880c714dc85e8065174e02ba02fc0c500c600ac1b0849d022209bc29b826c802b018c072802b001a0a6402f80eb012a0b6c08a8867002a0d8493389e280c700ac14c8085018a039403180eb012a04542ad82be818b00447ee4085861200ac0728299072a198499a80670a6e2cf404291fb234e4cac7d690db27461232042c39524b203a41fa402b80560604674402ba1320a64008802b02f60654184839709924d0412083b100860192015c29921320d84087849d02222ba40628dbb01aa035c85e80850056050c08241118532464c6dd80c515d1043e1b0909901ca156457386eb09220a72086c5630b6903d607b80f480d70e84035410b8d121212075c01101d503960858b0d164e15942b18b4501ca2baa085c55f164d00860bb802107160c0c30b861506e61fec9b04079873601e2012c0251c3a15f46f4404ba37a012a055c56f015504260429072820f14dc2388ba4820b3a4c76281af1cb9040e06f8094802b037c0318525002904060c0839706b9005e3a4819d10de0bb40cb81a70582028400b800e81ff0bc44d44079974e0062035c1370982130c035807881fb060402840f581ea295a07dc7d72139017e347805e80ff01fc5d240f980224582057c18b031a0bfa048c4e700c1004604885730022152c81f40918abe004202fc0df0029006e1cb801a802300443958b0680231ca439587150dca1b540488a9116162c3c37b80af13de00445138f6d070e42cc44c87dd10860e5c12d8a550ce24edc39a805f16121a6c586401181221cac05789ef161e1bdc3948b0b15221b5414c806300220e1c859889b1132216c9948b090cb201c41cb8a5480231cac05780910532018c4f786e501f20014008838f0c5a29541c18043003503e63958a910e522c2c1098299015e27bc04886e50eca0df41e883b91e2e0e3c2ac8a5522b22c12008c67d13de00141c78a550022006c5a986bc815f02443958b0f0e522c2c54886e504ba03e4513821308922c3433e865d05560e6c88983830a6e1d941108e4d0ab2158c26e80ae81f31b941e0917c81231cac016406381be018a003c007012103a600380e881ef001c19240f5800e0aa2079c0070df503c600384ec81df001c36640ed800e4712075c0070b8d039e00381a081cb001c5a640e3800e2f2a06fc0070ef903760038ade81b3001c5bf40c9800e2aa2063c00714f503060038bdc815b001c52240ab800e2bba047c007075101460038550809f014402782a3036a38aa020c13f036a0102039c16903363f7ca114061800e2caa02dc007163d012e0038b4680731d1406d80590eca093201ac0070bed00b60038b10802b0bd40a74007802a00d41778007005a48f44fc401580c2005400380aa802b000c1508014806b001c056808e802b01cc003c97f00b6001c268854d053d001e056805b1db60304268854d160a2b5458e8657096e031c590856115ce001c3968b190096229c58d8b1703660e94008865b0e8605e40be8193052e0a1c01a844b0812469c0e681b106d1001e2a68ad506120e940bd84d1032a005412084b1162e064c00381ed0071031e2a68ad509a20a0c395918f002a4f7c58b40c18a9a018452b406385ea018a02dc5591db5005632f801480af015c2be805a815b157c17e400980120982055c02d139d02469ea8778810f180c0c08254810305ec8808123266901ce016807280eb156458e40618a9a018458e80610ab22ca2030c2fd0a9a0244055854f018202440558061005a153c04080bd062a1a3c37e80750c9e02b432585590dd6021c58c40bd8ab216ea040c0ab012201842a7802d0e56020405e91611d8e155415f4081815602442a7802d0102030691380bd8ab20a7a040c0ab00c21a3c04880811d8e01d425a873f015a0b6c50b884d145d02b64f189f7108a272a055c55f0a9a028e2ac8b04813b157c12d40618a9e15648c78091062a1dcc2a680611f4e0e7c14f40878e32021a048c565154101ce2a689f080c3024458e806116422c5c2c386eb152619c458c8073013a176440f409d960a45e4145407386021c5c58a873d0dfa149430f888710f212cc4504061962e07bc1358b1d0dd62a4c180871d06762c6c03985dd00c21ca458c40738ee607bc32883630d8a0e1c25b827715e9) (ReplayFast.packedGroup 6 0x862b58559160d007e00d9111003e0084008857115ea014c4f88f9f11263e340598a92803f007c0088506803f001c008801b0046007c00d80070046155c52c8a950b361c4a011c0210022000c2a1402189a2005e02880118042008c008800d03022cb457888650abe2c4a008c0210a96005c581801b165a2e2c44e87871132210c44d885110321c0400c8495158e008c578896512c225e4323873b16920e8c25b8323167e160c3e88459162614cc00884b301e61c6c3d98d19047217d403481550f19005e011854b00da02bc2b99099002d009611b91728047152c2b185728043152c152401b80421d7c00d402180c215942c5401b801a006a00fc0cf14ad006e2c58061003e006c2a5855f01dd007e02d801b0ad600b200dc0af2825006606e801f0046152c545801b1562293c00c8ad100422b5456b87030c8e0ebc2af90ed15a605d42628ba50ac62b3a011c0190006006c139401980322b84000801f8bc22b5200dcad70ab200645708ad5001a000200cc56515ad004e076800d0122000400980158ab2016a009c0ed001a024400085590bdd00462c58b1315c2100c5a4400b810a3a5a004c10f00d500161c580f48003019400880050036152c2b980130e8a000421d940b00920d843158015039e0024022400180ca0044002801b0e8a002c80f810701b60004042800880030044002800b020e036c80f844d00ca006c0178745166e00041b091fb0202105411180a900f24e8a000c54b0022002c2268b37258e001408380db0002470c020803b203e2e9437886db00ca006c2b980130e8a007c0a88049020206a41e18223013e03a414c807900ae0724287804f084642ea005c011000a152c2b980130016036c92e81471842159c0e780390091002e0328011000a006c2a5857300261d1400c83c101fa0404005804906c2073a00cc54b0031006ea01807f0066034402c400b80164bf40528102803301b42ad86e2802b3a3c2be8e7a800b004400a81a5000a1bc40cf8019154603da00cc4cd033e131493286f11546004414d8049036d001600c8011005e152c0098745174a1524229819f000a00fc07b857306c201240f485ae800b1b943b28aa300090066008854b0ae6004c03294030ee20de4372819f034a2a8c1b080f7009217e479e40118a9600440c08573002f157c37140118026176c08480110302035a008c0170026176c08b84c527c2050c046801108a6113404190788023004c2ed81170286022c07c801724564354262854b0e8a47bc9f0872b0ae603540cc8011009203dc0e786d1022500460bd807d00220f4c06f401780ca500c00985db098a152c8f790d51fe648ac05a857300f202540498057039e00940c0854500aa50340cb801b0856038418c80d704e6027414c807b009600d40a082e48027152c00985730a661f8400b803102ce05c42628019174a502c83b80da803306640498079098a0194a01872b0a96006402a80cb0036042c2b1806c80370b1486d4019889a0e1483b81810219005e00d85450e8a152c00985330e56006400d80232256131489c8573020601540c0819300be018c0c38016804714cc2a285948037152c89580650a661314a0191390fc22e9421d940b01e241dc08280db1faa008c00d80f9000e0bca00dc01b011d008e0bf835d035a02fc00dc0d3078500662a585330c7e44ac2ca862d00ca152c29984c50c7e15240c9940306ee1cac89c87e1003203ac0158077219e059c28e92f9098a0194a01872b0e8a0024086817b066a16b404e81868033152c0098533098a18fc2a4819300ca500c1bb91390fc215cc159805d05e609ec00bc0b91fb603dc02483568027152c0328ff30a6500460cc8420801f009c3a6400b814e11d497e4007800e4cd41cd80e3001a018c02180670102006a003c087000e01d4594400781c600440118017001602ec055874904ba0e6c01180ff00c603e404d800f000e0eac1b08049014200a40098d7d02762ff400c80e7022100660e78481019202b406383fb081e0c0417d80c080270e6c0118118801f09741cd83610092008c0318055002203fc1888749029203e404d8d7d27d6077400c808d00ba025400780a10162062c062806f016d003e0098417009a026406c400b81c60d840248023022a046c12e839b062205243a480ff00c603e404d8d7d25c24fac0398055010e0044028818f0186068c865800b00ba02548e882c9001e03141f780e5009a0264572411b802202ea08cc18f014104560718023002202ec00b80e3000e03e41d58027009215642b78573152a28ac52c8ad715d212f438e8301213a007444c8b250fca454a089cdb3037e074475e911f1ca9005e0438051010e016c01180e30092009c04380170e3a2a4a00bc08707362b545498a57213a0c0444c87e510861cdc28f801714520ee40238271068d038e88880870421008e006911101c6009c011811307562efc1de85711549044e9248a9c8047038c013802307562efc2b88ba281c7038c006858a81c7021c071410d81ee13aa002c0f7000903f6008800d017503ce3808b8b21e2136a072d2cd1f3642ba067cb2115721fcc5494049893a01242a580ce813b01943a280d50226035a024c11501ca0eac38380f3093a027421f80f700921c348b7825b112612ac85f817510ca043204ec49d013a12742b185b501fa)) (q (ReplayFast.packedGroup 4 0xd4c1ad80d513e1001600783ab003201ec00a86530006000401380050e9e22643f28559163a295c54990ed038e0a02007c00d003e4b041e1800d003e4b041d58017097a007439580150032194c0018001032a003c02488990fca156458e8a9314522c6452b871d0035007e00480030002028a00dc2131f25005600180010029003600180010179002600480030002154c58e40098032006c0048553002e000c000805b162e295c006913500be1c3c44c80711525006e00c8017026e00242a980030002016c58b8a930dee44d41b2889913e2210c3d98353069e0a1c55c40098df2154c292871b0006000402d864d003244d42ad82dd1132224c57385d90bba210c2558b190f661ca41ba834f08160124001800100b6005c09b82871572006c00489f104a21d845494009802e000c3a2810f001200fa00dc017026e0a1c00180010e8a0e1c165810f0731003602d800d0576001c55c40178006000402840118006000458a400d8bde016a001c01b0032007c0068017000600440118025000a29640bb8703229a224c3c484ab06de00a61d78a94804b008c00f800d1575008e2ac801180222c5400f801b0022005c02987030006003455c82bb00320d7c549909d112612ac44d88511032125432383af06a60c1c898861d0c4625f407d802508c1) (q (ReplayFast.packedGroup 3 0x15ac008400180161cac00b84bd000e0014001800114b22c540ca80092711002e0028b06800f003400386fd000a000c0008b1502ee002c01490ec800f003c003800501f228aa008c0050021001e002800300022c5400c800d0dfa0c540028653001e001c00989f30e9e093c44d8899080e2a541dc8005008e2c92007c0051575003600280608017194c00c400982f6005c0018745097a4b0484c808903aa0f0c186830b081200dc01e80cd0015001600480030002003c002922700422c12002c00d0012000c00080052582028a002c00f003201ec0068015001200142ac8017000600043a28b05163a2a4c395812d0dee) (ReplayFast.packedGroup 1 0x300021594002400180021594001400180022a82002c0011691000e00080971edd00060028b290002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29840 : (runProg 6 (evenMask 217) (s29840,get4 s29840 0) p29840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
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
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h47 h64 h78 h91 h96 h102 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u46 := (R u110 Z2348 110)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29840 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3603,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z905,Z5146,Z905,Z905⟩,⟨Z1788,Z6002,Z1788,Z1788⟩,⟨Z2699,Z7110,Z2699,Z2699⟩⟩,⟨⟨(R u68 Z166 68),Z3841,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R Z5405 u124 124),Z1113,Z1113⟩,⟨(R Z2025 u111 111),Z6302,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2836 117),Z7305,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4306,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),(R (R Z5615 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2196 47),(R Z6626 u64 64),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z2952 57),(R Z7545 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4563 u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1497,Z5724,Z1497,Z1497⟩,⟨Z2472,Z6908,Z2472,Z2472⟩,⟨Z3321,(R Z7822 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u91 91),(R (R (R Z5235 u32 32) u96 96) u102 102),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u4 Z1828 4),Z6078,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2732 53),(R Z7162 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3880,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1134,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1134,Z1134⟩,⟨Z2062,Z6378,Z2062,Z2062⟩,⟨Z2894,(R Z7391 u64 64),Z2894,Z2894⟩⟩,⟨⟨Z436,Z4378,Z436,Z436⟩,⟨Z1311,(R (R Z5631 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2243,Z6716,Z2243,Z2243⟩,⟨(R u57 Z3012 57),(R Z7626 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4638 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1543 78),(R Z5770 u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2599,Z6944,Z2599,Z2599⟩,Z3382⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3741,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),Z5287,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1864 68),Z6150,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2752 117),Z7197,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z281,Z4150,Z281,Z281⟩,⟨Z1165,(R (R Z5517 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u121 Z2117 121),Z6462,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2911,Z7439,Z2911,Z2911⟩⟩,⟨⟨Z523,(R (R Z4440 u32 32) u96 96),Z523,Z523⟩,⟨Z1346,(R (R (R Z5647 u32 32) u96 96) u124 124),Z1346,Z1346⟩,⟨(R u47 Z2308 47),Z6781,(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7696 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u47 (R u15 Z715 15) 47),(R Z4699 u124 124),(R u47 (R u15 Z715 15) 47),(R u47 (R u15 Z715 15) 47)⟩,⟨Z1594,(R Z5801 u112 112),Z1594,Z1594⟩,⟨Z2645,Z7003,Z2645,Z2645⟩,Z3491⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3797,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1948 u46 46),Z6234,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2786 117),Z7251,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4238,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1203 u32 32),(R (R (R Z5597 u32 32) u96 96) u102 102),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2162 u46 46),(R Z6530 u64 64),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2936 121),(R Z7478 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4465 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z5690 u102 102) u112 112) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2409 47),(R Z6855 u64 64),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨(R Z3233 u64 64),Z7754,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z833,Z5087,Z833,Z833⟩,⟨Z1724,(R Z5857 u124 124),Z1724,Z1724⟩,⟨Z2670,(R Z7067 u64 64),Z2670,Z2670⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,Z5152,Z914,Z914⟩,⟨Z1802,(R Z6026 u64 64),Z1802,Z1802⟩,⟨Z2715,Z7122,Z2715,Z2715⟩⟩,⟨⟨(R u68 Z170 68),Z3860,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1118,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1118,Z1118⟩,⟨(R Z2029 u111 111),Z6318,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2846 117),(R Z7342 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4326 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R (R Z5619 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6646,Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R Z7566 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4574,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1505,(R (R Z5735 u112 112) u124 124),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6915,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3341,(R Z7842 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z976 4),(R (R Z5239 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1836 4),(R Z6100 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),Z7173,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3884,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R (R Z5492 u91 91) u112 112),Z1146,Z1146⟩,⟨(R Z2079 u102 102),Z6402,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2899,Z7421,Z2899,Z2899⟩⟩,⟨⟨Z464,(R Z4393 u112 112),Z464,Z464⟩,⟨Z1322,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1322,Z1322⟩,⟨Z2256,Z6733,Z2256,Z2256⟩,⟨(R u121 Z3036 121),(R Z7642 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),(R Z4651 u112 112),(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨(R Z1548 u96 96),Z5775,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2605,Z6965,Z2605,Z2605⟩,Z3415⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3762,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),(R (R Z5324 u91 91) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z6168 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2756 53),Z7218,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z310,Z4166,Z310,Z310⟩,⟨Z1174,Z5557,Z1174,Z1174⟩,⟨(R u121 Z2125 121),(R Z6490 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z7447,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4450 u32 32) u96 96),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1364,(R (R (R Z5651 u32 32) u96 96) u124 124),Z1364,Z1364⟩,⟨(R Z2347 u111 111),Z6791,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7712,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4727 u124 124),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5814 u124 124),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2649,Z7022,Z2649,Z2649⟩,Z3500⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),Z5371,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u47 Z1982 47),Z6249,(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u53 Z2807 53),Z7260,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4264 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1209,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1209,Z1209⟩,⟨Z2171,Z6549,Z2171,Z2171⟩,⟨(R u121 Z2940 121),Z7490,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4486 u102 102) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5698 u102 102),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u47 Z2413 47),(R Z6883 u64 64),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨(R Z3258 u111 111),(R Z7768 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5115 u32 32) u96 96) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1735,Z5954,Z1735,Z1735⟩,⟨Z2675,Z7076,Z2675,Z2675⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z932,Z5183,Z932,Z932⟩,⟨Z1813,Z6042,Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z7135,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3868,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1125,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1125,Z1125⟩,⟨Z2038,Z6342,Z2038,Z2038⟩,⟨Z2872,Z7351,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z418 65),(R Z4346 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z5623 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,(R Z6669 u64 64),Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z7580,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4596 u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1523 u14 14) u32 32),Z5743,(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6926,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R Z5243 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1851 68),Z6114,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2743 117),Z7182,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z244,(R Z3947 u112 112),Z244,Z244⟩,⟨Z1156,(R (R (R Z5509 u32 32) u96 96) u102 102),Z1156,Z1156⟩,⟨Z2083,Z6422,Z2083,Z2083⟩,⟨Z2903,Z7425,Z2903,Z2903⟩⟩,⟨⟨Z476,(R (R (R Z4422 u32 32) u96 96) u102 102),Z476,Z476⟩,⟨Z1330,(R (R Z5639 u32 32) u96 96),Z1330,Z1330⟩,⟨Z2268,(R Z6747 u64 64),Z2268,Z2268⟩,⟨Z3072,(R Z7666 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z707 15),(R Z4659 u112 112),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1566,Z5781,Z1566,Z1566⟩,⟨Z2609,(R Z6981 u64 64),Z2609,Z2609⟩,Z3422⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3778,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),(R (R Z5341 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1914 117),Z6186,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z7233,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4178 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1178,(R (R (R Z5588 u32 32) u96 96) u102 102),Z1178,Z1178⟩,⟨Z2136,Z6501,Z2136,Z2136⟩,⟨(R u57 Z2928 57),(R Z7460 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4456 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1398,(R (R Z5660 u102 102) u124 124),Z1398,Z1398⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),Z6816,(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7721,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z723 15) 47),(R Z5076 u102 102),(R u47 (R u15 Z723 15) 47),(R u47 (R u15 Z723 15) 47)⟩,⟨(R u1 Z1668 1),(R Z5825 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2661,(R Z7030 u64 64),Z2661,Z2661⟩,Z3539⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3829,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1088,Z5382,Z1088,Z1088⟩,⟨Z2000,Z6262,Z2000,Z2000⟩,⟨(R u53 Z2817 53),(R Z7282 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),Z4275,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1224,(R (R Z5607 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2176,(R Z6568 u64 64),Z2176,Z2176⟩,⟨(R u121 Z2944 121),(R Z7511 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4538,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1471,Z5708,Z1471,Z1471⟩,⟨(R u47 (R u15 Z2417 15) 47),Z6895,(R u47 (R u15 Z2417 15) 47),(R u47 (R u15 Z2417 15) 47)⟩,⟨(R Z3263 u111 111),(R Z7796 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z885,(R (R Z5119 u32 32) u96 96),Z885,Z885⟩,⟨(R Z1760 u102 102),Z5970,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2680,Z7083,Z2680,Z2680⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z956,(R Z5211 u91 91),Z956,Z956⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨(R u53 Z2726 53),(R Z7151 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3876,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1129,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1129,Z1129⟩,⟨Z2047,Z6354,Z2047,Z2047⟩,⟨(R Z2883 u64 64),(R Z7376 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4362 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1300,(R (R Z5627 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2239,(R Z6685 u64 64),Z2239,Z2239⟩,⟨(R u57 Z3001 57),Z7595,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),Z4606,(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1533,Z5755,Z1533,Z1533⟩,⟨Z2581,Z6936,Z2581,Z2581⟩,Z3375⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u4 Z990 4),Z5260,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z6130,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2748 117),Z7191,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4139 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1161,(R (R Z5513 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u57 Z2093 57),Z6442,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2907,Z7432,Z2907,Z2907⟩⟩,⟨⟨Z490,(R (R Z4430 u32 32) u96 96),Z490,Z490⟩,⟨Z1337,(R (R Z5643 u32 32) u96 96),Z1337,Z1337⟩,⟨(R Z2292 u124 124),Z6758,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3076,(R Z7687 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z711 15),Z4674,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u15 Z1570 15),Z5790,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2623,Z6990,Z2623,Z2623⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3787,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1053 117),(R (R (R Z5345 u32 32) u96 96) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,Z6210,Z1931,Z1931⟩,⟨(R u117 Z2780 117),Z7243,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z334,(R (R Z4202 u32 32) u96 96),Z334,Z334⟩,⟨Z1182,(R (R (R Z5592 u32 32) u96 96) u102 102),Z1182,Z1182⟩,⟨Z2151,Z6513,Z2151,Z2151⟩,⟨(R u121 Z2932 121),(R Z7467 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4461 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1415 u32 32),(R Z5672 u102 102),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 (R u15 Z2405 15) 47),Z6833,(R u47 (R u15 Z2405 15) 47),(R u47 (R u15 Z2405 15) 47)⟩,⟨(R u110 Z3198 110),(R Z7732 u64 64),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u15 Z767 15),(R Z5081 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u65 Z1700 65),(R Z5843 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z7048,Z2666,Z2666⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3835,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1101,(R Z5398 u112 112),Z1101,Z1101⟩,⟨Z2010,Z6286,Z2010,Z2010⟩,⟨(R u53 Z2822 53),Z7295,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4295,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1232 u96 96),(R (R Z5611 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2186,Z6602,Z2186,Z2186⟩,⟨(R u57 Z2948 57),Z7520,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4547,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1485,Z5717,Z1485,Z1485⟩,⟨(R u47 (R u15 Z2421 15) 47),Z6902,(R u47 (R u15 Z2421 15) 47),(R u47 (R u15 Z2421 15) 47)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7807 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z892,(R (R Z5123 u32 32) u96 96),Z892,Z892⟩,⟨(R Z1764 u102 102),Z5986,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2689,Z7096,Z2689,Z2689⟩,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5148,Z908,Z908⟩,⟨Z1789,Z6006,Z1789,Z1789⟩,⟨Z2704,Z7112,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z167 68),Z3854,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,Z5408,Z1114,Z1114⟩,⟨Z2026,Z6306,Z2026,Z2026⟩,⟨(R u117 Z2843 117),(R Z7306 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z384,(R Z4314 u91 91),Z384,Z384⟩,⟨(R u57 Z1242 57),(R (R Z5616 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z6628 u64 64),Z2198,Z2198⟩,⟨(R u57 Z2953 57),Z7555,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z644,Z4566,Z644,Z644⟩,⟨Z1498,(R Z5725 u112 112),Z1498,Z1498⟩,⟨(R (R Z2480 u46 46) u64 64),Z6910,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3325,(R Z7832 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z969 u91 91),(R (R Z5236 u32 32) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u4 Z1831 4),Z6082,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z7165,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3881,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R Z5479 u91 91),Z1135,Z1135⟩,⟨Z2066,Z6382,Z2066,Z2066⟩,⟨Z2895,(R Z7397 u64 64),Z2895,Z2895⟩⟩,⟨⟨Z440,Z4382,Z440,Z440⟩,⟨Z1312,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1312,Z1312⟩,⟨Z2245,Z6719,Z2245,Z2245⟩,⟨(R u57 Z3013 57),(R Z7632 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),Z4642,(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1544,(R (R Z5771 u112 112) u124 124),Z1544,Z1544⟩,⟨Z2600,(R Z6945 u64 64),Z2600,Z2600⟩,Z3385⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3756,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5295 u112 112) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1865,Z6162,Z1865,Z1865⟩,⟨Z2753,Z7200,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z289 15),Z4154,(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1167,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1167,Z1167⟩,⟨(R u121 Z2119 121),Z6470,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2914 57),Z7442,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4442 u32 32) u96 96) u112 112),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1349,(R (R Z5648 u32 32) u96 96),Z1349,Z1349⟩,⟨(R Z2320 u46 46),Z6782,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7700,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z716 15),Z4703,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5804 u124 124),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2646,(R Z7008 u64 64),Z2646,Z2646⟩,Z3493⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3801,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u117 Z1064 117),(R (R Z5350 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1949 u46 46),Z6238,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2788 117),Z7255,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4254 u91 91),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1205,(R (R Z5598 u32 32) u96 96),Z1205,Z1205⟩,⟨(R u110 Z2163 110),(R Z6532 u64 64),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R u121 Z2937 121),Z7481,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4466 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5693 u102 102),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u47 (R u15 Z2410 15) 47),(R Z6862 u64 64),(R u47 (R u15 Z2410 15) 47),(R u47 (R u15 Z2410 15) 47)⟩,⟨Z3242,Z7757,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1726,Z5859,Z1726,Z1726⟩,⟨Z2671,Z7070,Z2671,Z2671⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,(R Z5154 u124 124),Z915,Z915⟩,⟨Z1803,(R Z6028 u64 64),Z1803,Z1803⟩,⟨(R Z2716 u124 124),Z7123,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3861,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1119,(R (R (R (R Z5431 u32 32) u91 91) u96 96) u102 102),Z1119,Z1119⟩,⟨Z2030,Z6322,Z2030,Z2030⟩,⟨(R u117 Z2847 117),Z7343,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4330 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),(R (R Z5620 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2224,(R Z6652 u64 64),Z2224,Z2224⟩,⟨(R u121 Z2978 121),Z7567,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4578 u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1507,(R Z5737 u112 112),Z1507,Z1507⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6916 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3718,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z978 4),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1837 4),Z6102,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2740 117),Z7175,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3886,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R Z5495 u91 91),Z1151,Z1151⟩,⟨(R (R Z2080 u102 102) u112 112),Z6406,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z2900,(R Z7422 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R Z465 u14 14),Z4398,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1325,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1325,Z1325⟩,⟨Z2264,Z6734,Z2264,Z2264⟩,⟨(R u121 Z3037 121),(R Z7651 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4653 u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨Z1553,(R Z5776 u124 124),Z1553,Z1553⟩,⟨Z2606,(R Z6970 u64 64),Z2606,Z2606⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u68 Z1015 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1909 117),Z6170,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),Z7220,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z317,Z4170,Z317,Z317⟩,⟨Z1175,(R Z5559 u112 112),Z1175,Z1175⟩,⟨(R u121 Z2126 121),(R Z6491 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2922 57),Z7448,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z546,(R (R Z4451 u32 32) u96 96),Z546,Z546⟩,⟨Z1365,(R (R Z5652 u32 32) u96 96),Z1365,Z1365⟩,⟨(R u110 (R u78 Z2381 78) 110),(R Z6792 u64 64),(R u110 (R u78 Z2381 78) 110),(R u110 (R u78 Z2381 78) 110)⟩,⟨Z3158,Z7713,Z3158,Z3158⟩⟩,⟨⟨(R u47 (R u15 Z720 15) 47),(R (R Z5060 u32 32) u96 96),(R u47 (R u15 Z720 15) 47),(R u47 (R u15 Z720 15) 47)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R Z5821 u112 112),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2658,Z7025,Z2658,Z2658⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3826,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,Z5374,Z1076,Z1076⟩,⟨Z1984,Z6250,Z1984,Z1984⟩,⟨(R u53 Z2808 53),(R Z7264 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4266 u102 102),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1211,(R (R Z5604 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u110 Z2173 110),Z6550,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R u121 Z2941 121),Z7501,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4498 u102 102),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1447,(R (R Z5699 u102 102) u124 124),Z1447,Z1447⟩,⟨(R u47 (R u15 Z2414 15) 47),Z6884,(R u47 (R u15 Z2414 15) 47),(R u47 (R u15 Z2414 15) 47)⟩,⟨Z3259,(R Z7786 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z859,(R (R Z5116 u32 32) u96 96),Z859,Z859⟩,⟨Z1736,Z5958,Z1736,Z1736⟩,⟨Z2677,Z7077,Z2677,Z2677⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5184 u124 124),Z935,Z935⟩,⟨Z1814,Z6046,Z1814,Z1814⟩,⟨(R u53 Z2722 53),(R Z7136 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z175,Z3873,Z175,Z175⟩,⟨Z1126,(R (R (R Z5435 u32 32) u91 91) u96 96),Z1126,Z1126⟩,⟨Z2042,(R Z6346 u64 64),Z2042,Z2042⟩,⟨Z2878,(R Z7352 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z421 65),(R Z4350 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),(R (R Z5624 u32 32) u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2236 u111 111),(R Z6670 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2982 121),Z7586,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),Z4599,(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R (R Z1526 u14 14) u32 32),(R Z5744 u124 124),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6931 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1853 68),Z6118,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2744 117),(R Z7187 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4127,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1157,(R (R Z5510 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u57 Z2086 57),Z6425,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2904,Z7426,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4423 u32 32) u96 96) u102 102),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1334,(R (R (R Z5640 u32 32) u96 96) u124 124),Z1334,Z1334⟩,⟨(R (R Z2289 u112 112) u124 124),Z6748,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨(R Z3073 u64 64),Z7673,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4661 u112 112) u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R u15 Z1567 15),(R Z5783 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2610,Z6982,Z2610,Z2610⟩,Z3424⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3780,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5342 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1917 117),Z6190,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),(R Z7237 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z330,(R Z4179 u124 124),Z330,Z330⟩,⟨Z1179,(R (R (R Z5589 u32 32) u96 96) u102 102),Z1179,Z1179⟩,⟨Z2138,Z6502,Z2138,Z2138⟩,⟨(R u57 Z2929 57),Z7461,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1403,(R Z5664 u102 102),Z1403,Z1403⟩,⟨(R u47 Z2402 47),Z6823,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7722 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z724 15) 47),Z5077,(R u47 (R u15 Z724 15) 47),(R u47 (R u15 Z724 15) 47)⟩,⟨(R u65 Z1689 65),Z5830,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2662,(R Z7036 u64 64),Z2662,Z2662⟩,Z3540⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3830,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1090,Z5391,Z1090,Z1090⟩,⟨Z2004,Z6266,Z2004,Z2004⟩,⟨(R u53 Z2819 53),Z7285,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4282,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1229 u96 96),(R (R Z5608 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2178,Z6570,Z2178,Z2178⟩,⟨(R u121 Z2945 121),Z7514,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4542 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1472,(R Z5710 u112 112),Z1472,Z1472⟩,⟨(R u47 Z2418 47),Z6899,(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3292,Z7801,Z3292,Z3292⟩⟩,⟨⟨Z887,(R (R (R Z5120 u32 32) u96 96) u112 112),Z887,Z887⟩,⟨(R Z1761 u102 102),Z5974,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2681,Z7084,Z2681,Z2681⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R Z5217 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1822 4),Z6070,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2728 53),(R Z7157 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3877,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1130,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1130,Z1130⟩,⟨Z2050,Z6358,Z2050,Z2050⟩,⟨(R Z2884 u64 64),Z7383,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4370 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1302,(R (R Z5628 u32 32) u96 96),Z1302,Z1302⟩,⟨(R Z2240 u111 111),(R Z6686 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u57 Z3002 57),(R Z7596 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4612 u124 124),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1534 78),Z5759,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2582,Z6937,Z2582,Z2582⟩,Z3376⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z5262,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z6138,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2749 117),Z7192,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4140 u32 32) u96 96),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1162,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1162,Z1162⟩,⟨(R u57 Z2102 57),(R Z6446 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2908,(R Z7433 u64 64),Z2908,Z2908⟩⟩,⟨⟨Z493,(R (R Z4432 u32 32) u96 96),Z493,Z493⟩,⟨Z1338,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1338,Z1338⟩,⟨(R (R Z2293 u112 112) u124 124),Z6762,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7691,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u47 (R u15 Z712 15) 47),Z4678,(R u47 (R u15 Z712 15) 47),(R u47 (R u15 Z712 15) 47)⟩,⟨Z1571,Z5795,Z1571,Z1571⟩,⟨Z2634,(R Z6991 u64 64),Z2634,Z2634⟩,Z3479⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3789,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1056 117),(R (R Z5346 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6213,Z1937,Z1937⟩,⟨(R u117 Z2781 117),Z7246,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4206 u102 102),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1186,(R (R (R Z5594 u32 32) u96 96) u102 102),Z1186,Z1186⟩,⟨(R Z2157 u46 46),Z6514,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2933 121),Z7472,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4462 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1418,(R Z5681 u102 102),Z1418,Z1418⟩,⟨(R u47 Z2406 47),Z6837,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨(R u110 Z3200 110),(R Z7740 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z5082,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u65 Z1703 65),(R (R Z5844 u112 112) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z7051,Z2667,Z2667⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3837,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1103,(R Z5401 u112 112),Z1103,Z1103⟩,⟨Z2013,(R Z6290 u64 64),Z2013,Z2013⟩,⟨(R u117 Z2833 117),Z7296,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4298,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1233 u96 96),(R (R Z5612 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2189,Z6606,Z2189,Z2189⟩,⟨(R u57 Z2949 57),(R Z7521 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4554,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1487,(R Z5718 u112 112),Z1487,Z1487⟩,⟨(R u47 Z2459 47),Z6905,(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),Z7810,(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z895,(R (R (R Z5124 u32 32) u96 96) u124 124),Z895,Z895⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2690,Z7105,Z2690,Z2690⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,(R Z5150 u112 112),Z911,Z911⟩,⟨Z1790,Z6010,Z1790,Z1790⟩,⟨(R Z2713 u124 124),Z7116,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u68 Z168 68),Z3858,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1115,(R Z5409 u124 124),Z1115,Z1115⟩,⟨(R Z2027 u111 111),Z6310,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2844 117),Z7330,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z387,(R (R (R Z4318 u32 32) u91 91) u96 96),Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R Z5617 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2207 47),Z6630,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z2954 57),(R Z7556 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z645,Z4567,Z645,Z645⟩,⟨Z1499,Z5726,Z1499,Z1499⟩,⟨Z2507,Z6911,Z2507,Z2507⟩,⟨Z3331,Z7835,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z970,(R (R Z5237 u32 32) u96 96),Z970,Z970⟩,⟨(R u4 Z1833 4),Z6094,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z7166 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3882,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1136,(R (R Z5485 u91 91) u124 124),Z1136,Z1136⟩,⟨(R (R Z2077 u102 102) u112 112),Z6394,(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z2896,Z7409,Z2896,Z2896⟩⟩,⟨⟨(R Z461 u14 14),Z4386,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1315,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1315,Z1315⟩,⟨Z2248,Z6725,Z2248,Z2248⟩,⟨(R u57 Z3014 57),Z7635,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4649 u112 112),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R u78 Z1545 78),(R Z5772 u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2601,Z6953,Z2601,Z2601⟩,Z3412⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3760,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5296 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z6164,Z1871,Z1871⟩,⟨(R u53 Z2754 53),(R Z7201 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 Z301 15),Z4158,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1169,(R (R Z5519 u32 32) u96 96),Z1169,Z1169⟩,⟨(R u121 Z2121 121),Z6486,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2918 57),(R Z7443 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4444 u32 32) u96 96) u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1358,(R (R Z5649 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u110 Z2330 110),Z6787,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7703,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z717 15),Z4714,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5808 u124 124),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2647,(R Z7015 u64 64),Z2647,Z2647⟩,Z3495⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3803,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1065 117),(R (R Z5351 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1950 u46 46),Z6242,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2805 u102 102),(R Z7256 u64 64),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4262 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1207 u32 32),(R (R Z5599 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2164,Z6538,Z2164,Z2164⟩,⟨(R u121 Z2938 121),(R Z7482 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4467 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5694 u102 102),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R u47 (R u15 Z2411 15) 47),(R Z6873 u64 64),(R u47 (R u15 Z2411 15) 47),(R u47 (R u15 Z2411 15) 47)⟩,⟨Z3244,(R Z7758 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5102 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1729,Z5895,Z1729,Z1729⟩,⟨Z2672,Z7071,Z2672,Z2672⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z916,Z5155,Z916,Z916⟩,⟨Z1805,Z6034,Z1805,Z1805⟩,⟨(R Z2717 u124 124),Z7126,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3862,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1123,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1123,Z1123⟩,⟨Z2032,Z6326,Z2032,Z2032⟩,⟨(R u117 Z2848 117),Z7347,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4334 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1271 121),(R (R Z5621 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2225,Z6654,Z2225,Z2225⟩,⟨(R u121 Z2979 121),Z7576,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4579 u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1509,Z5738,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6917,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3719,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R Z5241 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1838 4),Z6106,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2741 117),Z7177,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,(R Z3915 u91 91),Z225,Z225⟩,⟨Z1154,(R Z5502 u91 91),Z1154,Z1154⟩,⟨(R Z2081 u112 112),Z6410,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z2901,Z7423,Z2901,Z2901⟩⟩,⟨⟨(R Z466 u14 14),Z4406,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1328,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1328,Z1328⟩,⟨Z2266,Z6736,Z2266,Z2266⟩,⟨(R u121 Z3039 121),Z7655,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4655 u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,Z5779,Z1564,Z1564⟩,⟨Z2607,Z6973,Z2607,Z2607⟩,Z3418⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3775,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z5329,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1911 117),Z6174,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),(R Z7226 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z323,Z4174,Z323,Z323⟩,⟨Z1176,(R (R Z5569 u112 112) u124 124),Z1176,Z1176⟩,⟨(R u121 Z2128 121),(R Z6492 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2926 57),(R Z7452 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4452 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,(R Z5655 u102 102),Z1367,Z1367⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6795,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7717 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z721 15) 47),Z5071,(R u47 (R u15 Z721 15) 47),(R u47 (R u15 Z721 15) 47)⟩,⟨Z1659,(R Z5822 u112 112),Z1659,Z1659⟩,⟨Z2659,(R Z7026 u64 64),Z2659,Z2659⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3827,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,(R Z5375 u112 112),Z1082,Z1082⟩,⟨(R u47 Z1986 47),Z6254,(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u53 Z2809 53),(R Z7271 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4270,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1212,(R (R (R Z5605 u32 32) u96 96) u124 124),Z1212,Z1212⟩,⟨(R u110 Z2174 110),Z6562,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R u121 Z2942 121),Z7502,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4502 u102 102) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R (R Z5702 u102 102) u124 124),Z1469,Z1469⟩,⟨(R u47 Z2415 47),Z6886,(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨(R Z3260 u111 111),Z7789,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z864,(R (R Z5117 u32 32) u96 96),Z864,Z864⟩,⟨Z1738,Z5962,Z1738,Z1738⟩,⟨Z2678,Z7080,Z2678,Z2678⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5195 u32 32) u96 96),Z938,Z938⟩,⟨Z1815,Z6050,Z1815,Z1815⟩,⟨(R u53 Z2724 53),Z7143,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3874,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1127,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1127,Z1127⟩,⟨Z2044,(R Z6348 u64 64),Z2044,Z2044⟩,⟨(R Z2880 u64 64),(R Z7361 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4354 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1288,Z1288⟩,⟨(R Z2237 u111 111),(R Z6672 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z2999,(R Z7587 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z686 78),Z4600,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1531,Z5745,Z1531,Z1531⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z5245 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1854 68),Z6122,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2745 117),Z7189,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4130 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1158,(R (R Z5511 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u57 Z2089 57),Z6426,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2905,Z7428,Z2905,Z2905⟩⟩,⟨⟨Z482,(R (R Z4426 u32 32) u96 96),Z482,Z482⟩,⟨Z1335,(R (R Z5641 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2290 u112 112),Z6749,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3074 u64 64),(R Z7677 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u47 (R u15 Z709 15) 47),(R Z4665 u112 112),(R u47 (R u15 Z709 15) 47),(R u47 (R u15 Z709 15) 47)⟩,⟨Z1568,Z5785,Z1568,Z1568⟩,⟨Z2611,Z6985,Z2611,Z2611⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3782,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1041 53),(R (R Z5343 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u102 102),Z6202,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u53 Z2762 53),Z7238,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4182,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1180,(R (R (R Z5590 u32 32) u96 96) u102 102),Z1180,Z1180⟩,⟨Z2140,Z6506,Z2140,Z2140⟩,⟨(R u121 Z2930 121),Z7462,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1404,(R (R Z5665 u102 102) u112 112),Z1404,Z1404⟩,⟨(R u47 Z2403 47),(R Z6828 u64 64),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3183 u46 46),Z7725,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u47 (R u15 Z725 15) 47),Z5078,(R u47 (R u15 Z725 15) 47),(R u47 (R u15 Z725 15) 47)⟩,⟨(R u65 Z1692 65),(R Z5838 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z7038,Z2663,Z2663⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3831,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1093,Z5392,Z1093,Z1093⟩,⟨Z2007,Z6270,Z2007,Z2007⟩,⟨(R u53 Z2820 53),(R Z7286 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4290,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1230 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u110 Z2180 110),Z6578,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z2946,Z7516,Z2946,Z2946⟩⟩,⟨⟨Z599,(R Z4543 u124 124),Z599,Z599⟩,⟨Z1473,(R Z5714 u124 124),Z1473,Z1473⟩,⟨(R u47 (R u15 Z2419 15) 47),(R Z6900 u64 64),(R u47 (R u15 Z2419 15) 47),(R u47 (R u15 Z2419 15) 47)⟩,⟨(R (R Z3311 u112 112) u124 124),Z7803,(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z888,(R (R Z5121 u32 32) u96 96),Z888,Z888⟩,⟨Z1762,Z5978,Z1762,Z1762⟩,⟨Z2683,Z7090,Z2683,Z2683⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z966,(R (R Z5219 u91 91) u124 124),Z966,Z966⟩,⟨(R u4 Z1825 4),Z6074,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2729 53),Z7158,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3878,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1131,(R (R (R (R Z5440 u32 32) u91 91) u96 96) u124 124),Z1131,Z1131⟩,⟨Z2052,Z6362,Z2052,Z2052⟩,⟨(R Z2885 u64 64),Z7386,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4371 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1305,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1305,Z1305⟩,⟨(R Z2241 u111 111),(R Z6710 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u57 Z3003 57),Z7621,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4615,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1535,(R Z5768 u112 112),Z1535,Z1535⟩,⟨Z2585,Z6940,Z2585,Z2585⟩,Z3378⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z5263,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1862 68),Z6142,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2750 117),Z7193,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4142 u102 102),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1163,(R (R Z5515 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u121 Z2112 121),Z6450,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2909,Z7434,Z2909,Z2909⟩⟩,⟨⟨(R u15 Z512 15),(R (R Z4437 u32 32) u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1339,(R (R Z5645 u32 32) u96 96),Z1339,Z1339⟩,⟨(R (R Z2294 u112 112) u124 124),Z6764,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7692,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4682 u124 124),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R u15 Z1572 15),(R Z5796 u112 112),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2635,Z6992,Z2635,Z2635⟩,Z3488⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3792,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u117 Z1058 117),(R (R Z5347 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1943,Z6214,Z1943,Z1943⟩,⟨(R u117 Z2783 117),(R Z7247 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z339 4),Z4214,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1195,(R (R (R (R Z5595 u32 32) u96 96) u102 102) u124 124),Z1195,Z1195⟩,⟨(R Z2159 u46 46),Z6526,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2934 121),Z7474,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4463 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1420 u32 32),(R Z5682 u102 102),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2407 47),(R Z6838 u64 64),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3206,(R Z7747 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5083,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨Z1706,(R Z5845 u112 112),Z1706,Z1706⟩,⟨Z2668,(R Z7052 u64 64),Z2668,Z2668⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3839,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1105,Z5403,Z1105,Z1105⟩,⟨Z2016,Z6294,Z2016,Z2016⟩,⟨(R u117 Z2834 117),Z7298,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4302 u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1234 u96 96),(R (R Z5613 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2193,Z6610,Z2193,Z2193⟩,⟨(R u57 Z2950 57),Z7526,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4557,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,(R Z5722 u124 124),Z1495,Z1495⟩,⟨(R u47 Z2461 47),Z6906,(R u47 Z2461 47),(R u47 Z2461 47)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7817 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z899,(R (R Z5125 u32 32) u96 96),Z899,Z899⟩,⟨Z1782,Z5994,Z1782,Z1782⟩,⟨Z2693,(R Z7106 u64 64),Z2693,Z2693⟩,Z3601⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z913,Z5151,Z913,Z913⟩,⟨Z1799,Z6022,Z1799,Z1799⟩,⟨(R Z2714 u124 124),(R Z7117 u64 64),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u68 Z169 68),Z3859,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1116,(R Z5412 u124 124),Z1116,Z1116⟩,⟨(R Z2028 u111 111),Z6314,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2845 117),(R Z7331 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4322 u91 91) u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6634,Z2213,Z2213⟩,⟨(R u57 Z2955 57),(R Z7560 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4570,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1500,Z5731,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6912,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3337,(R Z7836 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z973 4),(R (R Z5238 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1834 4),(R Z6098 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z7172 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3883,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R (R (R Z5491 u91 91) u112 112) u124 124),Z1137,Z1137⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z6398 u64 64),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z2897,(R Z7410 u64 64),Z2897,Z2897⟩⟩,⟨⟨(R Z462 u14 14),Z4390,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1316,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1316,Z1316⟩,⟨Z2254,(R Z6730 u64 64),Z2254,Z2254⟩,⟨(R u57 Z3015 57),Z7641,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4650 u112 112),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u78 Z1546 78),Z5774,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2602,(R Z6958 u64 64),Z2602,Z2602⟩,Z3413⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3761,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),(R (R (R Z5314 u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R Z6166 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2755 53),Z7204,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z304,(R Z4162 u112 112),Z304,Z304⟩,⟨Z1172,(R (R Z5520 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u121 Z2123 121),(R Z6489 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7444,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R (R Z4446 u32 32) u96 96),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1363,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1363,Z1363⟩,⟨Z2339,Z6788,Z2339,Z2339⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7704 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u47 (R u15 Z718 15) 47),(R Z4722 u124 124),(R u47 (R u15 Z718 15) 47),(R u47 (R u15 Z718 15) 47)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5811 u124 124),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2648,(R Z7021 u64 64),Z2648,Z2648⟩,Z3498⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3806,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1067 117),Z5368,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z6246,Z1977,Z1977⟩,⟨Z2806,Z7259,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4263 u32 32) u96 96),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1208 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u110 Z2167 110),Z6546,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u121 Z2939 121),(R Z7488 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4468 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5695 u102 102) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R u47 Z2412 47),(R Z6877 u64 64),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3246,(R Z7762 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z849 65),Z5104,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1734,Z5923,Z1734,Z1734⟩,⟨Z2673,Z7073,Z2673,Z2673⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5162 u124 124),Z917,Z917⟩,⟨Z1808,Z6038,Z1808,Z1808⟩,⟨(R Z2718 u124 124),(R Z7127 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3866,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1124,(R (R (R Z5433 u32 32) u91 91) u96 96),Z1124,Z1124⟩,⟨Z2033,Z6330,Z2033,Z2033⟩,⟨Z2859,Z7348,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),(R Z4338 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5622 u32 32) u96 96) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,Z6666,Z2230,Z2230⟩,⟨(R u121 Z2980 121),(R Z7577 u64 64),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4590,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1518,(R Z5740 u124 124),Z1518,Z1518⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6923,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R Z5242 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1848 68),Z6110,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2742 117),Z7179,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z3935,Z228,Z228⟩,⟨Z1155,(R Z5504 u91 91),Z1155,Z1155⟩,⟨(R (R Z2082 u102 102) u112 112),Z6418,(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z2902,Z7424,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z472 78),(R Z4411 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1329,(R (R Z5638 u32 32) u96 96),Z1329,Z1329⟩,⟨Z2267,Z6746,Z2267,Z2267⟩,⟨Z3067,(R Z7659 u64 64),Z3067,Z3067⟩⟩,⟨⟨(R u15 Z706 15),(R Z4658 u112 112),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u15 Z1565 15),(R Z5780 u124 124),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2608,Z6976,Z2608,Z2608⟩,Z3420⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3776,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5340 u32 32) u96 96) u102 102),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1913 117),Z6182,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z7229,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4175,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1177,(R (R (R Z5587 u32 32) u96 96) u102 102),Z1177,Z1177⟩,⟨Z2131,Z6494,Z2131,Z2131⟩,⟨(R u57 Z2927 57),Z7455,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4454 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R Z5657 u102 102),Z1394,Z1394⟩,⟨(R u110 (R u78 Z2393 78) 110),(R Z6805 u64 64),(R u110 (R u78 Z2393 78) 110),(R u110 (R u78 Z2393 78) 110)⟩,⟨(R Z3180 u64 64),Z7718,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u15 Z722 15),(R (R Z5075 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u1 Z1663 1),Z5823,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2660,Z7029,Z2660,Z2660⟩,Z3531⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3828,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1087,Z5376,Z1087,Z1087⟩,⟨(R u47 Z1995 47),Z6258,(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u53 Z2810 53),Z7278,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4274,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1221,(R (R Z5606 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u110 Z2175 110),(R Z6566 u64 64),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R u121 Z2943 121),Z7510,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4506 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1470,(R Z5704 u102 102),Z1470,Z1470⟩,⟨(R u47 (R u15 Z2416 15) 47),Z6892,(R u47 (R u15 Z2416 15) 47),(R u47 (R u15 Z2416 15) 47)⟩,⟨(R Z3261 u111 111),(R Z7790 u64 64),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z882,(R (R Z5118 u32 32) u96 96),Z882,Z882⟩,⟨Z1746,Z5966,Z1746,Z1746⟩,⟨Z2679,(R Z7081 u64 64),Z2679,Z2679⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R (R Z5209 u32 32) u91 91) u96 96),Z940,Z940⟩,⟨Z1817,Z6054,Z1817,Z1817⟩,⟨(R u53 Z2725 53),(R Z7144 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3875,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1128,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1128,Z1128⟩,⟨Z2046,Z6350,Z2046,Z2046⟩,⟨(R Z2881 u64 64),(R Z7369 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4359 u91 91) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1299,(R (R Z5626 u32 32) u96 96),Z1299,Z1299⟩,⟨(R Z2238 u111 111),Z6682,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3000 57),Z7588,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),Z4604,(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5754 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2576,Z6935,Z2576,Z2576⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R (R Z5246 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1857 68),Z6126,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2747 117),Z7190,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4138 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1160,(R (R Z5512 u32 32) u96 96),Z1160,Z1160⟩,⟨(R u57 Z2091 57),Z6430,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2906,Z7429,Z2906,Z2906⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4428 u32 32) u96 96),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1336,(R (R Z5642 u32 32) u96 96),Z1336,Z1336⟩,⟨(R (R Z2291 u112 112) u124 124),Z6755,(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨(R Z3075 u64 64),(R Z7681 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4666 u112 112),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u15 Z1569 15),(R Z5789 u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2613,Z6986,Z2613,Z2613⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3784,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1043 53),(R (R Z5344 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1928,Z6206,Z1928,Z1928⟩,⟨(R u53 Z2763 53),Z7241,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z333 u79 79),Z4198,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1181,(R (R (R (R Z5591 u32 32) u96 96) u102 102) u112 112),Z1181,Z1181⟩,⟨Z2145,Z6510,Z2145,Z2145⟩,⟨(R u121 Z2931 121),Z7466,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1409,(R Z5670 u102 102),Z1409,Z1409⟩,⟨(R u47 Z2404 47),Z6831,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨(R u110 Z3196 110),(R Z7726 u64 64),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨Z758,Z5080,Z758,Z758⟩,⟨(R u65 Z1698 65),(R Z5839 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z7044,Z2665,Z2665⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3833,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1098,(R Z5397 u112 112),Z1098,Z1098⟩,⟨Z2009,Z6274,Z2009,Z2009⟩,⟨(R u53 Z2821 53),(R Z7292 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4291,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1231,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1231,Z1231⟩,⟨Z2182,(R Z6597 u64 64),Z2182,Z2182⟩,⟨(R u57 Z2947 57),Z7517,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z615 15),Z4546,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1476,Z5715,Z1476,Z1476⟩,⟨(R u47 (R u15 Z2420 15) 47),Z6901,(R u47 (R u15 Z2420 15) 47),(R u47 (R u15 Z2420 15) 47)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7806,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z890,(R (R Z5122 u32 32) u96 96),Z890,Z890⟩,⟨(R Z1763 u102 102),Z5982,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2684,(R Z7094 u64 64),Z2684,Z2684⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u91 91),(R (R Z5222 u32 32) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1827 4),Z6077,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2731 53),Z7161,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3879,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1132,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1132,Z1132⟩,⟨Z2055,Z6370,Z2055,Z2055⟩,⟨Z2893,(R Z7387 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z431 65),(R Z4374 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1310,(R (R Z5630 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2242,(R Z6712 u64 64),Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R Z7622 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R Z4624 u112 112),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u78 Z1536 78),(R Z5769 u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2598,Z6941,Z2598,Z2598⟩,Z3380⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z5264,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1863 68),Z6146,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2751 117),Z7196,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z277 u102 102),Z4146,(R Z277 u102 102),(R Z277 u102 102)⟩,⟨Z1164,(R (R Z5516 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u121 Z2115 121),Z6454,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2910,Z7438,Z2910,Z2910⟩⟩,⟨⟨Z517,(R (R Z4438 u32 32) u96 96),Z517,Z517⟩,⟨Z1340,(R (R Z5646 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2295,(R Z6778 u64 64),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7695,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u47 (R u15 Z714 15) 47),(R Z4683 u124 124),(R u47 (R u15 Z714 15) 47),(R u47 (R u15 Z714 15) 47)⟩,⟨(R u15 Z1573 15),(R (R Z5799 u112 112) u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2639,(R Z7000 u64 64),Z2639,Z2639⟩,Z3489⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3794,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R (R Z5348 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1945 u46 46),Z6226,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),Z7248,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4230,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1198,(R (R (R Z5596 u32 32) u96 96) u102 102),Z1198,Z1198⟩,⟨(R Z2161 u46 46),Z6528,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2935 121),Z7477,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4464 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5687 u102 102) u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 (R u15 Z2408 15) 47),(R Z6847 u64 64),(R u47 (R u15 Z2408 15) 47),(R u47 (R u15 Z2408 15) 47)⟩,⟨Z3211,(R Z7753 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z814 1),(R Z5085 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5854 u124 124),Z1712,Z1712⟩,⟨Z2669,Z7066,Z2669,Z2669⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3840,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1108,Z5404,Z1108,Z1108⟩,⟨(R Z2024 u111 111),Z6298,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2835 117),Z7301,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4303 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1235,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1235,Z1235⟩,⟨(R u47 Z2194 47),Z6622,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R u57 Z2951 57),(R Z7530 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4559,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1496,Z5723,Z1496,Z1496⟩,⟨(R u47 Z2463 47),Z6907,(R u47 Z2463 47),(R u47 Z2463 47)⟩,⟨Z3317,Z7821,Z3317,Z3317⟩⟩,⟨⟨Z901,(R (R Z5126 u32 32) u96 96),Z901,Z901⟩,⟨Z1787,Z5998,Z1787,Z1787⟩,⟨Z2698,Z7107,Z2698,Z2698⟩,Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29840 ok29840)
