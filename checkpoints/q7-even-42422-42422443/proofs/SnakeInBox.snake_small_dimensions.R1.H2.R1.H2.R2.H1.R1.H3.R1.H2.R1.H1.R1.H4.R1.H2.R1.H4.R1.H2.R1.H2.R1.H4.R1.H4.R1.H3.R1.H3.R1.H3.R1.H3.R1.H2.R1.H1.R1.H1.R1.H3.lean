import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s29154 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3285391) (lf 8191210153817619808312) (lf 548869)) (node (lf 1400875) (lf 119860458373196) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 8265123247394833252438) (lf 52232238784583) (lf 52232238784583)) (node (lf 1007725) (lf 6493947550754970746902) (lf 1007725) (lf 1007725))) (node (node (lf 9597722763) (lf 16912449543) (lf 8560289163674697580624) (lf 9597722763)) (node (lf 31339638464533) (lf 918828887621337132) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 7674566187574735667212) (lf 65426915254343) (lf 65426915254343)) (node (lf 13651140118577370775602) (lf 8560181045397803286550) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 810731505810817156) (lf 1135007170581987382) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 139100906021037) (lf 918833285667848244) (lf 139100906021037) (lf 139100906021037)) (node (lf 68725718556749) (lf 8191048001141289992206) (lf 68725718556749) (lf 68725718556749)) (node (lf 3383707) (lf 7231871362397781671968) (lf 3383707) (lf 3383707))) (node (node (lf 10551960982613844508694) (lf 112161729380396) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 8486466154191170060422) (lf 9371954898024021098554) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 123710025179345) (lf 5682272796012252938260) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195205) (lf 8117396146029278461990) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3187075) (lf 8560145037491505184828) (lf 1597579)) (node (lf 33538124849165) (lf 14362001492) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 9150621008329054142554) (lf 113813078204559) (lf 113813078204559)) (node (lf 1663147) (lf 7674566193072293806102) (lf 1663147) (lf 1663147))) (node (node (lf 112711552868493) (lf 100064618266670) (lf 112711552868493) (lf 112711552868493)) (node (lf 93696104730989123407855654) (lf 819754091852234798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 8191201122429109239820) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 7674566195271317061658) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797333) (lf 1135019265209892940) (lf 2214797333) (lf 2214797333)) (node (lf 12819325111) (lf 8486529193584326639668) (lf 12819325111) (lf 12819325111)) (node (lf 53332690001999) (lf 8117306060842591354894) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408159) (lf 7674701306558673305632) (lf 3408159) (lf 3408159))) (node (node (lf 1351717) (lf 688174) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 8265123241897275113548) (lf 14564270279) (lf 14564270279)) (node (lf 811043) (lf 6936696429023057936404) (lf 811043) (lf 811043)) (node (lf 3440975) (lf 8560226090190170095654) (lf 3440975) (lf 3440975)))) (node (node (node (lf 581639) (lf 3309953) (lf 7969876249829001691198) (lf 581639)) (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436448785) (lf 990869989991612430) (lf 5436448785) (lf 5436448785)) (node (lf 16980484269) (lf 6789194535126662774806) (lf 16980484269) (lf 16980484269))) (node (node (lf 5435957263) (lf 123154362794030) (lf 5435957263) (lf 5435957263)) (node (lf 12416639145) (lf 1117005965339246638) (lf 12416639145) (lf 12416639145)) (node (lf 136904298930329) (lf 7010429358823966933006) (lf 136904298930329) (lf 136904298930329)) (node (lf 1007707) (lf 7674674281662374150170) (lf 1007707) (lf 1007707))) (node (node (lf 7969822190145161576596) (lf 138547391594580) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 104466222612640) (lf 1116992771199762486) (lf 104466222612640) (lf 104466222612640)) (node (lf 140202833862875) (lf 6936804512115580141582) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522861) (lf 8560226086891635212320) (lf 3522861) (lf 3522861))) (node (node (lf 88858040197222780681601030) (lf 123157382692916) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 9371909873022863589454) (lf 13893198019) (lf 13893198019)) (node (lf 65427989127207) (lf 8117360107336654782484) (lf 65427989127207) (lf 65427989127207)) (node (lf 3211609) (lf 7231979457584931782704) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1384583) (lf 688133) (lf 8191246189211708604484) (lf 1384583)) (node (lf 3288719405) (lf 138555109113976) (lf 3288719405) (lf 3288719405)) (node (lf 6107619411) (lf 7674485122781442850828) (lf 6107619411) (lf 6107619411)) (node (lf 17114718415) (lf 7674692293861860409366) (lf 17114718415) (lf 17114718415))) (node (node (lf 14027202705) (lf 927841587856785462) (lf 14027202705) (lf 14027202705)) (node (lf 105016045559963) (lf 1135030259721961518) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245001371) (lf 7674521152677973508110) (lf 122610245001371) (lf 122610245001371)) (node (lf 8523849849) (lf 8191246166121964421146) (lf 8523849849) (lf 8523849849))) (node (node (lf 2214780943) (lf 1035953267547095140) (lf 2214780943) (lf 2214780943)) (node (lf 918844288368394372) (lf 9298276005921082507318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 53332690018385) (lf 8560145012202737745934) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424567) (lf 8191201135623248773156) (lf 3424567) (lf 3424567))) (node (node (lf 3288670245) (lf 138550679928886) (lf 3288670245) (lf 3288670245)) (node (lf 114912724082829) (lf 1008926169741606996) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121032807) (lf 8117423157731438084116) (lf 8121032807) (lf 8121032807)) (node (lf 3424613) (lf 8117504237917893689392) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3482023) (lf 8191246182614638837816) (lf 286739)) (node (lf 90067113590792198824411146) (lf 136353133035596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100949364644900102929465414) (lf 9298185951520720978006) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007727) (lf 7231817313704694988822) (lf 1007727) (lf 1007727))) (node (node (lf 10403045515) (lf 17046683655) (lf 8560289170271767347292) (lf 10403045515)) (node (lf 11363464594523139899412) (lf 1135001672419541036) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 103367511432038939215151126) (lf 6936714439023520940044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072805) (lf 8560226081394077073430) (lf 2072805) (lf 2072805))) (node (node (lf 5838921751) (lf 102263507550266) (lf 5838921751) (lf 5838921751)) (node (lf 1135011022429913260) (lf 8265069185507607035956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 139103053766861) (lf 6789122473134578204686) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 7674638256163890004000) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 119858310889516) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 9372080998813587701818) (lf 4899528773) (lf 4899528773)) (node (lf 123709890961569) (lf 6789077440436839301140) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162439) (lf 8560136018197622521894) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 8560172059089269456956) (lf 7158066364012550996100)) (node (lf 103915728511147) (lf 15435874388) (lf 103915728511147) (lf 103915728511147)) (node (lf 131406606491791) (lf 9372081016405773746266) (lf 131406606491791) (lf 131406606491791)) (node (lf 1024109) (lf 8560009908611962896406) (lf 1024109) (lf 1024109))) (node (node (lf 918828891648401540) (lf 113258623778862) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 101717107859607) (lf 1135006070465789998) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584173128) (lf 8191291194421656813580) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 66528440164409) (lf 8560009910810986151962) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 5972959257) (lf 981897974504865797) (lf 5972959257) (lf 5972959257)) (node (lf 139650796044470) (lf 8264979114614571089974) (lf 139650796044470) (lf 139650796044470)) (node (lf 52232909938767) (lf 7010510423617259749390) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 8560145022098342395936) (lf 3244321) (lf 3244321))) (node (node (lf 88255274414891845003001860) (lf 15301640238) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15638012101) (lf 9150593979034708475980) (lf 15638012101) (lf 15638012101)) (node (lf 13134568226422340206660) (lf 8560009907512451268628) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3211601) (lf 8560280133385698639910) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1630343) (lf 1089582) (lf 8191246185913173721150) (lf 1630343)) (node (lf 8707709976289488437388) (lf 125359358771296) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085573321) (lf 936845486160740400) (lf 123709085573321) (lf 123709085573321)) (node (lf 909415) (lf 7969786155846221561878) (lf 909415) (lf 909415))) (node (node (lf 3288604689) (lf 126452897726510) (lf 3288604689) (lf 3288604689)) (node (lf 136901614297241) (lf 123151745450030) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117012018962432152) (lf 8191020979543525720078) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14020088513050138345532) (lf 7010609509406131847194) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 50031738707979) (lf 1026938369496236037) (lf 50031738707979) (lf 50031738707979)) (node (lf 4765294659) (lf 9298122883533751631926) (lf 4765294659) (lf 4765294659)) (node (lf 122610245099727) (lf 8117396132835138928654) (lf 122610245099727) (lf 122610245099727)) (node (lf 3457327) (lf 8560280130087163756576) (lf 3457327) (lf 3457327))) (node (node (lf 127005875314855) (lf 138550545711156) (lf 127005875314855) (lf 127005875314855)) (node (lf 8043708269824413548682) (lf 9371927887421373104206) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 108203214782563297027211302) (lf 7674674278363839266836) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342681) (lf 8117423173124600873008) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384581) (lf 14630469637) (lf 8560262135479863541828) (lf 1384581)) (node (lf 11879686289) (lf 6715425585324827770924) (lf 11879686289) (lf 11879686289)) (node (lf 51133264076821) (lf 7231790286609372577804) (lf 51133264076821) (lf 51133264076821)) (node (lf 892977) (lf 8560136009401529499670) (lf 892977) (lf 892977))) (node (node (lf 3422724115) (lf 963870384741597238) (lf 3422724115) (lf 3422724115)) (node (lf 104466222637210) (lf 1135033558256893998) (lf 104466222637210) (lf 104466222637210)) (node (lf 120960977551514) (lf 8559964868217642598414) (lf 120960977551514) (lf 120960977551514)) (node (lf 8523817057) (lf 8560226083593100328986) (lf 8523817057) (lf 8523817057))) (node (node (lf 6375612431) (lf 1144039658134208517) (lf 6375612431) (lf 6375612431)) (node (lf 1630279) (lf 8265060181606887161914) (lf 1630279) (lf 1630279)) (node (lf 6510338081) (lf 8560172033800502018062) (lf 6510338081) (lf 6510338081)) (node (lf 3227961) (lf 8560172045895129923620) (lf 3227961) (lf 3227961))) (node (node (lf 7046832169) (lf 12482936890) (lf 7046832169) (lf 7046832169)) (node (lf 114912724033677) (lf 1035951066443415636) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835916005) (lf 8191237155624174780436) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359079) (lf 8560262124484747264048) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 8560262128882793775160) (lf 1204357)) (node (lf 12550758539) (lf 117661569302606) (lf 12550758539) (lf 12550758539)) (node (lf 114912858300615) (lf 9372062999808240975958) (lf 114912858300615) (lf 114912858300615)) (node (lf 811051) (lf 8117261029244364079126) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 963864887183458348) (lf 13624369291) (lf 13624369291)) (node (lf 1499191) (lf 9298140892434703007788) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 6936768482219049484300) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147495) (lf 8191345243114743496726) (lf 8121147495) (lf 8121147495))) (node (node (lf 819738705199775878) (lf 1116994971095728186) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 69823216705591) (lf 8265105214304626065460) (lf 69823216705591) (lf 69823216705591)) (node (lf 138553499295962) (lf 7674566188674247294990) (lf 138553499295962) (lf 138553499295962)) (node (lf 3244301) (lf 6936804522011184791584) (lf 3244301) (lf 3244301))) (node (node (lf 123156108083344) (lf 136350985551916) (lf 123156108083344) (lf 123156108083344)) (node (lf 5436416069) (lf 9150512914241415659596) (lf 5436416069) (lf 5436416069)) (node (lf 8302034753247350751392) (lf 8117243013746342936596) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3342663) (lf 8191210143922015158310) (lf 3342663) (lf 3342663)))) (node (node (node (lf 565253) (lf 3539325) (lf 8191291220809935880252) (lf 565253)) (node (lf 130304007577765) (lf 119861129461846) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 9372081019704308629600) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315693645) (lf 8117306065240637866006) (lf 7315693645) (lf 7315693645))) (node (node (lf 79174434898054) (lf 9060384814) (lf 79174434898054) (lf 79174434898054)) (node (lf 101167352037526) (lf 1116994970222805038) (lf 101167352037526) (lf 101167352037526)) (node (lf 103972048137830297584074776) (lf 8560289126291302236172) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543862660726840) (lf 8191102050933888303130) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12416393367) (lf 1135020364721520718) (lf 12416393367) (lf 12416393367)) (node (lf 12819308721) (lf 8265060179407863906358) (lf 12819308721) (lf 12819308721)) (node (lf 6376087631) (lf 6936768483318561112078) (lf 6376087631) (lf 6376087631)) (node (lf 3260709) (lf 8560172043696106668064) (lf 3260709) (lf 3260709))) (node (node (lf 6641602578041397330052) (lf 17046683694) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1663051) (lf 9298194953222417596492) (lf 1663051) (lf 1663051)) (node (lf 13134568224772871192612) (lf 7674584206371291693076) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3473749) (lf 8117396151526836600880) (lf 3473749) (lf 3473749)))) (node (node (node (lf 598021) (lf 12214902838) (lf 8560226103384309628990) (lf 598021)) (node (lf 25841409253391) (lf 139653010145376) (lf 25841409253391) (lf 25841409253391)) (node (lf 1008921229322191048) (lf 1044942873944719428) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8523735143) (lf 6936804516513626652694) (lf 8523735143) (lf 8523735143))) (node (node (lf 10805715087) (lf 138547391594542) (lf 10805715087) (lf 10805715087)) (node (lf 9150418326558640242840) (lf 139646433132590) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 104576584825608357357961290) (lf 6051207674188580175886) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8523800671) (lf 8191201130125690634266) (lf 8523800671) (lf 8523800671))) (node (node (lf 119857170497674) (lf 1144031961552699397) (lf 119857170497674) (lf 119857170497674)) (node (lf 111063963566275) (lf 8486511180285328752694) (lf 111063963566275) (lf 111063963566275)) (node (lf 1008928926708973774) (lf 7674692289463813898254) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3309873) (lf 6936768495413189017636) (lf 3309873) (lf 3309873))) (node (node (lf 8486322021408760414342) (lf 113261912113206) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 9298167932724164952142) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407143297191) (lf 7231970434992514236436) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473755) (lf 7674728336952530599984) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646737) (lf 15301910628) (lf 8117504250012521594950) (lf 1646737)) (node (lf 3557187619) (lf 8264952087519248678956) (lf 3557187619) (lf 3557187619)) (node (lf 12544200349672429731860) (lf 7010438364923710062604) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 663601) (lf 8117423158830949711894) (lf 663601) (lf 663601))) (node (node (lf 10403111059) (lf 1008906381149601846) (lf 10403111059) (lf 10403111059)) (node (lf 1548349) (lf 7896026217641687826484) (lf 1548349) (lf 1548349)) (node (lf 53332555817037) (lf 6789095451536813932558) (lf 53332555817037) (lf 53332555817037)) (node (lf 1024097) (lf 8560280126788628873242) (lf 1024097) (lf 1024097))) (node (node (lf 6375563287) (lf 1135033558995271782) (lf 6375563287) (lf 6375563287)) (node (lf 98531217821732469624815622) (lf 8265069188806141919290) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332555735073) (lf 8117504219226196017166) (lf 53332555735073) (lf 53332555735073)) (node (lf 3391803) (lf 6789194543922755797030) (lf 3391803) (lf 3391803))) (node (node (lf 12416524455) (lf 125356808634426) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 1117018059967332436) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899561) (lf 7969930269934786052116) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506535) (lf 7010609525898806263864) (lf 3506535) (lf 3506535))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 7674701321951836094524) (lf 1204359)) (node (lf 24741897609229) (lf 126457662455886) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858267791) (lf 9150593986731289870426) (lf 114912858267791) (lf 114912858267791)) (node (lf 1941707) (lf 6789122477532624715798) (lf 1941707) (lf 1941707))) (node (node (lf 9887797105876965343236) (lf 1135001673023848492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 31339772698647) (lf 9371972904725949218860) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761685827734) (lf 8191147079233580695564) (lf 118761685827734) (lf 118761685827734)) (node (lf 8523800663) (lf 6789122479731647971354) (lf 8523800663) (lf 8523800663))) (node (node (lf 1253401) (lf 1008918475643289676) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9371927873127721943092) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 8560009904213916385294) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 7969840204539308245024) (lf 3195157) (lf 3195157))) (node (node (lf 11208532131) (lf 12214255662) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1135019264605585484) (lf 7047094345) (lf 7047094345)) (node (lf 1013430876934635680) (lf 8117261028144852451348) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457357) (lf 8560172046994641551398) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1613957) (lf 3441023) (lf 8560262131081817030716) (lf 1613957)) (node (lf 103915460010125) (lf 138552827412566) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 693632414584619022) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315497005) (lf 7305658333195195957270) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 119852807602181) (lf 1187857) (lf 1187857)) (node (lf 11511025036863824265240) (lf 1117004865827602478) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123709622509721) (lf 6051198666989325418510) (lf 123709622509721) (lf 123709622509721)) (node (lf 136904835801273) (lf 8117360110635189665818) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877013) (lf 126452763508820) (lf 14563877013) (lf 14563877013)) (node (lf 12685090977) (lf 8265069186607118663734) (lf 12685090977) (lf 12685090977)) (node (lf 8523604055) (lf 7674638246268285353998) (lf 8523604055) (lf 8523604055)) (node (lf 3162411) (lf 8560181050895361425440) (lf 3162411) (lf 3162411))) (node (node (lf 8412526040113757855876) (lf 113261777895476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 6107521035) (lf 1135020364117213262) (lf 6107521035) (lf 6107521035)) (node (lf 15638241445) (lf 8117315071340380995604) (lf 15638241445) (lf 15638241445)) (node (lf 3473751) (lf 7674692308155511570480) (lf 3473751) (lf 3473751)))) (node (node (node (lf 598057) (lf 13690830853) (lf 8191345265104976052286) (lf 598057)) (node (lf 91277957943850287122169870) (lf 139653278580836) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322158224) (lf 5682236762817187397644) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523735087) (lf 8191183113528157863958) (lf 8523735087) (lf 8523735087))) (node (node (lf 11879456909) (lf 1026919677798285317) (lf 11879456909) (lf 11879456909)) (node (lf 94905178124558541550665754) (lf 1008926169741606958) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825607806998102042) (lf 6936651389728249266190) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114710238) (lf 8191210137324945391642) (lf 17114710238) (lf 17114710238))) (node (node (lf 2214813719) (lf 1135026961187028997) (lf 2214813719) (lf 2214813719)) (node (lf 55531042086981) (lf 9298185933928534933558) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 7674701296663068655630) (lf 1843297) (lf 1843297)) (node (lf 3473717) (lf 8117396144929766834212) (lf 3473717) (lf 3473717))) (node (node (lf 2751782949) (lf 123157516910646) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947140) (lf 9298276019115222040654) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130857387475110) (lf 8191201126827155750932) (lf 130857387475110) (lf 130857387475110)) (node (lf 3318163) (lf 8560172052492199690288) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793767374980) (lf 16643981317) (lf 8117540284307098763344) (lf 7379454317793767374980)) (node (lf 33538661834773) (lf 9150404810258172526636) (lf 33538661834773) (lf 33538661834773)) (node (lf 1761367) (lf 5903651734897633214476) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 8191237156723686408214) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 1035927978913873974) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723570810925) (lf 8043618184630142189620) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725718605901) (lf 7305604285601620901902) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 6936714450018637217824) (lf 3227907) (lf 3227907))) (node (node (lf 4228046863) (lf 11543101484) (lf 4228046863) (lf 4228046863)) (node (lf 127008023044291) (lf 9150566947541339553850) (lf 127008023044291) (lf 127008023044291)) (node (lf 6510223393) (lf 8191327224318187470862) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 8560081975002093977638) (lf 3522875) (lf 3522875))) (node (node (lf 15637749925) (lf 139650460008506) (lf 15637749925) (lf 15637749925)) (node (lf 8707854109071898132620) (lf 1135033558256894036) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150634525732254580904) (lf 8560262109091584475156) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3441003) (lf 8191201146618365050936) (lf 3441003) (lf 3441003)))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 8560145035292481929272) (lf 155655)) (node (lf 3154485291) (lf 123158993305676) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 9298140915524447191126) (lf 44535523106831) (lf 44535523106831)) (node (lf 893003) (lf 6789095455934860443670) (lf 893003) (lf 893003))) (node (node (lf 10403029131) (lf 16912539772) (lf 8191345279398627213400) (lf 10403029131)) (node (lf 33538661720085) (lf 9150503889449974857772) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106488855) (lf 8117288045344570212364) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072825) (lf 7969930271034297679894) (lf 2072825) (lf 2072825))) (node (node (lf 98966046916740) (lf 1135007170716205110) (lf 98966046916740) (lf 98966046916740)) (node (lf 12685058221) (lf 8265060178308352278580) (lf 12685058221) (lf 12685058221)) (node (lf 12839492374438441812044) (lf 8559982882616152113166) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 3211529) (lf 7010555469509138186272) (lf 3211529) (lf 3211529))) (node (node (lf 10551960982613844508686) (lf 113261241024556) (lf 10551960982613844508686) (lf 10551960982613844508686)) (node (lf 8486466157489772093574) (lf 9298185936127558189114) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123710025179297) (lf 5903633724897170210836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227973) (lf 8560118003799113007142) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3219847) (lf 7674728343549600366652) (lf 1335443)) (node (lf 90673421238059478307651620) (lf 14630469716) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609439694991) (lf 9298194960918998990938) (lf 122609439694991) (lf 122609439694991)) (node (lf 130857723052202) (lf 7969714098252183502870) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 774698310208405636) (lf 102263507337262) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 93696104730989123407855638) (lf 98961684070446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882133) (lf 8191210129628363997196) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 7969714100451206758426) (lf 2039929) (lf 2039929))) (node (node (lf 3825410069) (lf 1144026463994478597) (lf 3825410069) (lf 3825410069)) (node (lf 17114325179) (lf 9298185932829023305780) (lf 17114325179) (lf 17114325179)) (node (lf 6510338135) (lf 8191093037137563779086) (lf 6510338135) (lf 6510338135)) (node (lf 3490079) (lf 7969849211738563002400) (lf 3490079) (lf 3490079))) (node (node (lf 55528894308389) (lf 14362001454) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 9150566957436944203852) (lf 15638012103) (lf 15638012103)) (node (lf 1876069) (lf 7674566191972782178324) (lf 1876069) (lf 1876069)) (node (lf 3457359) (lf 8191327237512327004198) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1171591) (lf 9060073477) (lf 8117450202418946539582) (lf 1171591)) (node (lf 8707655931444491223180) (lf 136354072559706) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 101553310987325458780586000) (lf 990869991602225166) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 15906480301) (lf 6936768487716607623190) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214731789) (lf 125351036829701) (lf 2214731789) (lf 2214731789)) (node (lf 12416639129) (lf 1135020364117164078) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570696) (lf 7231790287708884205582) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1007675) (lf 8117396139432208695322) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 139646433132549) (lf 1269787) (lf 1269787)) (node (lf 104466222547104) (lf 1135007169977679926) (lf 104466222547104) (lf 104466222547104)) (node (lf 123710025162959) (lf 7010591488410552565774) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359023) (lf 8117540257918819696672) (lf 3359023) (lf 3359023))) (node (node (lf 88859811120682653817520134) (lf 125356405981236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 8265123242996786741326) (lf 14698537163) (lf 14698537163)) (node (lf 57731273252903) (lf 8191147083631627206676) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227993) (lf 7305766433879904206896) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1646727) (lf 1089620) (lf 8191291225207982391364) (lf 1646727)) (node (lf 3288703017) (lf 139654620758136) (lf 3288703017) (lf 3288703017)) (node (lf 48933972369429) (lf 8559928838321111941132) (lf 48933972369429) (lf 48933972369429)) (node (lf 139654017630414) (lf 7969840199041750106134) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1204243) (lf 100061195714565) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 1144037459110920238) (lf 103916399583387) (lf 103916399583387)) (node (lf 122060556427466) (lf 7969669057857863204878) (lf 122060556427466) (lf 122060556427466)) (node (lf 1040509) (lf 7969930273233320935450) (lf 1040509) (lf 1040509))) (node (node (lf 4228128791) (lf 1117018060974129252) (lf 4228128791) (lf 4228128791)) (node (lf 8412634141899923931268) (lf 9372062982216054931510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338137) (lf 7305793436785970806798) (lf 6510338137) (lf 6510338137)) (node (lf 3473719) (lf 8191210142822503530532) (lf 3473719) (lf 3473719))) (node (node (lf 3825541157) (lf 139650191573046) (lf 3825541157) (lf 3825541157)) (node (lf 112713566560397) (lf 1035947767908483156) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032805) (lf 8191210134026410508308) (lf 8121032805) (lf 8121032805)) (node (lf 3457381) (lf 8191291214212866113584) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548899) (lf 3539313) (lf 7969930289725995352120) (lf 548899)) (node (lf 11611234467) (lf 138552156323916) (lf 11611234467) (lf 11611234467)) (node (lf 100949364644900102929465358) (lf 9371972927815693402198) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909387) (lf 7305604289999667413014) (lf 909387) (lf 909387))) (node (node (lf 11476787339) (lf 17046757502) (lf 11476787339) (lf 11476787339)) (node (lf 12416622741) (lf 1144008871808499756) (lf 12416622741) (lf 12416622741)) (node (lf 103367511432038389123694614) (lf 7231862344203410636812) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072757) (lf 8117540252421261557782) (lf 2072757) (lf 2072757))) (node (node (lf 118207768879251) (lf 963872583764852794) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 8486430114392524308532) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 6936696425724523053070) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326217) (lf 8117360113933724549152) (lf 3326217) (lf 3326217))) (node (node (lf 1297089471455625232) (lf 123156845821996) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5436416071) (lf 927853679062138956) (lf 5436416071) (lf 5436416071)) (node (lf 123709890896033) (lf 6936651393026784149524) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 7674701309857208188966) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106501) (lf 3441021) (lf 7969885255928744820796) (lf 106501)) (node (lf 97318390292621) (lf 16643981396) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 9298185957018279116896) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 893005) (lf 6789140491931134230550) (lf 893005) (lf 893005))) (node (node (lf 1171471) (lf 113258757996590) (lf 1171471) (lf 1171471)) (node (lf 105015642742935) (lf 1008906378532012078) (lf 105015642742935) (lf 105015642742935)) (node (lf 103971162662587912732344344) (lf 8560226075896518934540) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121032793) (lf 6936714446720102334490) (lf 8121032793) (lf 8121032793))) (node (node (lf 5973155865) (lf 1026933971449659397) (lf 5973155865) (lf 5973155865)) (node (lf 12819341497) (lf 9150422830154240180278) (lf 12819341497) (lf 12819341497)) (node (lf 69825364451415) (lf 8117315068041846112270) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 7305793446681575456800) (lf 3277089) (lf 3277089))) (node (node (lf 95119098552483) (lf 15435874350) (lf 95119098552483) (lf 95119098552483)) (node (lf 14564335817) (lf 9298167931624653324364) (lf 14564335817) (lf 14564335817)) (node (lf 13134568226422340206628) (lf 6125057704176870785044) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3375445) (lf 8560289140584953397286) (lf 3375445) (lf 3375445)))) (node (node (node (lf 139269) (lf 1105966) (lf 7969930293024530235454) (lf 139269)) (node (lf 34637904994343) (lf 126458870415456) (lf 34637904994343) (lf 34637904994343)) (node (lf 123709085573265) (lf 990888681689284656) (lf 123709085573265) (lf 123709085573265)) (node (lf 1040495) (lf 8117360108436166410262) (lf 1040495) (lf 1040495))) (node (node (lf 5436088337) (lf 136348368306222) (lf 5436088337) (lf 5436088337)) (node (lf 16711622837) (lf 125351037141038) (lf 16711622837) (lf 16711622837)) (node (lf 9150593986187843141784) (lf 8559955861018387841038) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 16980353213) (lf 7674692296060883664922) (lf 16980353213) (lf 16980353213))) (node (node (lf 120409073868947) (lf 1035945570965700694) (lf 120409073868947) (lf 120409073868947)) (node (lf 97322144410151951708749891) (lf 8265123229802647207990) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 140202699612375) (lf 8191183109130111352846) (lf 140202699612375) (lf 140202699612375)) (node (lf 3506479) (lf 8560289137286418513952) (lf 3506479) (lf 3506479))) (node (node (lf 127005875298467) (lf 139650057355316) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 8412724217184495861838) (lf 1679437) (lf 1679437)) (node (lf 131407277777095) (lf 8117396136133673811988) (lf 131407277777095) (lf 131407277777095)) (node (lf 3359067) (lf 8191210149419573297200) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646725) (lf 14630838362) (lf 8191345268403510935620) (lf 1646725)) (node (lf 97318323159184) (lf 6862999537914772619308) (lf 97318323159184) (lf 97318323159184)) (node (lf 48933972254741) (lf 8191020978444014092300) (lf 48933972254741) (lf 48933972254741)) (node (lf 860241) (lf 7231979443291280621590) (lf 860241) (lf 860241))) (node (node (lf 5570207763) (lf 981884780365135877) (lf 5570207763) (lf 5570207763)) (node (lf 855787295844155546) (lf 1135043453861691438) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122060489179290) (lf 5903651735997144842254) (lf 122060489179290) (lf 122060489179290)) (node (lf 1040481) (lf 8117540254620284813338) (lf 1040481) (lf 1040481))) (node (node (lf 6375858209) (lf 1117019160351539302) (lf 6375858209) (lf 6375858209)) (node (lf 56630687948871) (lf 9150503897146556252218) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510321753) (lf 8191246159524894654478) (lf 6510321753) (lf 6510321753)) (node (lf 3277113) (lf 8191327236412815376420) (lf 3277113) (lf 3277113))) (node (node (lf 7046897705) (lf 117660227125306) (lf 7046897705) (lf 7046897705)) (node (lf 130306960662733) (lf 1117015860944044116) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915977) (lf 8560172037099036901396) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408231) (lf 8191345257408394657840) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3473779) (lf 8191345261806441168952) (lf 1335429)) (node (lf 837764100167843978) (lf 119860592590926) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 122609573945547) (lf 9372081014206750490710) (lf 122609573945547) (lf 122609573945547)) (node (lf 614443) (lf 8191048005539336503318) (lf 614443) (lf 614443))) (node (node (lf 1155085) (lf 1008900883457245228) (lf 1155085) (lf 1155085)) (node (lf 34638441930791) (lf 9371927868729675431980) (lf 34638441930791) (lf 34638441930791)) (node (lf 122609976533143) (lf 7231916387398939181068) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 8560280124589605617686) (lf 8121147479) (lf 8121147479))) (node (node (lf 963853893275631750) (lf 1135009369000722437) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228341807) (lf 9371909858729212428340) (lf 4228341807) (lf 4228341807)) (node (lf 1135030266232520908) (lf 7969714093854136991758) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3260685) (lf 7231952427191074488352) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 138550008840236) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 9298086866831360507980) (lf 5973286981) (lf 5973286981)) (node (lf 1013431976714764448) (lf 8191029990041315360788) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375437) (lf 8560145025396877279270) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1155205) (lf 3359103) (lf 8560226102284798001212) (lf 1155205)) (node (lf 103915728511117) (lf 123159664394326) (lf 103915728511117) (lf 103915728511117)) (node (lf 8781650092566125265038) (lf 9372063007504822370404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315693613) (lf 8191093041535610290198) (lf 7315693613) (lf 7315693613))) (node (node (lf 927820697673220230) (lf 117653515911173) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 104465886920854) (lf 1135009369000722478) (lf 104465886920854) (lf 104465886920854)) (node (lf 103972048137830297449857048) (lf 5534689832924518449166) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712016089) (lf 6936768489915630878746) (lf 16712016089) (lf 16712016089))) (node (node (lf 14563877015) (lf 117653516222469) (lf 14563877015) (lf 14563877015)) (node (lf 12819308705) (lf 9150503894947532996662) (lf 12819308705) (lf 12819308705)) (node (lf 8523604059) (lf 7010555459613533536270) (lf 8523604059) (lf 8523604059)) (node (lf 3227943) (lf 7674737335355692335136) (lf 3227943) (lf 3227943))) (node (node (lf 8412490009117514285188) (lf 100067638165556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5302231115) (lf 9372062994310682837068) (lf 5302231115) (lf 5302231115)) (node (lf 130307766132933) (lf 8117306064141126238228) (lf 130307766132933) (lf 130307766132933)) (node (lf 3490133) (lf 8191183127821809025072) (lf 3490133) (lf 3490133)))) (node (node (node (lf 335889) (lf 12214919222) (lf 8117540274411494113342) (lf 335889)) (node (lf 34637770711055) (lf 126459138850916) (lf 34637770711055) (lf 34637770711055)) (node (lf 8265082710607389065360) (lf 972891875365814352) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7449927759) (lf 7010591492808599076886) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456911) (lf 138547525812270) (lf 11879456911) (lf 11879456911)) (node (lf 1531963) (lf 981902372551442478) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 6124994650483552600078) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 69826975227999) (lf 7674701303260138422298) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 119859250946194) (lf 1008926172224684122) (lf 119859250946194) (lf 119859250946194)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 1144037465621479638) (lf 8117414147233648443406) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3375413) (lf 8191147092427720228900) (lf 3375413) (lf 3375413))) (node (node (lf 1035927981128999046) (lf 12214501430) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 51132727140365) (lf 9298185947122674466894) (lf 51132727140365) (lf 51132727140365)) (node (lf 130857454854342) (lf 7674692292762348781588) (lf 130857454854342) (lf 130857454854342)) (node (lf 3490139) (lf 7969876242132420296752) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1384601) (lf 15435874309) (lf 8191327255104513048646) (lf 1384601)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 12544182333624451366932) (lf 7674521151578461880332) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 13577299093589848621104) (lf 8191210135125922136086) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 46732801122323) (lf 1026920777309929477) (lf 46732801122323) (lf 46732801122323)) (node (lf 33539064504365) (lf 8264961099116549947444) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057755) (lf 6936669404126758780942) (lf 68725987057755) (lf 68725987057755)) (node (lf 991329) (lf 8560289133987883630618) (lf 991329) (lf 991329))) (node (node (lf 4228079631) (lf 1135043453861691397) (lf 4228079631) (lf 4228079631)) (node (lf 98531217821735768226848774) (lf 9150512904345811009594) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510321697) (lf 8191291195521168441358) (lf 6510321697) (lf 6510321697)) (node (lf 3440955) (lf 6936768496512700645414) (lf 3440955) (lf 3440955))) (node (node (lf 15637749927) (lf 126456320278586) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898132676) (lf 1135032458745249876) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117020816129425608) (lf 8191291198819703324692) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3539303) (lf 7674692312553558081592) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 7969849227131725791292) (lf 1597575)) (node (lf 33538393350181) (lf 136353267253326) (lf 33538393350181) (lf 33538393350181)) (node (lf 131406606508239) (lf 9298167939321234718810) (lf 131406606508239) (lf 131406606508239)) (node (lf 1941675) (lf 6936696430122569564182) (lf 1941675) (lf 1941675))) (node (node (lf 81000834017446539126980612) (lf 1144008871808172037) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508519) (lf 9150620983040286703660) (lf 65424767508519) (lf 65424767508519)) (node (lf 999917878962077846) (lf 8560081960708442816524) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 8523800631) (lf 6936696432321592819738) (lf 8523800631) (lf 8523800631))) (node (node (lf 1677910037) (lf 1026932874152804428) (lf 1677910037) (lf 1677910037)) (node (lf 69823216672815) (lf 8486511179185817124916) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 6936714440123032567822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277077) (lf 8117414157129253093408) (lf 3277077) (lf 3277077))) (node (node (lf 11476967587) (lf 12482723886) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 1144026463994544204) (lf 7047159881) (lf 7047159881)) (node (lf 827491) (lf 8191048004439824875540) (lf 827491) (lf 827491)) (node (lf 3490125) (lf 8117459196424061763622) (lf 3490125) (lf 3490125)))) (node (node (node (lf 122887) (lf 3473791) (lf 8191345264005464424508) (lf 122887)) (node (lf 130304812884133) (lf 139652339056726) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465229) (lf 693632416195231758) (lf 5436465229) (lf 5436465229)) (node (lf 15906676941) (lf 7674593214670058078230) (lf 15906676941) (lf 15906676941))) (node (node (lf 1140973581) (lf 119855693643822) (lf 1140973581) (lf 1140973581)) (node (lf 11511308765289750265880) (lf 1135019264605519918) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 136903762043081) (lf 6124985643284297842702) (lf 136903762043081) (lf 136903762043081)) (node (lf 136904768684216) (lf 8191147086930162090010) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12416458905) (lf 126452897726548) (lf 12416458905) (lf 12416458905)) (node (lf 12685025441) (lf 9150512902146787754038) (lf 12685025441) (lf 12685025441)) (node (lf 8523604047) (lf 8117360104038119899150) (lf 8523604047) (lf 8523604047)) (node (lf 3375405) (lf 7969930276531855818784) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 12080283700) (lf 1368103) (lf 1368103)) (node (lf 13893214411) (lf 1144027563506171982) (lf 13893214411) (lf 13893214411)) (node (lf 128108474179749) (lf 6789194534027151147028) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490135) (lf 8117414165925346115632) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79791760605869320014184452) (lf 13691297868) (lf 8560280146579838173246) (lf 79791760605869320014184452)) (node (lf 91277957943850287122137102) (lf 136354877866086) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1008921229187940496) (lf 5903597691702104670220) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449731119) (lf 8560117995003019984918) (lf 7449731119) (lf 7449731119))) (node (node (lf 14026940557) (lf 1026919680013271092) (lf 14026940557) (lf 14026940557)) (node (lf 94905178124558541550600218) (lf 1117012562409111598) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 122610379350219) (lf 7010438366023221690382) (lf 122610379350219) (lf 122610379350219)) (node (lf 17114710206) (lf 8560145018799807512602) (lf 17114710206) (lf 17114710206))) (node (node (lf 2214813711) (lf 1135026961791287386) (lf 2214813711) (lf 2214813711)) (node (lf 97926090784102505085681668) (lf 9371972910223507357750) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332690051161) (lf 7969849201842958352398) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522869) (lf 7010609514903689986084) (lf 3522869) (lf 3522869))) (node (node (lf 3288670247) (lf 125356540198966) (lf 3288670247) (lf 3288670247)) (node (lf 100344827939109294114947084) (lf 9372081009808703979598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1908841) (lf 7231979442191768993812) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8191246178216592326704) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006739467) (lf 16644087928) (lf 8191327260602071187536) (lf 1006739467)) (node (lf 29140480991253) (lf 8043618180232095678508) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232775721031) (lf 7674539165976971395084) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 8560172038198548529174) (lf 811091) (lf 811091))) (node (node (lf 10182981059645284720644) (lf 1116992772072472630) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12685107381) (lf 8264979113515059462196) (lf 12685107381) (lf 12685107381)) (node (lf 53332555767885) (lf 7674539167076483022862) (lf 53332555767885) (lf 53332555767885)) (node (lf 3416479) (lf 8117306070738196004896) (lf 3416479) (lf 3416479))) (node (node (lf 6375530511) (lf 98967589650476) (lf 6375530511) (lf 6375530511)) (node (lf 127008023109831) (lf 9298140900131284402234) (lf 127008023109831) (lf 127008023109831)) (node (lf 123710025212121) (lf 8191345238716696985614) (lf 123710025212121) (lf 123710025212121)) (node (lf 3350935) (lf 6936804525309719674918) (lf 3350935) (lf 3350935))) (node (node (lf 12416589993) (lf 113263388508236) (lf 12416589993) (lf 12416589993)) (node (lf 8707854107422429315212) (lf 1144040757645852756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117020816129196200) (lf 8191345242015231868948) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3457387) (lf 8560136028093227171896) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 548871) (lf 3408241) (lf 7674728341350577111096) (lf 548871)) (node (lf 3959791659) (lf 125358016593996) (lf 3959791659) (lf 3959791659)) (node (lf 52232238784527) (lf 9371927891819419615318) (lf 52232238784527) (lf 52232238784527)) (node (lf 892971) (lf 6936669408524805292054) (lf 892971) (lf 892971))) (node (node (lf 11476770955) (lf 17046683653) (lf 8560280160873489334360) (lf 11476770955)) (node (lf 11363464596172608782372) (lf 9371864818334892130348) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 52232641372183) (lf 8191075021639542636556) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040037) (lf 8117504223624242528278) (lf 2040037) (lf 2040037))) (node (node (lf 98966248267908) (lf 927843786745823290) (lf 98966248267908) (lf 98966248267908)) (node (lf 16980091061) (lf 8486421107193269551156) (lf 16980091061) (lf 16980091061)) (node (lf 123709890977997) (lf 6125039686479826386958) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913))) (node (node (lf 10551960982613844475918) (lf 11543412780) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 8486466157489704943750) (lf 9298194943326812946490) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123710025113761) (lf 6051207677487115059220) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260741) (lf 7010609516003201613862) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597587) (lf 3375485) (lf 7969876248729490063420) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 15033172052) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122609439662223) (lf 9298276025712291807322) (lf 122609439662223) (lf 122609439662223)) (node (lf 1941613) (lf 8117288050842128351254) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 112159112134702) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93696104730988573316399126) (lf 981883680853491758) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526963769431) (lf 8560172032700990390284) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147481) (lf 8117288053041151606810) (lf 8121147481) (lf 8121147481))) (node (node (lf 5972893717) (lf 1144026463994478599) (lf 5972893717) (lf 5972893717)) (node (lf 17114325175) (lf 9298194940028278063156) (lf 17114325175) (lf 17114325175)) (node (lf 6510338127) (lf 8560027918612425900046) (lf 6510338127) (lf 6510338127)) (node (lf 3522847) (lf 8117423164328507850784) (lf 3522847) (lf 3522847))) (node (node (lf 55528894341157) (lf 14630469678) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027399365) (lf 9298140910026889052236) (lf 14027399365) (lf 14027399365)) (node (lf 59930430971941) (lf 8117288049742616723476) (lf 59930430971941) (lf 59930430971941)) (node (lf 3490127) (lf 8560262118987189125158) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1237127) (lf 100064618266629) (lf 8560172060188781084734) (lf 1237127)) (node (lf 8707709976289488486540) (lf 138553095848026) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 936830092997951508) (lf 114912858317001) (lf 114912858317001)) (node (lf 1135037413527748780) (lf 7010555464011580047382) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 3288473613) (lf 125353251864622) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 1144027563506122798) (lf 16711622839) (lf 16711622839)) (node (lf 1008925627905540248) (lf 7674512145478718750734) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 8191183115727181119514) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 981902372551442437) (lf 6107389979) (lf 6107389979)) (node (lf 104465954111648) (lf 1144014369366638646) (lf 104465954111648) (lf 104465954111648)) (node (lf 140202833862871) (lf 7305739393590442262542) (lf 140202833862871) (lf 140202833862871)) (node (lf 3408175) (lf 8191327234213792120864) (lf 3408175) (lf 3408175))) (node (node (lf 88859811120685952419553286) (lf 126455917625396) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13893197963) (lf 9150566958536455831630) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798918) (lf 8560081965106489327636) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277145) (lf 7674701315354766327856) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1187973) (lf 1106004) (lf 8560226106682844512324) (lf 1187973)) (node (lf 11215841098488869093392) (lf 139654889193596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 51132995624981) (lf 5903624713299868942348) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449944145) (lf 8117414151631694954518) (lf 7449944145) (lf 7449944145))) (node (node (lf 1543675923) (lf 100064484294710) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 1144039658134208558) (lf 105015911211163) (lf 105015911211163)) (node (lf 122060556427418) (lf 8117243010447808053262) (lf 122060556427418) (lf 122060556427418)) (node (lf 8523849825) (lf 8117504225823265783834) (lf 8523849825) (lf 8523849825))) (node (node (lf 6375612439) (lf 1135032458745249797) (lf 6375612439) (lf 6375612439)) (node (lf 1026930679425286276) (lf 9372080996614564446262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 53332690018337) (lf 7674728318260832927758) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 7674728330355460833316) (lf 3522871) (lf 3522871))) (node (node (lf 7046766629) (lf 112162668904506) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301381) (lf 1117012562409111636) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047258185) (lf 8560145015501272629268) (lf 7047258185) (lf 7047258185)) (node (lf 3506533) (lf 8117540266714912718896) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 8191291218610912624696) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 139651667968076) (lf 12550774955) (lf 12550774955)) (node (lf 100949364644900102929432590) (lf 9298194958719975735382) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 909355) (lf 7674539171474529533974) (lf 909355) (lf 909355))) (node (node (lf 13624270987) (lf 819749699107340332) (lf 13624270987) (lf 13624270987)) (node (lf 12148056213) (lf 9371909854331165917228) (lf 12148056213) (lf 12148056213)) (node (lf 122610110881991) (lf 8191093036038052151308) (lf 122610110881991) (lf 122610110881991)) (node (lf 1876149) (lf 8191327228716233981974) (lf 1876149) (lf 1876149))) (node (node (lf 118209782161559) (lf 1008908580038639674) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576148527) (lf 9298086853637220974644) (lf 34638576148527) (lf 34638576148527)) (node (lf 1135030266232520908) (lf 7010483402019495477262) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3178765) (lf 8191147090228696973344) (lf 3178765) (lf 3178765))) (node (node (lf 15100813465) (lf 125355869110316) (lf 15100813465) (lf 15100813465)) (node (lf 5973286983) (lf 8265069198701746569292) (lf 5973286983) (lf 5973286983)) (node (lf 123709622460577) (lf 7010438369321756573716) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227975) (lf 7969849215037097885734) (lf 3227975) (lf 3227975)))) (node (node (node (lf 172037) (lf 3473789) (lf 8191246184813662093372) (lf 172037)) (node (lf 103915460059301) (lf 16912449620) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191291231262545068174) (lf 9150621011627589025888) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 892973) (lf 6936714444521079078934) (lf 892973) (lf 892973))) (node (node (lf 5301985295) (lf 5637521413) (lf 5301985295) (lf 5301985295)) (node (lf 104465954168998) (lf 1116992771199516718) (lf 104465954168998) (lf 104465954168998)) (node (lf 103972048137830297584173080) (lf 8191327223218675843084) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 8121032761) (lf 8191093043734633545754) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268893333) (lf 1035941173053407310) (lf 10268893333) (lf 10268893333)) (node (lf 12819341489) (lf 9297996782744185028662) (lf 12819341489) (lf 12819341489)) (node (lf 6376087639) (lf 8191102044336818536462) (lf 6376087639) (lf 6376087639)) (node (lf 3359011) (lf 7674728328156437577760) (lf 3359011) (lf 3359011))) (node (node (lf 125905692565667) (lf 16643981358) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 9371972922318135263308) (lf 15638077641) (lf 15638077641)) (node (lf 107598382910851810972958756) (lf 6493992585651732906004) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3391829) (lf 6936804530807277813808) (lf 3391829) (lf 3391829)))) (node (node (node (lf 204805) (lf 12080685108) (lf 8117504245614475083838) (lf 204805)) (node (lf 26941189316623) (lf 136354475212896) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085556937) (lf 990893079735795768) (lf 123709085556937) (lf 123709085556937)) (node (lf 909391) (lf 8191147084731138834454) (lf 909391) (lf 909391))) (node (node (lf 5436219409) (lf 136348502523950) (lf 5436219409) (lf 5436219409)) (node (lf 16711622825) (lf 136347495596078) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867454455960) (lf 5682272792713718054926) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 139104060407996) (lf 7969840201240773361690) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 120409073868939) (lf 1135024762163740677) (lf 120409073868939) (lf 120409073868939)) (node (lf 13356277955) (lf 9150566945342316298294) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612367) (lf 8560117990604973473806) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522863) (lf 7010510435711887654948) (lf 3522863) (lf 3522863))) (node (node (lf 819747502366670982) (lf 102266795671606) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 8486511193479468286030) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777063) (lf 8560117993903508357140) (lf 131407277777063) (lf 131407277777063)) (node (lf 3391835) (lf 8560145030894435418160) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1253521) (lf 15033475168) (lf 8560280149878373056580) (lf 1253521)) (node (lf 3691421747) (lf 810742496564248620) (lf 3691421747) (lf 3691421747)) (node (lf 51132995510293) (lf 5682272791614206427148) (lf 51132995510293) (lf 51132995510293)) (node (lf 860209) (lf 7674701301061115166742) (lf 860209) (lf 860209))) (node (node (lf 10134659219) (lf 981884783385329718) (lf 10134659219) (lf 10134659219)) (node (lf 103366643761306) (lf 1144052852273938478) (lf 103366643761306) (lf 103366643761306)) (node (lf 1810525) (lf 6051225688587089690638) (lf 1810525) (lf 1810525)) (node (lf 1024121) (lf 8191327230915257237530) (lf 1024121) (lf 1024121))) (node (node (lf 1812127759) (lf 1117019160485757030) (lf 1812127759) (lf 1812127759)) (node (lf 98530627489893313900199942) (lf 9298077849736501100602) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332555800609) (lf 8560181040999756775438) (lf 53332555800609) (lf 53332555800609)) (node (lf 3309881) (lf 8560280132286187012132) (lf 3309881) (lf 3309881))) (node (node (lf 11342766245) (lf 119859250413626) (lf 11342766245) (lf 11342766245)) (node (lf 121510062301325) (lf 1135030259721961556) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915945) (lf 8117459186528457113620) (lf 136904835915945) (lf 136904835915945)) (node (lf 3424615) (lf 8560280138883256778800) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 8560280143281303289912) (lf 1597573)) (node (lf 1417261) (lf 123159127523406) (lf 1417261) (lf 1417261)) (node (lf 114912858300559) (lf 8412724223781565628506) (lf 114912858300559) (lf 114912858300559)) (node (lf 109412288176133264657432618) (lf 8559982887014198624278) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 42334217707533) (lf 1026915279751708679) (lf 42334217707533) (lf 42334217707533)) (node (lf 34638441930775) (lf 9298167914032467279916) (lf 34638441930775) (lf 34638441930775)) (node (lf 122060287959238) (lf 7674638245168773726220) (lf 122060287959238) (lf 122060287959238)) (node (lf 8121147447) (lf 8560289131788860375062) (lf 8121147447) (lf 8121147447))) (node (node (lf 963870386017198214) (lf 1135009369605242938) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 69823216705583) (lf 8265123228703135580212) (lf 69823216705583) (lf 69823216705583)) (node (lf 138553297944780) (lf 8117288046444081840142) (lf 138553297944780) (lf 138553297944780)) (node (lf 3293453) (lf 8191183119025716002848) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 139649520484396) (lf 2886000675) (lf 2886000675)) (node (lf 7047028805) (lf 981896874993287244) (lf 7047028805) (lf 7047028805)) (node (lf 1013431976714698912) (lf 5903651739295679725588) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3391821) (lf 7674728331454972461094) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1220741) (lf 3383707) (lf 8117540273311982485564) (lf 1220741)) (node (lf 130304812916909) (lf 126458199326806) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092016033906830) (lf 9372081032898448162936) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389501005) (lf 6936723451720333836310) (lf 8389501005) (lf 8389501005))) (node (node (lf 113259362508934) (lf 117656670355502) (lf 113259362508934) (lf 113259362508934)) (node (lf 1515577) (lf 112155823800366) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 5682263785514463297550) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712016057) (lf 7010555466210603302938) (lf 16712016057) (lf 16712016057))) (node (node (lf 10805780629) (lf 119852807913477) (lf 10805780629) (lf 10805780629)) (node (lf 12819243169) (lf 9298077847537477845046) (lf 12819243169) (lf 12819243169)) (node (lf 69825364418639) (lf 7231916388498450808846) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260711) (lf 7969885240535582031904) (lf 3260711) (lf 3260711))) (node (node (lf 8412526037914533249156) (lf 102266661453876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6107537483) (lf 9372081008709192351820) (lf 6107537483) (lf 6107537483)) (node (lf 130307766132901) (lf 6789149498030877360148) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408215) (lf 8560118009296671146032) (lf 3408215) (lf 3408215)))) (node (node (node (lf 335897) (lf 12483338298) (lf 8191327250706466537534) (lf 335897)) (node (lf 91276186993368266130636814) (lf 136354743648356) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 941365585509941392) (lf 999917872787210328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7449927727) (lf 7674674279463350894614) (lf 7449927727) (lf 7449927727))) (node (node (lf 14026940559) (lf 98961684070405) (lf 14026940559) (lf 14026940559)) (node (lf 34638710399003) (lf 1117010363385823278) (lf 34638710399003) (lf 34638710399003)) (node (lf 104576584825608357357895706) (lf 6493929531958414721038) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457101795695841518534718) (lf 7969849208440028119066) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 119859250946186) (lf 1026940568519524357) (lf 119859250946186) (lf 119859250946186)) (node (lf 55531042021443) (lf 9298167919530025418806) (lf 55531042021443) (lf 55531042021443)) (node (lf 1144037465621446862) (lf 8191201123528620867598) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3391797) (lf 7010591500505180471332) (lf 3391797) (lf 3391797))) (node (node (lf 1035927981061849222) (lf 117659958689846) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 9150621001731984375886) (lf 51132458639373) (lf 51132458639373)) (node (lf 130857454854310) (lf 7969840197942238478356) (lf 130857454854310) (lf 130857454854310)) (node (lf 3539291) (lf 8117450194722365145136) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1646745) (lf 15436128358) (lf 8560280150977884684358) (lf 1646745)) (node (lf 1482805) (lf 9297969755648862617644) (lf 1482805) (lf 1482805)) (node (lf 12544200348022960848916) (lf 8191029985643268849676) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 974947) (lf 8560145016600784257046) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 1026920779659116598) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860085) (lf 9297978767246163886132) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 7010456380421731205134) (lf 51133398294605) (lf 51133398294605)) (node (lf 1729451534465302624) (lf 6493992592248802672672) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 6375563279) (lf 1135043454465704056) (lf 6375563279) (lf 6375563279)) (node (lf 118211393167559) (lf 9298086856935755857978) (lf 118211393167559) (lf 118211393167559)) (node (lf 6510288977) (lf 8560226076996030562318) (lf 6510288977) (lf 6510288977)) (node (lf 3473723) (lf 8117360117232259432486) (lf 3473723) (lf 3473723))) (node (node (lf 11879653541) (lf 136351925076026) (lf 11879653541) (lf 11879653541)) (node (lf 8117504253868195217548) (lf 1144039658134208596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1117020816129425576) (lf 8560226080294565445652) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3359083) (lf 7969840217733447778360) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 8117423179721670639676) (lf 1204363)) (node (lf 26941055082509) (lf 138552290541646) (lf 26941055082509) (lf 26941055082509)) (node (lf 122609573945487) (lf 9298185953719744233562) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958091) (lf 7010483406417541988374) (lf 1958091) (lf 1958091))) (node (node (lf 9887797121270329483268) (lf 1144008871808172039) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 34638307581975) (lf 9372062976718496792620) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060220711062) (lf 8191183108030599725068) (lf 122060220711062) (lf 122060220711062)) (node (lf 7986798679) (lf 7010483408616565243930) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797335) (lf 1035940073407561804) (lf 2214797335) (lf 2214797335)) (node (lf 8523341879) (lf 9298167918430513791028) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701915) (lf 7010501416418004992014) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293461) (lf 8191201133424225517600) (lf 3293461) (lf 3293461))) (node (node (lf 11476983971) (lf 13690830894) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 8265105227498765598796) (lf 13490512069) (lf 13490512069)) (node (lf 843875) (lf 6051252713483388846100) (lf 843875) (lf 843875)) (node (lf 3359055) (lf 8117504232420335550502) (lf 3359055) (lf 3359055)))) (node (node (node (lf 188423) (lf 3506559) (lf 8560280145480326545468) (lf 188423)) (node (lf 130303739076749) (lf 123159932829786) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 936826794463068174) (lf 6510223439) (lf 6510223439)) (node (lf 15906676909) (lf 8117315072439892623382) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214731791) (lf 119855827861550) (lf 2214731791) (lf 2214731791)) (node (lf 11511308765289616048152) (lf 981897974504865838) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136903762043033) (lf 6789068429939049660430) (lf 136903762043033) (lf 136903762043033)) (node (lf 1024123) (lf 8560081968405024210970) (lf 1024123) (lf 1024123))) (node (node (lf 14563942553) (lf 136347495596037) (lf 14563942553) (lf 14563942553)) (node (lf 12416589985) (lf 9298086854736732602422) (lf 12416589985) (lf 12416589985)) (node (lf 123710025195735) (lf 8191147080333092323342) (lf 123710025195735) (lf 123710025195735)) (node (lf 3440941) (lf 8117504229121800667168) (lf 3440941) (lf 3440941))) (node (node (lf 56628003282983) (lf 117659824472116) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698520779) (lf 9150548944137946316878) (lf 14698520779) (lf 14698520779)) (node (lf 1062977070777794724) (lf 6936768486617095995412) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3539287) (lf 8191201142220318539824) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1187975) (lf 13825515598) (lf 7674737355146901635140) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 138553901154406) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 6493893502061884063756) (lf 5839167571) (lf 5839167571)) (node (lf 17114718439) (lf 7010609507207108591638) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879587985) (lf 837769595174993974) (lf 11879587985) (lf 11879587985)) (node (lf 94905178115550791936065562) (lf 1135026961187029038) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610379350171) (lf 7231799294908138962958) (lf 122610379350171) (lf 122610379350171)) (node (lf 17114579134) (lf 8117450182627737239578) (lf 17114579134) (lf 17114579134))) (node (node (lf 4228128795) (lf 1035951068658057312) (lf 4228128795) (lf 4228128795)) (node (lf 97926681079912863791333380) (lf 9150620988537844842550) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338141) (lf 8117423154432903200782) (lf 6510338141) (lf 6510338141)) (node (lf 3359031) (lf 7674692301558441803812) (lf 3359031) (lf 3359031))) (node (node (lf 3825541159) (lf 126456051843126) (lf 3825541159) (lf 3825541159)) (node (lf 100344827939107644646129676) (lf 1135024762163740756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7047274597) (lf 7674701299961603538964) (lf 7047274597) (lf 7047274597)) (node (lf 3375461) (lf 8560181059691454447664) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1812045835) (lf 16644104312) (lf 8191345275000580702288) (lf 1812045835)) (node (lf 33538930286629) (lf 8264979109117012951084) (lf 33538930286629) (lf 33538930286629)) (node (lf 65427317923927) (lf 8191048000041778364428) (lf 65427317923927) (lf 65427317923927)) (node (lf 811059) (lf 8117459187627968741398) (lf 811059) (lf 811059))) (node (node (lf 810731505810817156) (lf 1116992772206690358) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685107373) (lf 9297996781644673400884) (lf 12685107373) (lf 12685107373)) (node (lf 68725987057749) (lf 7969687072256372719630) (lf 68725987057749) (lf 68725987057749)) (node (lf 3514795) (lf 8560027928508030550048) (lf 3514795) (lf 3514795))) (node (node (lf 6375858199) (lf 100067101294636) (lf 6375858199) (lf 6375858199)) (node (lf 7896134315035445444742) (lf 9150593969139103825978) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123710025212113) (lf 8560280120191559106574) (lf 123710025212113) (lf 123710025212113)) (node (lf 3547567) (lf 7010591501604692099110) (lf 3547567) (lf 3547567))) (node (node (lf 15637815465) (lf 13690896460) (lf 15637815465) (lf 15637815465)) (node (lf 8707854109071898083468) (lf 1135043453861691476) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1117020815994978472) (lf 8560280123490093989908) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3506539) (lf 7674701319752812838968) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155659) (lf 3457393) (lf 7674737348549831868472) (lf 155659)) (node (lf 3959808043) (lf 126457528238156) (lf 3959808043) (lf 3959808043)) (node (lf 52232104501263) (lf 9298167937122211463254) (lf 52232104501263) (lf 52232104501263)) (node (lf 909411) (lf 7010456384819777716246) (lf 909411) (lf 909411))) (node (node (lf 13624254603) (lf 17046741118) (lf 8560289168072744091736) (lf 13624254603)) (node (lf 11363464596172608782356) (lf 1116987273641623596) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 103367511432038939215151174) (lf 8560009903114404757516) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2039989) (lf 8191291199919214952470) (lf 2039989) (lf 2039989))) (node (node (lf 1237015) (lf 102260219002885) (lf 1237015) (lf 1237015)) (node (lf 16980091053) (lf 9298077846437966217268) (lf 16980091053) (lf 16980091053)) (node (lf 139103322218715) (lf 6493974567954688507918) (lf 139103322218715) (lf 139103322218715)) (node (lf 3260681) (lf 7305703374689027883040) (lf 3260681) (lf 3260681))) (node (node (lf 10551960982613441822734) (lf 117659287601196) (lf 10551960982613441822734) (lf 10551960982613441822734)) (node (lf 1646665) (lf 9298276008120105762874) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 6124994653782087483412) (lf 123709890961617) (lf 123709890961617)) (node (lf 3342661) (lf 8117414160427787976742) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597603) (lf 3391869) (lf 8117450201319434911804) (lf 1597603)) (node (lf 97318390292645) (lf 15301640276) (lf 97318390292645) (lf 97318390292645)) (node (lf 131405532684431) (lf 9372063002007264231514) (lf 131405532684431) (lf 131405532684431)) (node (lf 893029) (lf 8191075027137100775446) (lf 893029) (lf 893029))) (node (node (lf 918828891447050372) (lf 113254932529157) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015777091735) (lf 1008905279020367918) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769429) (lf 7969930265536739541004) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295481) (lf 8191075029336124031002) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3825475609) (lf 963883575726948357) (lf 3825475609) (lf 3825475609)) (node (lf 140200551866551) (lf 9372080995515052818484) (lf 140200551866551) (lf 140200551866551)) (node (lf 8523620447) (lf 6936723447322287325198) (lf 8523620447) (lf 8523620447)) (node (lf 3211553) (lf 8191210140623480274976) (lf 3211553) (lf 3211553))) (node (node (lf 88253503491431971867082756) (lf 15033172014) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270277) (lf 8412724216084984234060) (lf 14564270277) (lf 14564270277)) (node (lf 57731139018789) (lf 8191075026037589147668) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539279) (lf 8191345251910836518950) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1368199) (lf 376837) (lf 8117459209618201296958) (lf 1368199)) (node (lf 8707709974640019669132) (lf 139652607492186) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 999881587292880918) (lf 123709085573325) (lf 123709085573325)) (node (lf 1957999) (lf 7674638250666331865110) (lf 1957999) (lf 1957999))) (node (node (lf 5435957261) (lf 126452763508782) (lf 5435957261) (lf 5435957261)) (node (lf 136901614297257) (lf 119852807913518) (lf 136901614297257) (lf 136901614297257)) (node (lf 1117015867454570648) (lf 8117234003248553295886) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8389369917) (lf 8560117997202043240474) (lf 8389369917) (lf 8389369917))) (node (node (lf 50031738707987) (lf 1008923973201428566) (lf 50031738707987) (lf 50031738707987)) (node (lf 103366442483872) (lf 8265105215404137693238) (lf 103366442483872) (lf 103366442483872)) (node (lf 140202833862863) (lf 7674674275065304383502) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440943) (lf 8191345248612301635616) (lf 3440943) (lf 3440943))) (node (node (lf 127004935774371) (lf 136351522422836) (lf 127004935774371) (lf 127004935774371)) (node (lf 14698504387) (lf 9298140911126400680014) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563847118798886) (lf 7010591491709087449108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293529) (lf 7969849220534656024624) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1253509) (lf 14362402902) (lf 8191327254005001420868) (lf 1253509)) (node (lf 11879686313) (lf 1135001672419229740) (lf 11879686313) (lf 11879686313)) (node (lf 51133264076869) (lf 6051198665889813790732) (lf 51133264076869) (lf 51133264076869)) (node (lf 909393) (lf 8191201127926667378710) (lf 909393) (lf 909393))) (node (node (lf 1812111379) (lf 963870381587218437) (lf 1812111379) (lf 1812111379)) (node (lf 104466222637226) (lf 1117019159478976558) (lf 104466222637226) (lf 104466222637226)) (node (lf 999920078253801626) (lf 8191029986742780477454) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1040505) (lf 8191291202118238208026) (lf 1040505) (lf 1040505))) (node (node (lf 4228128783) (lf 1135032459349426276) (lf 4228128783) (lf 4228128783)) (node (lf 1026932878649892996) (lf 7600977394952135344186) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510338129) (lf 8191237152325639897102) (lf 6510338129) (lf 6510338129)) (node (lf 3211577) (lf 8117450188125295378468) (lf 3211577) (lf 3211577))) (node (node (lf 3825606697) (lf 113262180548666) (lf 3825606697) (lf 3825606697)) (node (lf 130306155323589) (lf 1135026961187029076) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738633) (lf 7674728321559367811092) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539301) (lf 8191327243009885143088) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 8191327247407931654200) (lf 1138821)) (node (lf 12550758563) (lf 13825114190) (lf 12550758563) (lf 12550758563)) (node (lf 100949364644899552838074382) (lf 9298276023513268551766) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 811083) (lf 7969687076654419230742) (lf 811083) (lf 811083))) (node (node (lf 11476885643) (lf 918828887084204039) (lf 11476885643) (lf 11476885643)) (node (lf 846777897163456660) (lf 8265123224305089069100) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610110881943) (lf 7010510422517748121612) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817079) (lf 8560262110191096102934) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782145171) (lf 1026922976333217797) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341815) (lf 1135006070466052148) (lf 4228341815) (lf 4228341815)) (node (lf 123160135155916) (lf 7231844330904412749838) (lf 123160135155916) (lf 123160135155916)) (node (lf 3195149) (lf 8560081971703559094304) (lf 3195149) (lf 3195149))) (node (node (lf 15100813457) (lf 126455380754476) (lf 15100813457) (lf 15100813457)) (node (lf 7047028807) (lf 8412643151291691417676) (lf 7047028807) (lf 7047028807)) (node (lf 1013431976714764496) (lf 7674521155976508391444) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260743) (lf 8117423167627042734118) (lf 3260743) (lf 3260743)))) (node (node (node (lf 303109) (lf 3506557) (lf 7969930291925018607676) (lf 303109)) (node (lf 97318390243469) (lf 17046683732) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781587041621250719886) (lf 9298194964217533874272) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8389501029) (lf 7010501420816051503126) (lf 8389501029) (lf 8389501029))) (node (node (lf 81605370723237347941498886) (lf 8926167086) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 104465954168982) (lf 1135007169977434158) (lf 104465954168982) (lf 104465954168982)) (node (lf 103972048106303450790821912) (lf 8191345237617185357836) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 8120901689) (lf 8117315074638915878938) (lf 8120901689) (lf 8120901689))) (node (node (lf 10805780631) (lf 1135020364117164037) (lf 10805780631) (lf 10805780631)) (node (lf 12819341473) (lf 9371783759039157452854) (lf 12819341473) (lf 12819341473)) (node (lf 69825364451407) (lf 8560036925811680657422) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 8117450185926272122912) (lf 3195173) (lf 3195173))) (node (node (lf 125905692598437) (lf 16912449582) (lf 125905692598437) (lf 125905692598437)) (node (lf 15638143177) (lf 9150621000632472748108) (lf 15638143177) (lf 15638143177)) (node (lf 13134550210374361710628) (lf 7010501419716539875348) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3424597) (lf 7231952435987167510576) (lf 3424597) (lf 3424597)))) (node (node (node (lf 335877) (lf 12080701492) (lf 8191291221909447508030) (lf 335877)) (node (lf 34637904994319) (lf 138553498501216) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 936856481277018180) (lf 123709085556881) (lf 123709085556881)) (node (lf 909359) (lf 8560081966206000955414) (lf 909359) (lf 909359))) (node (node (lf 9731956877) (lf 138546786975749) (lf 9731956877) (lf 9731956877)) (node (lf 16711622809) (lf 138546787287086) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 5903633721598635327502) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 8117414153830718210074) (lf 2089087) (lf 2089087))) (node (node (lf 102264984453258) (lf 1135024762768031830) (lf 102264984453258) (lf 102264984453258)) (node (lf 13624729795) (lf 9298140897932261146678) (lf 13624729795) (lf 13624729795)) (node (lf 140202699579599) (lf 7010609502809062080526) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260721) (lf 6789194542823244169252) (lf 3260721) (lf 3260721))) (node (node (lf 1035920284480454790) (lf 112162400469046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132727140421) (lf 9150593980134220103758) (lf 51132727140421) (lf 51132727140421)) (node (lf 128108608413863) (lf 7010609506107596963860) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440987) (lf 7305793455477668479024) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1384593) (lf 15033491552) (lf 8560289157077627813956) (lf 1384593)) (node (lf 3959857203) (lf 8043591158634331406380) (lf 3959857203) (lf 3959857203)) (node (lf 12544200349672429731908) (lf 5903633720499123699724) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 7047094321) (lf 7969849206241004863510) (lf 7047094321) (lf 7047094321))) (node (node (lf 10403094675) (lf 1008906381015384118) (lf 10403094675) (lf 10403094675)) (node (lf 104466155389082) (lf 7600878312461798129716) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332555817045) (lf 6493947546356924235790) (lf 53332555817045) (lf 53332555817045)) (node (lf 8389599329) (lf 8191345245313766752282) (lf 8389599329) (lf 8389599329))) (node (node (lf 4228079639) (lf 1135033558861054054) (lf 4228079639) (lf 4228079639)) (node (lf 98531217785703672605851654) (lf 9371864826031473524794) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321745) (lf 7969930266636251168782) (lf 6510321745) (lf 6510321745)) (node (lf 3359035) (lf 8560289139485441769508) (lf 3359035) (lf 3359035))) (node (node (lf 11879653543) (lf 123157785346106) (lf 11879653543) (lf 11879653543)) (node (lf 130306155323533) (lf 1144037459110920276) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 8191246162823429537812) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457383) (lf 8560289146082511536176) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138823) (lf 3539315) (lf 8560289150480558047288) (lf 1138823)) (node (lf 33538124898341) (lf 125358150811726) (lf 33538124898341) (lf 33538124898341)) (node (lf 122609573945543) (lf 8486511200076538052698) (lf 122609573945543) (lf 122609573945543)) (node (lf 1958125) (lf 6493974572352735019030) (lf 1958125) (lf 1958125))) (node (node (lf 9887652990688889487364) (lf 1116987274514333740) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 65425170178103) (lf 9371954890327439704108) (lf 65425170178103) (lf 65425170178103)) (node (lf 122060287959190) (lf 8117360102938608271372) (lf 122060287959190) (lf 122060287959190)) (node (lf 8523800679) (lf 6493974574551758274586) (lf 8523800679) (lf 8523800679))) (node (node (lf 963870385950048390) (lf 927853682350473292) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341883) (lf 9298140896832749518900) (lf 8523341883) (lf 8523341883)) (node (lf 138553499295948) (lf 8191075022739054264334) (lf 138553499295948) (lf 138553499295948)) (node (lf 3244303) (lf 8560118000500578123808) (lf 3244303) (lf 3244303))) (node (node (lf 87650737709102135901454371) (lf 12080021550) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5973352521) (lf 1008918473160163404) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976446263456) (lf 7674539170375017906196) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440973) (lf 8117450189224807006246) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1351813) (lf 3408255) (lf 8191327249606954909756) (lf 1351813)) (node (lf 130304007577741) (lf 136353804124246) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 675618016075104270) (lf 1712209) (lf 1712209)) (node (lf 8389500973) (lf 7010510428015306260502) (lf 8389500973) (lf 8389500973))) (node (node (lf 113259295359110) (lf 117656804573230) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524279136309) (lf 1008918473160097838) (lf 66524279136309) (lf 66524279136309)) (node (lf 136904298930391) (lf 5903624714399380570126) (lf 136904298930391) (lf 136904298930391)) (node (lf 16711884985) (lf 7674638252865355120666) (lf 16711884985) (lf 16711884985))) (node (node (lf 12416393365) (lf 125351037140997) (lf 12416393365) (lf 12416393365)) (node (lf 12685090993) (lf 9371864823832450269238) (lf 12685090993) (lf 12685090993)) (node (lf 6376054863) (lf 7305703364793423233038) (lf 6376054863) (lf 6376054863)) (node (lf 3309863) (lf 8117459193125526880288) (lf 3309863) (lf 3309863))) (node (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107553867) (lf 963883575726997582) (lf 6107553867) (lf 6107553867)) (node (lf 15638241477) (lf 7010510426915794632724) (lf 15638241477) (lf 15638241477)) (node (lf 3424599) (lf 7010609521500759752752) (lf 3424599) (lf 3424599)))) (node (node (node (lf 598041) (lf 12483354682) (lf 8560262132181328658494) (lf 598041)) (node (lf 91277957943850287122169894) (lf 138553766936676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1008921229322190992) (lf 5534662810227242549260) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8523735119) (lf 8117396137233185439766) (lf 8523735119) (lf 8523735119))) (node (node (lf 10805715085) (lf 963869285229969460) (lf 10805715085) (lf 10805715085)) (node (lf 94905178124558541550665770) (lf 1135024762163740718) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584816600607743361050) (lf 6789077437138304417806) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203773386943) (lf 8117423161029972967450) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 981886983751221386) (lf 1035947770123173978) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 55531042054213) (lf 9371954895824997842998) (lf 55531042054213) (lf 55531042054213)) (node (lf 1144036915530088654) (lf 8560136005003482988558) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3424565) (lf 7674674287159932289060) (lf 3424565) (lf 3424565))) (node (node (lf 1384489) (lf 119858981978166) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 9298194954321929224270) (lf 59928551661581) (lf 59928551661581)) (node (lf 127558852591782) (lf 8117414150532183326740) (lf 127558852591782) (lf 127558852591782)) (node (lf 3277149) (lf 8191237171017337569328) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1646761) (lf 15436144742) (lf 8560289158177139441734) (lf 1646761)) (node (lf 33538661834789) (lf 9371756731943835041836) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544200349672429617172) (lf 8559964867118130970636) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 974931) (lf 7674728322658879438870) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 1035927978779656246) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 68723570860077) (lf 9371765743541136310324) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718605909) (lf 7231817309306648477710) (lf 68725718605909) (lf 68725718605909)) (node (lf 3162371) (lf 6789140497428692369440) (lf 3162371) (lf 3162371))) (node (node (lf 6375858203) (lf 1144052852273938437) (lf 6375858203) (lf 6375858203)) (node (lf 118211393151171) (lf 9298122885732774887482) (lf 118211393151171) (lf 118211393151171)) (node (lf 6510288929) (lf 8117540248023215046670) (lf 6510288929) (lf 6510288929)) (node (lf 3506491) (lf 8191147093527231856678) (lf 3506491) (lf 3506491))) (node (node (lf 12416524453) (lf 138550948364346) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 1117019159478976596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1049465172316979368) (lf 8191327227616722354196) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3391851) (lf 8117414170323392626744) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 8191210156016643063868) (lf 1335435)) (node (lf 33538393350157) (lf 139651802185806) (lf 33538393350157) (lf 33538393350157)) (node (lf 131405666967695) (lf 9371972930014716657754) (lf 131405666967695) (lf 131405666967695)) (node (lf 1958059) (lf 7231844335302459260950) (lf 1958059) (lf 1958059))) (node (node (lf 112711552835723) (lf 100064484048942) (lf 112711552835723) (lf 112711552835723)) (node (lf 65425170161703) (lf 9372080991117006307372) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777753) (lf 7010609501709550452748) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 7231844337501482516506) (lf 7986798647) (lf 7986798647))) (node (node (lf 3825410071) (lf 1135019264605519877) (lf 3825410071) (lf 3825410071)) (node (lf 8523341871) (lf 9371954894725486215220) (lf 8523341871) (lf 8523341871)) (node (lf 6510338139) (lf 7674584203072756809742) (lf 6510338139) (lf 6510338139)) (node (lf 3326229) (lf 8560136014899087638560) (lf 3326229) (lf 3326229))) (node (node (lf 93469629776035) (lf 13825065006) (lf 93469629776035) (lf 93469629776035)) (node (lf 14027399367) (lf 9150548943038434689100) (lf 14027399367) (lf 14027399367)) (node (lf 811075) (lf 6789122476433113088020) (lf 811075) (lf 811075)) (node (lf 3408207) (lf 8191291208715307974694) (lf 3408207) (lf 3408207)))) (node (node (node (lf 319495) (lf 3539327) (lf 7674728344649111994430) (lf 319495)) (node (lf 6936768500368374268044) (lf 125358956118106) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223437) (lf 936826796073680910) (lf 6510223437) (lf 6510223437)) (node (lf 16980484301) (lf 8191102048734865047574) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473615) (lf 123154228576302) (lf 3288473615) (lf 3288473615)) (node (lf 12416639157) (lf 1035941170838618158) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930377) (lf 6936642382528994508814) (lf 136904298930377) (lf 136904298930377)) (node (lf 1040507) (lf 6936804518712649908250) (lf 1040507) (lf 1040507))) (node (node (lf 14564139161) (lf 138546787287045) (lf 14564139161) (lf 14564139161)) (node (lf 104466222612656) (lf 1008906378532257846) (lf 104466222612656) (lf 104466222612656)) (node (lf 123710025195727) (lf 8560081961807954444302) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457325) (lf 8191291205416773091360) (lf 3457325) (lf 3457325))) (node (node (lf 56628540203047) (lf 119858847760436) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 9298122896727891165262) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 7674638249566820237332) (lf 1892455) (lf 1892455)) (node (lf 3178841) (lf 8560136023695180660784) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253511) (lf 13825531982) (lf 8117459212916736180292) (lf 1253511)) (node (lf 1450033) (lf 139653412798566) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 6936615359831718608908) (lf 6107603027) (lf 6107603027)) (node (lf 16040911055) (lf 7305757412386998288406) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027071633) (lf 927841584031383557) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124557991190806554) (lf 1117015860944044078) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733373595) (lf 7305586271203111387150) (lf 121510733373595) (lf 121510733373595)) (node (lf 140203706269886) (lf 8560172040397571784730) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375612443) (lf 1135030260326170720) (lf 6375612443) (lf 6375612443)) (node (lf 125907840344261) (lf 9298194941127789690934) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690051105) (lf 8191210130727875624974) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408183) (lf 8117414159328276348964) (lf 3408183) (lf 3408183))) (node (node (lf 7046766631) (lf 136351656640566) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301387) (lf 1144031961552699476) (lf 121510062301387) (lf 121510062301387)) (node (lf 66527500755045) (lf 7969849205141493235732) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391845) (lf 7969930285327948841008) (lf 3391845) (lf 3391845)))) (node (node (node (lf 2885787659) (lf 16912523388) (lf 8560280156475442823248) (lf 2885787659)) (node (lf 33538930286613) (lf 9371783753541599313964) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 6493974566855176880140) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 8191246163922941165590) (lf 679987) (lf 679987))) (node (node (lf 83572884127876) (lf 1135007169977434117) (lf 83572884127876) (lf 83572884127876)) (node (lf 16980091067) (lf 9371783757939645825076) (lf 16980091067) (lf 16980091067)) (node (lf 68725987057741) (lf 8117261024846317568014) (lf 68725987057741) (lf 68725987057741)) (node (lf 3547567) (lf 7010510433512864399392) (lf 3547567) (lf 3547567))) (node (node (lf 6375858191) (lf 102266124582956) (lf 6375858191) (lf 6375858191)) (node (lf 8486430125394151096454) (lf 9298167921729048674362) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123710025212065) (lf 8560289127390813863950) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359043) (lf 7674674288259443916838) (lf 3359043) (lf 3359043))) (node (node (lf 15637881001) (lf 117661435084876) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 1144050653250650196) (lf 1695823) (lf 1695823)) (node (lf 893027) (lf 5903651740395191353366) (lf 893027) (lf 893027)) (node (lf 3539307) (lf 8117423177522647384120) (lf 3539307) (lf 3539307)))))))
set_option maxRecDepth 524288 in
private def p29154 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45a08ac045022902d602180b48163010c05840b3808602ca054c0330151040601a8100822301140884105806a04120d8c037036106e601b81b8836b00dc0da41b7806e06da1b1c03906c50d8601c836086cb00e41b2436780720d9a208c043082146ae35e91aaa34b1af48d2508f8072423a8e1c2f7028a1dbc84651c18646054a8dfc31f0a72468a37bc6f7001946f606690eea377460c12e51b98162022c8dbc08d0c4546d62a08152a36713740a94fa18cda19c47d04bed824a00c45f651b1882615f422947a58ca2171a2fac6bf0cae102c36a85f50f49104606a841523590d3e208834f06fd46be2098556a35b023405951ab8d821b0c5bd51a98c66069411151a78a4e14cc60d51a58d821afc61451a38caa1a5c36a42c9876610e420542c785920b1a8d0c2c9021a0ac277dcf2f0b4e3bea8cfc59922eb12fc8ba5199a332282a8cece9f004603c40e782b2858f0b1c03c4def9be633242018dee9d3f011402382b29a1f343c70f816d1d3d466e7528e2502da34528ccca2d09ea29128cbc59d0caa1a7c0df85c6a32b048c87751938eb21cfe404873ea3230edc8485099840e4262114c2290c45463e12f8256a31b118429584d28f4720243d14bed88d62fb28c5c6c3040e0c3416b51898b1a06428c3c2850fc71f8c4048758a30b1f8440f873ca3071d243ba50bfa17e1a028c0c5430b2d444e32a869f037e444c12d4743906a1d0a8bfc2c506420ab28bec8090fc545ee32885c48e0b2064382805aa2f31f8440f882aa2ef04c403c5175898201e2407c829101e1a025f6cbed01f2439e3e0871990461c6253fd175031529f617a8a7c94ef29dc17a8a7e97db0e4c2594be180b6025c8b7870297571ca40c54ba589e62e925d0cbe10a022e825d2c4f909ee2e5a5cccba517322eac27a8bec973313bc2788b98974b306c5d284fb17cd1c3e873870e8ec3207c3b04811903e2044340475590521d523e1c8190f8545d63e188190e5145ce3f78774a2e31a7424391090b891ea63d4916f90461c3a8b6c13d01ba01e28b5c0df00f145a617a8a568e0f12cc02d87070f89459e06a807882ab04fc03c415382aa00740a95165840a0bdc16d516385660ab40788131022545860f081a6a2bf198436f515d8d8209cc0a290a709a61de63bc877d0fa9456e32e86daa29b1a848a647b7903e1eda3fbc64d087618543fb8408a2b31f6c3d2515781c201e28aac77d0ef1454e3b187ef90121fba8a8d0b310491e7641a879ca2171674885514f81a602ca8a6c1090549452e1b585c4a2930c84177514789da42ba8a2c3bb07e5450e1d48078a28344f417650afa15e1b3289fc70700b544f631084e8a2771ca43b4c8190ed144e60fc85fa8fef1fdc414879ea26f1f1c3b6c7d90ed944d62308488a267173c2fc5131866e0ab23fdc7fb0c29209e28384e28df71bec4135125a24a1eda3e5c8350f9544be108814d05d944b6038912b80ea0642894c0f1022d131e25084888987130c03a84c6a24f0c8c36e5125903e20e21e2c3c5078200a22e4c59d0b911fd632f837b0bb11f4e0c682c306811c0638087f50c291bf637e87d2a24720a43e651218122052c1e3802888af115c3e6511f804a054288ec5dd0b8d446e3f688388f3320243cc51198a1642a286ec64321b9445e22f84f509a14456055842e8e9b18f486e46ff8dfe1d32889c5c722231d1c3f6c81f0fd9443e1038256a21b080c1308256a127424c30a510b86d61722884c7ef10121ee2883c6d521ea095a882c6150fa220243fd5103840e09cc16f51018266044287fc45d090d43f687e87ca906720cc87ec8350f2543ee338866b1fdd43e609590eea1ef1f2c41a88248e9320243a450f58e92202441d50f3816e02d400e806d022543c606880d30689073602381cc94eb29dc3718a74a1df0aec02d876b0e0f200438350ed808e17340e750eb806e07b40cc81b4a1d3011c0f781cca1cf208c39350e580a6013c03e8096a1c700d43438104a1c3174431141b3833206cc34681b09e6706640d94f2d80920d3c1dd837c8417011c10581ce9e573cac1c583891e593cae79983911e55437e86f8f3907123cc286fc38f072a3caa86ec20d0c45436e32f83bb0c4503f607780fc85cb053c0a882e509c2188a86cc0ef026e03f286bc39f082e116286ac049074601e27a0c66d0ce23d02869c0a3014a190c12040a38066028a397c8230e5d3ede199833d06723eda868c04703de074a3c4c8210f11433e2268078a19b0b7c0c387718ee220a4390476f8d7a1dbc3bb87010dfa20943e984d50c061b22865c313015a060a864c2cd059e01e2863c6bf0d360c7436a50c5875a01e2861d0c10d922094380876f101a0b5c3088680a18317fc302868105ae42fe408881f0ee542f60768102a14714fc85150bb80da131285cc79b0c2a1bf43fe50b788ba128424350b589761252859c8350edd115e37d883688a311440388456a163083417e82eaa12f166c3199096a15f186c17350ad8f96117c1ac87010f5611ba855c3bd09d142a631f86cca14f051416f50a58a92428e1e184e2a143152484fc3c309d5427641b909b90521dc284cc26f05ad425e0d285b0a12b051410384d30cfe0b7a849c8290fed4246360845f09ee1342847c34d073a1a141b2508d8d82051416d508b906a20ca2fac6fd107917ce2f980770be9) (ReplayFast.packedGroup 6 0x49da956c327255a4aba95cc2eb0c3e1b6a944c63125114ade389871aa56b0ed41ee52b381e2044a8ced19d039e007c0a852b18406497a957c3270db54ab630f82eea55715d41ec52a980da03fa861c65921854a9e19082e6a54b197c1bd85d2a5470ebc2fe52a1834a16aa94fc61305bd4a7617a880ca5370c8415f82fb06814a6617e9226a52f0b141a0529586460bfc91d52938d222042948c313040e2062947c14505b94a360d28284a517117c269528986b216c2943c6fb0d914a161db865b081d4a0e0df914ca5031d94340527f815a0ecc12e86158dfe185290fc65f243d49f630784d0a4d318dc93447ad8f5a1ed291cc32305f648e436f527b8cae431a93cc6350d9149de084927589461222939c63521ed49c6084836b091549be0968110a4db1a7c935c1bf232e454e8a982a0a4d30be436452678b3a1a7c408526584220baa931c5db0ba949861018700a4bf02b432d8258a4bb05640ae8e6ea4b709cc8a642c9815a196c16452598f76122292bc1090d42131e22e84c6a4ab042489a52538c420912928c1090d42128489a524f82121a8489a524d876e02b432d840aa49709cc16c476f8ede0b62924c1330229491e2309245840e20d2921c3bb0aa149060f881d2a47f01bc0398190a47b185c36d523b8db648e630f82e6a46f06fc7c252358c261362919c06d08b548c61708152a45f3a340b08d78847708ec311522d825e0442915c323244548a631d8364a44f08341735225811602da911c20d2439488604280a2a3870ef48e1521f86f610aa90ec2fb05cd486e32e86d8a24b44942445219a2fa16a290bc3690bb148561a6837ca427056424452118c62128422e84fb241f0d6423783d90f631e643d847bb8f761dfa906c65d07420ebc2e9520b86fa009c0e6520983e60732903c375096a1252902ce9f085d480e35f831704de1b544078836a4031bf43bf517186b245c28ffc089016147f60568d6aa3f703c48fcc131022147de012837ea3eb063c86451f3841a0bb28f8c1ff0bf51d461db84610fd61fc489191590f761364207816d0915121e24387b70f9d1c0e3a88702a3df022405b51ed8bbe444e3189112a02f1abc3559016a39f473c807517189ea45c43ef51eb906e448c3ef50f7a1ee1b228f4c6370d91479e03984bd23cb445c35d51e38112453a8f0c0890165477e078814ea3bb111c1dd842aa3b709bc16f51d98b52475e23787b30fc947561e18826a3a7035405a51b9876e46e484851d18f461f428e7c6ad210d473684d880ca397118427c83b509a1470e28284e2a37f19842a386d8a3731f443d1840aa36307f42fb51a388be46361db84d0a2f709a41338078a2e311bc3d787cea2cb0dfc8b1c025022145860788110a2bb14f4271514b83fa445e34285f6a2270d642d4510d81ba0642883c20705bd440e0fe85faa1e7198436c50d381a602d2216c61d085943361a683808fbf0ed43ef47f787661fda861c6bf220d430636190cca12b0c4c84a50a78d7a430a84cc20523853a7e02191b8908316748b84835861e4572414ce9f22c506ce01b81b2904700cc86946018c024302410c59d2225207e34e914a90331b0c85348178d7e46fa40ac3df23611e962ce87a490271afc8d1480d8d864262404c59d22f5201e35f918c90031b0c8b247ff805e45823fec64f22191fee02290f28fd30c3488147df8d82445a16dc6c305b516a62cd85a881ef00b407b45c58b3a17120d4c02f0351069e01781a686bb00c41ae435b80620d6a04dc02b0135025e0158096813300ac04c409d80560272057c03b015d070e01f81c2838300fc0e040fb805a03ea0e2c03f038903e601680f886df01041b7437180820dc21b6c04106d90dce02083728b8f16742e3479590521e523d6c8290f591f6e41487de8e5b20d4396434b906a0d2a0cbc835032d1e3e41a87e88ebb20d43ae478590021e1239ac8010e691cc640087308e272004389474f90021d3a3c6c8010f1d003640c800c8f0720643c1473390321cca3bec8190f191d963be87648eb71df43ad47418efa1d02392c77d0e491eee3ed87ba8f671f6c3d9479b8fb61e6a391c7db0e451f8640487fa8fb320244034757903e1d5a3d7c81f0f5d1e1e40f87e08ef71dec3c347c98ef61f223c8c77b0f211d463ec87508e6f1f6439b47f98fb221023c0c8230f01082641082088def208437b4681902e1a023bfc8150d011ce640986808e5b203434046158ffe1852385c7fd0c291c263fc861486971dfc1a542098e7208220cbc72d032d016e385805a8e071c2402d46f98e06016a006c6f9001947261ac863107ba024c12381a10b614476324859d22391f3641487cd09b10b5e36182d685bf1b0c16f42d98d860b6216ec6c305b91b2635e86c88dab1afc36a44d58d82135226cc6c109b1134636084d089a71b0426944d78d82135a2d5c59b0b5516be2cd85ae8b5b166c2d645b18b3616c21a7c049069d46b602191aca2030114880514f8086453a8e3c54d22bd43b60f790eca38b07b40e65129808a44a2799c1ed1e65436601a90d881fb00d407e41cf808e073a0e8c04703a1075602381d4870301241c0438580920e121bfc04906fd0df6024837c870701241c141d3808e074a053c033014d029601980a4820700d408140ff806a03fa05bc043016d42f601a90bc822701140894117808a)) (q (ReplayFast.packedGroup 6 0x4fb211fc23f0c3609229f6c13d17314fae26e8510a7d30ea41b253e7827e1ae49f2c3af09914f8e06b80a4a7c3035c05153df869a0e741b053dd874e13129edc0c707a202629ecc3d301314f5e03e8098a7ab07fc03c42bb83ba0aea1adc3cf06b54f4e04080cf01494f461f480a4a79f03b408953cd83f243529e5c3ab0b1a132a9e4c083104542ee07790baa78f004400c8078802f003c00b8078a5f345bc97c53c587aa02629e1c06d00e21332229c3ab01be114a9e0c80f0fd617229dfc65f0ba94ef622384c2a5e304849784087810a021c31153bb891e2e929dcc3ab0266123c2625137896644dc15e52f387524bca9bec1ed26f945a64f8916913852e9609992b29743033c0514b998066035c03c4415882a107c311454f8a9e43ca5cacba517322e8427e84ff17292e965d28b98a33346649dc93bb0a0228029ddca23277313dc27c89fc884310842138622a74b07749d252fb87524bea9dbc57f03214ed6099848f02254ece0789100a763008405950bb827203fa3c6c071217500063c6913f00020db2862c0e121890a2e0e7801f016504de1458136a75f1a2c34481b4a75b090412380d901494eae2d587db8fb61faa9d4c0c301394e9e13f812301ed4e9614982b8a7470a0c97053a181864e7e03e8096a73b0e9c1b2539b825a03b407f52f98e324be29ccc01700ba02929cbc7e10eea0b729cac13502092fc65f885dd17ed4e4e0778102a72317842f18a52a71f42cc3a951d99452177c513484f8c26135a426c63106b2476228dc51b08c2134a425c84d109e01e2424c849109601e29c6ca550bba296a09bc13702094c2e06d930aa71707dc0da538980ea01cc2fb5387875a4e160708458a2670e8c899538387421322899c1f322654e061a68364a6ff0f0c21841d183e207429bec19903613dce1298f72a6f707bc0fe85d6a6f3083c17352098bb248242e953778c86091a7dec0df01c20d0a650cca11ec208747de537581a247fa9b9c3bd0a0a139a9b8c62109d54dbe23084d8a6db0d6499b536b8222126a9b4c3bd09c549ce8e584f924e54d9e191915a903f167440f536582f2342a9b1c12f02254d6e335840892f34d944d7897926af1bb44d64979a6b626949ab89b112f20edc4cf866126c525e64bc9363a6ae26c499dc3230db525e64bc935b134a4d8c4d1846126ae26c430f86610cba267c4d585290d820bb4173868702860c9c4cb84d913324b043e74979a6ae26c49b289af26b626949b189a308c20c8c17d82fd22b64cec4cb897913561a744d089a924d220943e5882b0d821344269860f02862044956826d13314d8e9ab89b126c615144d386f1135e4d969ab929513614d8e9ab912713614d861bd92a526a212742ec910103e64d7e01181cca6bb04c408a535ba6ae26c494a8323135e1bc44d393598a821b729abc6eb134e4d5618293538dc626ba9a8c37b09294d3e3828baaa69b18f412252a785fe4a9a9a5c1cf0559207640e85aaa68b14f48e149a989ee13bc4d385af935e0c1634189ad060a266c94a86e713610c16182868b132e26a436685af0c820bcc4bc49a98d16265c13786c30d1226a44d08305223226741ac86310d0626b49a2859b0a0e269422f872d0fba4c822d7c68b132e09bc34489a913420c1488c899d06b21a0c4d693450b361b343208979040a06942f1934b0fba16ba182c6891352166c34189ad0d16265c4d082f10d964d1418382ff060a25e44cd8633040a06949a587dd0bc616aa9a5c6c321661cb416e845f08ba050c4d289a3269314f4272481b90361ac29a3c1a50e7245f42d553458d2226ac349868f134626c49a1c54524354d063f08738860b0c1417f899704de266a99fc54724354cf619586dca67714642958529136243cc4cf5339a2fa1f4299bc5a907b24cd63cd87e4a667150436c533183f206e2997c3a906cd4cb6136872ca657081416b5145888e4512994c35307f54c9e29e8494a64b04241b58e5ea64704243918180a643178c2d4481d8fb6207298fc5dd0b514c768cb81bf0fe61d94152531b88a2116c06a8434a313037c8c4410b8216125a98cc081019e02c298bc6170c3a0fda98ac5d90bed0ff61fe861907e94c4e10782ec94ff03dc15c876d0e391dee1c4834901f21dec1ad4433826a03fa02cc61b0c420fe202ac3ad08b5014e02c805500a629fc255442d885a10ca988c041007a39fa987c5fb00e6132a986c0e108b54c2e1f6845aa613036c22c530787460e0a982c6170c3a0fe23bdc77b0e3d4c0e03b806f08b14c062ee835c87df0f841f78622a5ff1fbc39c52fd81aa1064059428d83f2008c14685b98b7206d297dc5bb0bf94be607b8007012d4bde23c84c4a5eb03bc07f52f38b760d92978c0e701f14bbe04180a4a5db022c05940af80f602ba8a1c081019e02ca60bc1f503692fa601c914297c7305c5f484f317c5305e27e84f7182d4bae230845d17cd4ba685f880c90371cb440d52e788d203e2972c2a702294b8e1038258a19b0e7486652e18326069a96fc313040e432c3b882daa5bb04e408252db841a0baa96cc13d098a01c40c852d785fe47ca96ac0d701514b4e0978114a5a3034405a52cf8cbe072c2ec52cd8cbe188a965c08302a14b2618f92c78cb21b52962c16d1a194b0e30d82eca58309b493352bf83ca44fa95ec2ff25770c84174527788ba) (ReplayFast.packedGroup 6 0x526aa67d18324bd533636187cf0faa20448aa861105bd0d861d38360a92f13d4a4b475186d61d4440f54cb876e135a882c4f5076a4412a64c54722bd531e7a58d1902f638a2a62c6190c42091aa4dc3bb2935530e0a28a44a98315049b954bf804200940a752758d2649d2a5ec44d06c952ee0128156a92313d4a4854b99e1634ec0b08e4aa96f0ecc1ee5105a20a525aa5acf0d1d2e05c470b54b3a4be528ca58d1230e8952be711817b1a2552b66858e1b02f63c72a55c0f1280152a668a8e2502f63d1aa22d461288a399aa30c16502c2355278ad4611e2a38640bd8d08a8c3518472c816919ad369e6c18da702f632daa53cc8518b605ec63754a594c2178452e54a388be14c4a50c3b709b1527e29887dea93b05a466a549b888e10c29b8d37105d90fc62368dde87c70f8c1f88622a933167434f81bf095152461ac9491292f117ca4b51c9a2fa1e648e45497876a135a043c087014952569a28150a75b4eb40418246a91713d4a4554938e5a1f72a48d3390b61523e06c80a8a91b185c30e83f2a917189c2f1845f06b20ed42d4933909ad52266a98f1b02c2399288fc021223d521e0ac8f0a86f301241bc8028a90b07c40e75483a20a135a902c61f0c424812a40c45f09ad51fea3182ee8b93194c1b587510b9151f6360845f101d51ee9b882eea8f31fbc2e454779fca37042358fd4a8eb081c13981bf0542095ca39c7490ec551c68f780b728df022c176546d878e138aa35c64307f5433e22790ce8c2b0edc30a925ea627518c98953978d864e5aa34c2032351517e957861f28bd454e0df915328cf177c8cb546587460df2a0ac6590a7602b4a0a86d4982f190c9bb8c170489518e00f802302a1504691e86cc950318c43198a80904f1b3430c8826a757189c2ee93ab27811d063a08830a78317748cb52178f461d2432780ad24be097433881bb242e1032995c26f05e64caa98ec7750ee645f43ab85ab0d5a0a128ced19d03a549fe32d927ea61f16749e05137825644da07cc12501f10006020800094ff048c53f47518a621d423fbc62b0fed42563619094a4ef0ebc98751e78d3e4c728e7c6a124ed405e80b91ce83db01d48f341b383da06ca9d1c65d241103ee09180faa2d701148b55207878e50422d0c1d927450a2e069828a85931494164459f8a7e481a1a5c59f0695065e2d08196a8ab0e9c26453cf874651522ddc1f90b754f2e1d691028b7307e42dc53b9827a4f2a096c12d279d4c862c093b8a5f707e497d44538b1a114a970c1d925c14b963139320903f194c40f40af817602ba93dc13125c9475629f91d4974314ec93d47a58d2e1e92404c69710111fa636187e8933725e44cd408181022e829c0c13525e948561ce9380a38b0e7490a434f873e0d3a0ccc19923893cce01b8f32a8c305840b28d4aa8bf0c9c17350f5a1ea497a926c531249951763bc82dca8b7115c36a5459875e13320aac1fb02a9515e0fa81b0895b07f42fe44a9901e1d7c15040578952015c25652ed875613228dbc0d301664bb48db54558b9e0dfa8f0c0d5083a47822ddc5bb03694b9e073812525cd514e06c940ca8a3034c8ff40fb850203eaa27c0df03211c3e387818aa89b036c1f692eea89704f40c85189827a4622a24c41d23a5511e30b861f048151160b48cd8a8874fb407d474f8e9e1caaa01d403147a288c27e8a44a18b07f486254418122023c311543f81c207f4135543d81be116a9e8c0db27a150ee2759439829600a2a1bc635076a13e41ec516b825e45aaa17c6130c1a1e8c3f784090cd61712a13c0d31d3d50961d983d897930e7c1bf4bc197922f042988c04979314dc2968bc884b3193c12c54238b3a19243805407967a151c5aa54058d064b7e34589c6a25750141f943f5a256509ca12912d280648fc2768a3d10de293ca039423285e293427192df03222e641fa80d101be50a4a089305085e4cec2aa52df89da13a40a1813b25bd50d61789433864648ea96fc4ed09c644b491f81890d8e508435d85190a9a269c50a92df0d0a27bc191915b0bed50c6190929887eb44b491f81911732037c1fa542fa25650b63768a4ea8571b845285423a256293c27694272806508c51e43f587ea48a691483f8a8530fd41fc863b2701509ea018a3d149e0ef4a035425a5b2500c2768a3d149e508ea0b94218dc62942a0cc32128155056a0a8182a257506427e912b28371bac532531f8c4e4c7a895c4ed283213f4a018a4509f6282c1de8189282e4b6451c84a12836471c50e912b087a412ca0e8e8302f205bc6b78ee3283f03448f0541d825e4acc274541ba82e28e4291830b064a0c8c4f089f7135e1a8408486c3098e1ed43de909b0e4a1fa40c28143015a139c2a68a1ca8331bc451654178a96138aa0ac7231079504e15f82aea8230084012814f09d1503e06b940d8106028a895c0df22561162a01d40309de13cc516540b858a0abaa04c6e11499501e5128501140541ce6bc907b080641caa02c64301460ff2420c36b0bbe2102a01ca4f09ee2892a00c131054e04429ffd13f0f8a12c29fec42d219a4f7c796865f08614fee03b807309894fe61e993f780f64fda648c0bb19214fde05d8098a7eb064c0e053f3874201e2873c6ab096512be1cf841906f903e607c90e7095d4fc614082bca7df007405853ed8e3a1db415e4249875e))) (q (q (ReplayFast.packedGroup 6 0x53a622f94e8ab631a2c4e5436394b22924506434d869a0d8a94fd09b22464a7aad7c4a517b91f5e31a862f14091e163c287d6a53f4a7c26c55ad878614fc27555a18c3a0feaacac273056e069499582f32b2a1dca5c7c43d087e2e3a8f5d1eb0da9115ead0852f08ad56ae28a8594904f141c41355a98a72300a41fd155107e1ddc37e84610a561b5430584d8ab4f178440f52198e721aac90c55a5aa2220daad1c37b0939568632b852f0da9567e32b85350da9567629f8594846308c409f8592ab0301bc03682d0a5db5364ac042318b264bb42ca4227844e08c43114c9f993e08747ad559ba1d20d1aac5c59d25fe465aabfc7ef232d55ce19483408eff166c1ac877eaa870da420452b184c24ac29a6c20d269954ee0568978a9bb14044f25467815a14ec6af51479036451a8f6c0ad2509473eaa1952c9493166cac5481b90361b9c8f68a490d12519a524c695239e27bc51e8a49134e1b0c139953b2521519e8e7881b06161a54a0189ef147a117c42751cfaae6473aa16c2072b31473e373881b23da50b4373869510360c2c4f78a5114921b0c139859b134e1a2c4e082b722a6292c32e921b2a5a146451991cf08ba1eea8f6c32314a11f6ea3387db23d9495634a84a30a5a495200cc0192afd213e13986c1028a47a4a6e884eab330b5c8a8d1510d9153a68f494e8ab2f14b4aa75263a4c60a82acac7570509564e2ce81bf063212a2abfc05f0201206e40d957f252a50b28e7d1cf146549fe18c859d24fd5646036826a8c7318e4882437786ee0d42ac7c13b0321206e8a3957f103627bc34a958e903750b44f7957f0d1656448ad82730d2a1b0c5198a4b13821174251859d0bc20adc40d5591aa6628f2ac7c6dd2b1b1464aa7558ba9264b929a3c633268d562622f845d1801084e10995878046053aab4c5492ad2428293ec82b104a20443e5927ca8f351e43dc558389d6560c272542ba856293aac2c5e122e71fa48b99196ab070ef428b55818ee61fa2abac20724ff06fc93f5147a28e2762427c84f05bd55a61bd935127661272888d11104b955460df94eeaa9f0c3c13986c308be05148f484d9217f184c30790bf103147a61878273028a53328a3d57523d2117ca1689ef252a0c8495e8a510286269c347954f146614ac8a39569100d553e0d989c1134e50c44c592bd02864a5452892a704020c843448a49228e553c3e8853309a5553e319859b0d8245f4a7e92a12aa2176caa7514785fe451aabad57523d2117c4e0826f2b020c2c19289a714a214cc34794daab0355d44e0826f23d2117cabf86dd22b6269c28c8a4b06261a44a6d557f8dce2942abec135032155d6345942ca3d31b9c8f4957d2aea28f45288a33238e1b748ad845d09461b6c50a85191496191c420557d8dce28f4abc8a50aaf7189c13092a1230b46148d45579864a54ca9f1c08327c555de137828883670c840d95575949255ce344942c8fc7069495087e305114e3e1378205034a0b749c78288aae31f74859956f862e4caa909c539242555b629991eb259155ae19090aeaad31bf441e92c8aacf1904366531d8c664c72ab2c8112ac71f3c268531d84de0bcc99581a52639558616e955fa1661f72aaec2bf0559536e0a286c3252253343b994db09b147a61928a5090030bdc40091e8aab753f43e85559828a13dc846877722aa1bf44189554a9fb0edca7e55578db61b743308550aaab1b243019480aaa7187c1225261876a4982aa8c5df2541553e50a92a5149506cea1882fb057e504c156939b0365505e1de9416aa9b189c3f04a8f85ee2a3aaa5d0b3251d0a2e0f7828aaa930344059554781ba55160f7826aaa871874a9f4801a2a22002aa0c273239e1174a8887b4aa7f152c275553da82e1874a964f039e0639140b08d32aa77117c2cd90beaa73142485455378a5e468aa9ad12324f95446361909b2a21115e22b918c813701ec05d809aaa67152c36e55318a9a43caa97c519243554b62a586d8aa235444407552b815a14dc6bc55298ef24a2aa58d4b124bd549e058842eaa4b357473881611e494ca61d28366a4130514a4b437986f24822049c09326515316a6283faa9c351641d794e0a65b1a5499655238cba174aa90c3a706cd42e685c9424aa3f0d648eb92e4aa3b034474f517188be45c2987c36b261d49d622e9274aa370ef41fc55198a022832949c59d252552f61fc94bd07f5429e13990a6aa2f0e6c9ff55158cbe174aa89c6bd08ba5362a88c6110cfa0b5a853c45d214d543e0a28a46aa1b12dc24b550b820e06ec15955098b4e0d72a83c4f72515520627b9480aa0b13dc523550387321c12740c5dd1d0154061ac9424a9ff05b46bd54fd8cb61f82853c6a1214d53ee02380490bb153e63108242a9ef13dca7954f580ee073aa79c531234553c60568d42a997117ca6547a9837e1ff2221c7a9088553be32485e10d22171aa76c0e701ed53ae016803108e953a60a294a2a9b31674a6c54e788765092332c3590b360ed427a862b22fa1e643f091130cca0f62a72c46b1e854cd699a92b48eff11bc3d9877e836706cc14752b589ea4ad2a71c4b902814b961ac92e4a9c301cc2fe54dfa8ba525aa6ec77309ae536e3078810a9b31a7440852638376498aa6bc7870e11535622f864f040e1b0c3159497220a19d433e94cca9a719742ea54d18cc2) (ReplayFast.packedGroup 6 0x4a22398c7310ed52d4ea3c848a95bf128460742178d0e1a2c53086e30d0e085c50d90b9179e57bc3438c1924b22fac22f84f70cc243cc36d8adf0a320c8c1928b7d248a2d4a92cd1bf2bdd306685c95ef0d0e46fca988c18a4a3198436d4be58a3e4942346c45d094230b210bc2170d0e27d4af195ee842f1a1c4d6868d2bb62f3c31786bd042e57bc2cd8687040e49643788b4117d609ccae68be529fa1dd49485259840e576ca128bce97e31bc4526468da1720ffcaf7868d0d0e496405683132a862fac19294130dba456c2a285f317e21fec6b05543abb62f3c92c8207284b42e431786bd0b365094aad94f6a84b085caf78687284a573452154258d0e293292cc687135948ae2ee881ea1731bc45e74c2d8d8609cc08486a124b12f3e343868b14c12ea608490c08ea31a743a842178d161a1c10b8a6097475784a4f4217842e1a1c5154a9b81c21152385c52d2395085e378870b2bb618bcaf78687042e30645d495310a020d645e794e70c9a10ec1d987970f261e1c3ce91130bb6177454d8c2c842f1a1c10b85011411085eaf791bf0e16576c3178687042e2f145d1864d08760ecc1ac94250f2e1e4c3c3879d2226176c2ee8c211537486ca9185192a85085eaf791bf2bb61a1c2a093332436185c30f861d0c8e13ac5b58a090c5e1af42cd83590876539c85c87970f321e1c416928922261b240d085dd05e2085c9d68a9a96d71a1c50d470babde576c34395f10c5e1af42cd87d10dfa45f43cc86f12bd657dc32683b715721c2c1018207150648ac5b555f1abb61a1ca7b86f12bee57c43ef85192be957de5d491bf172157d687995f38dba0c8c5b955f1828a525c3e8917d0f3257aaaf7c68714c557b6280911322f21b22af5c359222619aca1b55db8d1a576c3438a54abd30ef427553618cbe4d82a58d4b129ed579e3e887a3250911de016803108ed576e37695daabcb0bec17455e386460bec91d55e1a3a24932a2dc52b28b6201aaedc68b0d1a295aaecc3250db9575e29f91c2a3b309844c94ac58c9a193c5624bf1a3b22fc2ae9cce723a6434c74386711c9955ce03a80730bee1aea8fbc3a323ed48461659572843308641ee443988720ecc90852ab8fbe1f443cc83b506b218c49559170ab9f1f7c99c9288ab870e841c055b98112053aadbc3252aad4f561d693d4ab3f176c546559584da203a1bac375085954fe1de953eab1b07bcaa7c19d039955063d1840eaa5f08cca2940fd826a03f2a86c1711cad54268898359266953a624f846b2b6d52962308529231951fe1da87e0a5cb0e54a8452a1841e51fa935c6992b3d461e29e950c951b18cc9504a498602489a232c06f0bf90d8e31992a1034a461a143c6ed08ca0d8c1438a490d2a1a8c13986c314721bcc22e91470a82486c52e94a52ba512a621d90b888cb11941b18287149209cca99952d0616197434686950d4626bc52e94a524d62722232c4a906c60a1c5248a0b14ae1bcc8a38541243629743ed89ae86c7292414394c12bb50a1eaed86e714ca1a2c5468a490d1212a4373869504e61b0c5068a5913960d8c315835925ca0adc3f287e723aa1e6c3ad8a1f050e1194a734a8d9492141c344868b09521b9c34a82730d860bc441386cd0a7a19041878a8d08ba0d8aa60c5410a0e138c888c61d2665292637694e9148a12a450094c10d2a09cc36186f3228e4444518845d14921a2451f54e988be1a54a7494c108be1a54ac684a90d2a09cc361921b140e56e44ce54c18dce291c34a845f298253a627a95b4a98312a43738a0ca5db1a2452c5293aa5a18748ae527d8a02429a90cc6ff0f79302e22e81092b9d2c4e8ac8776951b1b9c6058a8d2b2a2c4a8a9c59b0efe0d64318921889531bb42545091840e533c94e481b88be13dc93e86c90bfe180c40887cf212112a6aed881b22a64bb48a984a922320c1c34495cd061e2624aca8a3e90371a5422f881b0d861a5422f915304e6576488c868905e20c148c5877310224a4c2cd952f14a5454e37686e714ca454c37394c10a12291aa60c63f09521a2436683070dce570a8a9c6e714ca12a434a82b70dce09cc187954f29d2565c28c851f143e28ec8a384470776487c34489b114be454c52c44a98dda53044e494c10952575c4df95c72a72577417885192a8226f2aebd4c12bbd206eaeb881a89535304aef845f0d2a12a4a97d52f2a9d577e37389caabbb0ef428484e289531a5413986c3138a265c2ce81bf2b160c3435684a8a9835304aedc6f31035575e27795b4a9831bb4a6055bb88be13dcada54c18d16575caec92edab7609cc3618a39148a1174a6085410286486c52e92ed135d56ee9a285450a9e1b6490d8647061e56eaaecc6952bb21a542a794e914395766acb8a38abaf1a2c3738a64abab1f3c3ea881122aa184416e55d3ab1626baae8c207299e462aaa0c30f0d2a5502ae7d281054557362a091c2ab970bcc54f55bf80ea56fa3d8c7b107b95726139830f02b20b7aae3c509282d571684d87e8ab8729644ca830f2b2949ae15b926aab830d9c1a850b9876642e2adfc06d08a944462a2854f0dba1b6490d89a514260c2c3239111148156f632e85d52a4606ec1b4825d081a45643a555bb98462f1c56e9111815a554410381bf222156e62f0958aab6f0f6421b8596ab6b0c3c427518b84e6462aad9c20705ad)) (q (ReplayFast.packedGroup 6 0x594e341964faca227d2899c68313ea27a434489f10bb6594c4fc9133093e593caf5c4ed2bd544ce2ed9655226612529b6c63126d95956276868313ea27a434489f113d61174251884d13ca142cb28c6f313dd44ce344868322660e8c4f485fd0d061a24b2989f90bb627d40ff96512c9d594e90d85f2aca313b434489f10b361a0c4fa8217136a141c28589ed13ca1b0422f83b522261f743e5932d09a2273415683250a6627e2af5c5070a1627b4af589e4ac9f1ba44f755e98a2e57a42885061ac9e418c2019060ac9f101c202905cac9b0c0c082564b8dc62f72b24c4671459591e1a4836cac8b03240c5564383fe2fa2b20ca5d145213dc520563f944228a41b58a0e8e9f062c3a78264ac7b28e427b8a30ac770cbc15656398dc62d52b1bc12f03212f8e2a281908ed7117423a4769825e4aca39ac58101be512a255cbe3185e2fe42778c2286af035c0c841a98e6a1daa0d3c0d1032103ee2559543096103ae35682bc801301f4062809680071ca43b487270e5e1c64091802d03c60a0407d80f7057a0ae4001800901d603a434a8705034e06a439686330fba0d5ab1ac631266d58ce1e9809ca5c3088497055cb8de22d5a3b7c1450a3e13cc3b74b8993962c9e53282f513f129de53b8b892b962c9aa3ac69f0caa0c34a3a4bfb89064ffa597cb6515ee0bd45974b4597f606fc5a25631932a27e417b8a64aabf2a34aaf932a8147036400bc017014529de53b82f905ee2bfaaf6c62f2bd958be0f981ceaaa30edcaa8562da1d60ab2b15c3af262958a6038806f0bed5366a6c8772ac4f09bc10281a52352464c14251bd83ce46f27afc27f05023d7ab12d3c32c470eac22c562197de2932b0fc3272bf155ee101957aac3b58742bc857720f158767a185751e7950ae53186ed14c930d661a942b2c371bac526542b8dd250aa61acc350de62fba61aca4d0de230d25f7d14717dd459e1d59166ac33451c526451d8a3a4a2ab0bc02703960dfab0ac4470859576e1e195daac27018c02f84c4ac231974a7d560f80be018c26453cd806e4f32b06c1f10399582e17f8826ac130114024849cac0f06ec8bf54158c864512937c31f282903b6076926ea7e701249f956058a3e149c6135473a29a51cc12e4ba984e62ea2b01c1312565409e8138dd708d640d212dc3bb088e10ba12ac25b0c1a095291cc655247120fe34c883eac030c1c88c55fd83f609aa8fec53723f957e62a286dca4b70c3c92d51d1876e52948e8840ea4cb02c48ff9264abe3056c6af55db8cc210d2a50c46129412e1634e8b84aacf0bcca02555d88be2042aa8c53109a955362cd954ca967081c92f9183211944ee89d818aa84b20b48be8a8ca827456c0e7535b8c6213e436452938d3214e436a5239861a462c0df918304ad442e10782eea04b362c0b08cbe9f7735040b08e50970b194c8854821a7260bb23f8c3072acd1c2618b8fba8953194c1b5859d0e12424c3f6879f26b6207a10bc217284a12a441087f08953509410b94fd0d1612a4afc8b85178e46fc3f84b85a9fa54c4afc84a9284a085c34595f116ea0a1c59e83250dba15043f844a9abf212a2420cdd508da4092254c217284a12a43f8c6f3228d12a610b94250952128c22e94fd2bb61a2c3f88b8510821464aec4b85970a44d62a095d8970b556c6114821abf220843f84b6d840e0514a5948418ca62102410d4fd237e5094254845d042e1a4c25195db0d1657c4192955d2826556c36e86db0376041c28c8647226a1ee43da87ef224620841db88412bfa27ca410d4ef17ad1fc610b86ed29fa46fca1284a908ba085c25195db0b361a2caf896010fe22cf459685370cb621045af865d26662d3c31385e68fe357c4a1282170d1616a614389f6895316a4a1294fd042e1a2c25495f92bc64962254c2170dda53f4a1282170de6451c2a2923929fa085ca1285a90d16576cb0186f3228e151436e830b0de6451c2a2921b0bc6153c254828716ea2e1405695510fb620843f88b6d0ce24564ae6924d16f512a632786270a9e166c5968b3d0d86081c2f38b4f2b9a4a4c59a84ed06b212a2b01c5a9042e1bb4b005259a4b22d22b00d42529fa085c3458aaf050e578c5595259850e2dda2d4d4fd064a16a22f3c6c32bf516a6afc94fd042e5094b0091470dba15042a285192992576c2cd868b15ae300c5df86c10c4e49640d98b7686af0d5c2f385a8ac031bcc10b54c58c865312affc4612bfb051426c55fb8a624962a12d4252bf31bb410b5259828a0edc92c87750fa257deafc9290abeb14941898145076e57dc3ba87d12be957e633f84d8abef1b0c2cd862724b11c860a283b721961c84891909b2beb136433f9106abe3578ca7ec2170dda53f2a58c2072961579e05694f30a62579aaf7c3bd0a0a0fcaaf5c45f109957863a4910eab2f34542c18d76a9fb53f43458a64aab70c948ad4223844a031411144fb89f6282aaa1c4a7228d53f63738216a99b02b46b351718fbe45c43e886ab22fa444aa3cc64307e550963458a2ca66b14c49224fbb8a761b527c3c69b13bd354e7dd8d53049a3e1a967c15325de08341224ab189d615fc2744311955a0c4455842198c26086290fd5a306f6487c967810f0789496610394fca48b464427b90f6a173533426c4c198d42565a5f5c69b0da92f3e22f835909ea11d25bec359266a) (ReplayFast.packedGroup 6 0x55fa448c85106460c94185884f22a20944480889f11ba09bc94e86f10dda1dcc47788fb10c621b447288f72a2623a242ec84f00ca00cc01c806b0dba1b6c30b861d262e0fec2be84588df70bd4a1643d7909e2174032806b109e0f2c22a83d708761bec12888d11122224e37688ca91231a144628359115d1bee4289151006a00dc01c806900d63d946f3828105064014811832b0df6456c446c5f70d0a17ea37dc8510072454401b8f65006a379c14090050506408c195884f20ca456c0098015007201a403581cf06fe231c7ca85c320b90f5e032806b109e0f2c22a8851001e02cc128806700221bec1eb88bb113210ec37886ed1126225c36e886d064a044c448888d117f02b40848ce09177019403486fb04d601ac42783cb08aa003c059843b015a00cc01b8c611a3e087469c43d788761464056806500d21bec135865b076601ac42783cb08aa003c059915104a200d40198037007235946308d1f198a22ec69c840b07ae0874141879f250e226237dc65b07660194035884f0796115400780b322a2094401a8033006e00e421d80ad187e35946308d1f198a30f445d83d705060a046a88d47117e1464205879f0df6424c364820705fa245245fd33d10a122ee01980391aca0f5463048a38c420fda443c5db0ce521fe1309468909f213c42848758de222fa438c66110b5213e928830b22a221d433091bf109e1bc42a786d92a62251c28c895308c20c9419188ef121a09b4438484fa37e0c2c45f83250646153ca98889f114622d445d86a109e61184427487b82ce05e470b48758cc21b6c12888d122a20c2c19283231202245413690f32a62153c28c895b129e1184438c6a129b521b68df806b002a218c1bf8067002244cc2a284b726d5218e009801500d6556c8b893a290b70c9436d4855840e48e2128c68304a221ec379886c90a321fc4434463837e2e121e6d0611aca359c2008d6284a31a0c128427b88762e8a128c68910e2019c032806900d6212443d886310fe221c345868910a20d6431883cb00ca00cc0078013007201a403585fd04f6153c2a280b308aa486c0e785e3222631446528d6920ca3e643ee8875079a0944a11427b80d201ac2fe835900ce132442a85e306b200d401b803920d237ac7b48c5108c611a4352827b22a5215601c88db11ae128c834485190b618fc01c80330a160fec30e86db252a0c9442a828710a145c690d854506f921fe8b886e310fd45c6373868310f50f4e1e98fd0a2a301a4033806500d6212a8a3c26d1ded3d9e1ac85011ecd115e22f8456a1c3557c33687750e7e46a27b3d26922f2425a7a4c359034a3d9a799c6af0d5a421277dc46b20d5236e2f188da9def166c40847bb88c21eec9274e79843e3d4a719c17502da389a6d2cd1702e2333a44ac57b0db1223e77b82831e21174674e92c51c3916d679794e51b4916ce77d8f4888872404143891488430dfc24e43e7951a0bcc8c2436d84de140431a836c87470d6484b436d85ea454416c434da7ee100c221420b8692016c3c892f706d9022e01f803b262238fc673808b069a31d421083a30c763ccc1ce8e331d2a109c726821d112a082c2d38e8707ce39e2213c0d32a890e8e01d8ce726220e8c74380d522e10e8e21383a308420d3463a808b0076339c01f8e3f03e616cc2da8e791c660f44447821d1c9a034c13543a3807e38fc1d193108843022c01f8e3f262218f41ce8e9508420e7c1058e868843022c321803b19ce4c442108e8701aa451a210d311007e38fc210808a869b022c01d8ce7007e38fc988914308323a1c1a684218c7a0e8e213839d83e60e8c2e785f6869b00ec0408ce6833b0e741a6408b8076339c04580d51d0e01bc01f8e3f262206742e881d2833b067401d8ce7011601bc038803f1c7e4c442109617039e438404680b6833b00ec673808b01aa3a1c037803f1c7e4c440ce81cf0ba3173c213c20b1d290a2e10e8e32811700ec673803f1c7e4c4404584271d3d082e105866f1c99022e0598021003e022c04690e129ea0dfa105c03b19ce00fc71f931101a607bc13593b10516082c01f8e3f0076339c98893b10ba246dc20c866b1d0d4ec601f8e3f0076339c0f780d304d64c44321866b1d0e45c61cf914788321152814c0d5073e10649d8837e8517108414585d1236d0996126826493e343cc90d83828dc3085c96e4481ac32289213bc2772c9e09dc4f786830de227da238c69f2b1509de13b902913ed09de13b89f10d0a11c213bc27713d111c637689f484ef18bc37089f9237e279c13b89ed2b9a4ccc4f294dd0cba0d641d9843b13e6177499b42778c5e166c35e86e113f246fc4f3899b015a196c10b89b508be13dca798531266a46e4af387d10f9e0da48be87af0cd616ac13b8283102211c424f848113d6151424a46e18dc227d434186e313ed1b8681486e113ed44ce19295f8a05340a434489f10b361a0c4fa8217136a27a42f186e70de6189c4fc9147237e53043f889e713da0c144bf864d0d820edc10194d7151940a634189f52ca21a0c4fa89e90d1227c4283850b13da2794814851922e140a64f4868913e2142c4f283590a0e27b422f86c10d9613b434189f5042e26d489996532cae5954af58495092e485485e90291bd61a9413c9152acaf178c4f856538d0627d44f4868913e2127cb2985e32bd5)))) (q (q (q (ReplayFast.packedGroup 6 0x241c68f821711a9210e40b82c50ab2210c4a189330ca212dc34386bb11aa176c68f85c72c0e241a421c04b009a0144027802b006214041ee8c6508ee182c24f84b10d761f142ed80010b89205e33b86970d3a204c4a1850129d5204e01891bf2266249c499850111a12026665880911fe00bc9d588ce9013332c015802f127e244494489590fba1f94845878f0f66204c404913512ed202616286bb0bb6332c467880906d2205c993894c902700c4016849f096e11cc22e894c8b5b21cc66588791086247c467884512b2211c28c885912ee1a5c31385ad0fba422c3c788132782447418a88ff037645fc4894859a37e1514497894d0bba194a423c8cf108a2564360859d108e25dc8df86dd125e0c8c48986272bf5211e467884512b2168c423894d096e1a1c018802d092e125485e92150a6637a2423c8cf0062205c41d917d263d21164228977268a253440b883b0fde470c29f922b125d211601785410dba0c949d588fe908721cc018802d0c5e31643ee87e521161ecc42c88611a4a210c24f84b708e611744a291c30a82146445948438c5e31643f287b3108a34943ee878f211621cc421844d0b1e146443493450a8222cc4238817110922ce45989510d2e4b22434cd2510d12116692850510d1210e2d18873108634ac35d91b10bee07cc0fc884511724d14aeb88b32456229a422c6bb0bb6465c42288eb268a575c473922b11bd2116015802f005a1a1c15890bd18ce36ac6d69319049a32e2421c5a310e6018442185f727821aec16288449a570b3c1668b71187a1662692c4f71949347e017802d05ea55da665c68310f116b601780310bba16b2652c45f29d5324e1449193044931960158031296d316601780310b61003e007916698a3003c9f94c3f801e487a1bcc00f06f130f600790ce9753003c8b54ba3801e50ea0aac00f02a92df600790c496e3003c8fa4ac5801e45ea4c7c00f233d0b1e00782c692eb003c8ba496f801e45b21e2c00f078925ae007912092cf003c86a4029801e00a203cc00f00f1258632c891887a725841e98fe107a23f521e9c3d507a5258664b8c95079e324a4afc983131e194c4c4495b837e256a105c38904150c46188831b062a2caa1e4c0910791256e5c2911b24d5254e0e9924103e61aea4a7c59b2b29252e00783ab22ad251e1878ba88d1b148c346481b8d7a206a4a0c6c12ab924e618c928281d707ac0754851827a2142032c0c300c91bee13786fa926314a48e84921862652ca390c3130e41247631895009237049c0c542198c0a086248cc69928b5245e27792aa90eb541453247e38c661f8a3a8c08f10e901a6020806887cf08141f3470985e6589a32bc6570e1113ee27e84fa8ca7194c3a849158c625422488c63116f92436296924e92170bcc9c749098c625242463c11b118d039e07393a6920b0e24b2341d983b24fd2480c54b092d23ee2a695da91ef192c562408b807a022a477c54b2c1116e610b85b88c2b1b0430a48e98626536a172d44105c9239634c921291bb186c90248db8d82441246bc31f28cd1996360866491a318aca7348cb801e0ebc0fe916c918f039407b48c5855247e245dc22f28a522d617c89ca915f1184245928511531e8c3dc48a58c261844360845f2aba558a44fc15b19c922663738a4c8ef7059c0bc8e208e0711b4072811b0ef509960ed870304c9224e0b3816319cd224622391dd085a4c64982488d8fbe4ce48894875801e083ca1c486d891e4922214d0d30852509a207c0ad0c9e103c20686130ce2497a004c21f0011218e00790c890bb003c9ea4069871e01a2428d12d0995213e1c880310196049c37c470f80e201bc2fd45bd81864f5a221c02d005631921ebc24f049a3e3a128cd3b1a56092c6ae406b804252ea034c02f257d019e041949525dd019638793a0807310fc21d8b70806f190411f8245033606d201ac00f008a45da019c4f721ee5202009c6170c3e091a007c217001d00460b08c58801f0f5c428801100ca00d4009800f0066229201ac037007248f42de400f80ca00d4007406590a200448ad806900d6223201ac03307ae213c056891680272144008915b07ae004c019c01110ba2142009c91d0bba246a007c011001e019442780b31ac2004c03488510022456c0e7800f00ca213c0599151006a00dc6978d251996092c14182811a7e355c19b8d4c802b02b41898d608023214412883250646004400a89750886250200ac85100220c8c00a86ed1221005600a801111220c2c428884f22a2225c37886ed149a218c4b540158022094444988d080230944436801110ea2342008c86d07ae094400889210de22462008c01100ca01ac427886d08b24544448826d10a20c8c1858251006600e434283fd262e13b4a9680151262257c48a895b2bea259a00ad1510c521bec378890c802301ac427885111220c94033801102220c8c1858013002a0df49d1889890db2244428832500ce004408883230616213c431886d1132213c035801506fe01a445488c7116a1a141b58109118a17dc7404899909e01ac00a837f22a209b4128889913e624e44b7894b0d864a7422e86850d421dcc77b89609133003c032884f0166094444c8931129e02b41b5810919bd22660df869f0c9e4544136884f0d7a225c482890912161174987489785ea4a7442a87750cda) (ReplayFast.packedGroup 6 0x269418992b123064caa4a8c51f028a54a4947494d808e07cc03c447184da11c24a4d289145d25160dc9331059a1aea4a1d0ad292d24fe327864d0c922afa49ec0d3068524de06a91fe923f112c22480788443328448f821b0442326248fce7919191f9e6f1901f1ec61f9c48f4935815a17d2499c5330a76284a497c52b0a5e2842495c5790aee41ea494ca0308762852493c1eb024e44ec15e491f850625ea489c98d05e6270a487c43d13712426038807704d500e601c8b69087a2d9a483c9070ce219b477449079d6e19ac75e48ff8cda3f8a479c36b126123ae29385230a3e3012473c031005e00ac64548e38dd60a82026c5db0099237e137863122260d643ee93372166184c16b48d991b215dc2bc904a91b33c8c2ba8f2091ab3e342bb8efe919f048c0958df691871bac4ca48b99c26058468048b39e4e39cc0ac8ed8915b0c3c4f1486989ee26123edcf5b1fe20a046e7436d82860db23a8c27324b605143a8479b837e195418c820704e646ec40c475d816e02d400f806f03991d4694f875e85b7081c18a82da8d6305144a34625864657e21bbc5dd15190a8694a95b10d120a8215bcdd905023d82150c683252a29644598377054250c494a89e285430ddc15081a10c820bfc106929505da4eb4366850b0de65882150c3770ea21b0434a82b704da166ca1892950c4e178c2d586b10fba127c52487430eba1e74996830b05420a8c230845f15a206ec5a2810717be1fd424b8499177614641b4840e86ef0ddc94a8a470c4a4a5452c46258fb618cc0d286250d8221a422f88ad1166550c15b86950bc61ac22b0c45f076a0d6494495cf11221f942b0879b07b122ce94a8a62915b4a543d68a63034a166c99687dd25122832312d2950c4a117c517462590d24a5431289e291230d648eb92888c4b1f6c94a8625257a050c4488a592c4213b4531851f09a61f448be88a78bc62a32448d2950f5a29640d2890914191f6e94a89948c4b4a5417f8625153221e494a8a9d05fe1f6c8548a84910b1b04a4147db82864a541bb8a9329162a2a312c2ff06ee4a543128c1f18661f6c5d68885028642bc5fa8321292e13d45728b5b0f9e098413682b70d2a250462683311895221617f8879a5861b323edc2ff2151189617f9295034a18940a187510fb61b345ff863f12122eca3edc7510c4a050c17f956b0bc62a343ee86c10c6606942cd82ff252a1b3431f87db08be4cb44848b368fb71b045cd8ad10c9e49823a8c377252a291a312c377252a4af45318a470d82166c4f185e3151a1f74517845f26590dde17f83770d1221e494a90af0d9a1fc434183210c321894517899514b2298c4f181a50bc60adc34a86b12a86128c8ae8a3a86ef4a545178377252a4bb21bbc5090a0e21e494a82ff141a18c41ac868314c625e4aa1837725ae0bb495e82e9132a187c4f1830b034a425c13682b70d2a1f6c3ee86b114be1d74931437785fe25e494a86830a1228341ac86310a0e29442d1887904ea13749c98751033a0ddc50f94710a4a53323a8ca632a86294451d84c30a4611743498c55206e09e46fb437789be13744bc92950d06298c4458509141a168c305819d14be0ddc3ed8751254e278a43cd2952b6121a694a8a2e90c30bfca9c41c38016070a42cc0752465211e53782f715f121161378ef6908703949d347f78b3a0dac3fb460b8a920f14ab446078c16181cab2481d862a4b1a409c4ef25152026aca88368fcf328c1108f628f8b26444e3932b13e909e62cd828304f2524c2d8419d833a548424a47b1a42a22423d6c2ff22311dae27b83b70066532c302945c8eb709841f343c5a54a1fd40f981cb06f6197ca7d8c3f092a568c0878133078a003c21a46b1903a1ac23aad0cd085d1716360947e814f029c054801d255116b62e18dec81b7036c22a414f8106053a23bd5bf0b2111ce1b591fc809f00ac01884f5076a18ac3d88ca48003332c0008879009e1a144b2434f8a7204248928816809f21e400086e3069e013c3428968809f21cc34291bf0d7a11cc49588c3126e252422e869d06d614dc02786870d76236415a82c511e609b4ac9434f90e6176c342896908e60d3c4a4447391861a1c89995f911b223cc1858323112e243a1a7d1bf1256207c32987eb12aa1a1c3aa854111b21b7468f8323121d014635e845f24024642027c031005a127c25b894908ba43fc3d68472809b0ad435d404b8636256a000c873199616b4318804b12e631643f287b300021dac49e40018c62332c4b98c590fca1ecc3cd87dd0f1e15640158031127a14041ee8c650c160002025c5ad10e620243ad87e70c6231643f2879b10261ecc3ee878f0ab200ac018834f07ba319430588610003012c0268051009e00c4016847708ea12c433b87c5000217742e2434f89da14044998935096e457429e8495069e163a3f3c63118b21f943d9876b11c621cc3f3863118b21f943d9876b0fba422c4a18651102f14e48634813805600c41da84f907b91dae018802d0ed51f9e3188c590fca1e6c3ee878f005e46fc3f388df2756229a3f3cc65170a140445681bf11c51d6e318880918b21f943cd87dd0f1e1f2c3ad91bf064a204c36e85190a82472c91589288eb720243188c590fca1e6c3d988170fce1d6c3ee878f006200b442188450ed714043b54845908a06ec88e4845a2fe)) (q (ReplayFast.packedGroup 6 0x186c45143bf87fa00841df92289ea30c947a84fdd97fe5184702490f921e27027ecc2531ee93eb67148f4b02e23aa27cacdbd050609fc7a7428f851e223c2d989c287173f749a78df50715390601e8e409ef705946bf4f5780ee3d5a7b0c07100da13227aec3af0bf63d5e03984c89cef2b947084d659cee418c0bd8d649ea34834a91920b29a53b1e7ec816502b23aea11ad62307ed08a611a82289d7b04fc1684eb783fa29ba75ac9c1149e0bd44f74e1594c227d417a89c6979705740b18e1487af0f5c1284ba79fc634e40bd8e46846f08ac11b8622971f2e3c5e58b8f08762e9a735d12b0149394630c92529c8b185caa94d839d7a360a494c929087e10f44fd4383a7224e3211dc3a1070508b6116823a9617190c1fc41b7840a4e5a0cdc19b036d2c16582843b161536f67a88fad050236f26e4ceb71f2a34e26d0cb55087a2cf26cfce511fe20a747bd4d4d9a9a396c0b68ec69b3b1864a7c4b218bc2178c590488f911e36746cf827d1b4136c66d88dc91ba60a047ae4db19b9209fc13e8db09b933d5c6e482831fe5055e00f815698d30ebc89c4031805a00c40158c6899033d846404e41808239aa6c1ce531b06047c6cf4e099c1205740ac8e449c133ad40b18e00823b382408e81271c8219bc72d4f6181923d82640cf61019a03146404ef39de605640af8e949de738540b28ef29ffb51847304f6d9a323db47144f7f9d12058c8284f6d82f23ca21c5c38b1ad9395680a81e303d63db271dce3b1ffa39b414c8f8a9c773dfc72a82931c753dfe14a829d1efd331614a829d1f01174666285d082af008c0ab4f659eca3442704c11d024e3952681cdf51a0500ee01e803a99ef33dc0b08e08a0bb384c803c16919990f06218842d07820e027eec0cb07324d3a71cc031019638e2669c03d19a532e620390068ba3174465c8ceb02f237fa7ecce0102be39327e7c15902c6059476c474f81921d3a75ec1211d793b7e76f8fd907123f7276fc395071e3f3a73dce7b02b23b7a71cc391269d36060f182811b01334e020803f1c7100ee01f803b19a540567ac81e5202900460ac8010a00b011c0f780789c5738b471582831ca1223e447827f05023be2716c27f050238b27dacd4302c6335a789c4612b693c267848eb702b2391a780cf011d6a05e47004f0182e605b4722492b8ad224aa65acfb51969387e70781631da9330e36e86db0c2e10a253fccc302d237a2072ce1f1e263c04072829903ba29fa729c1230242046c70c484f82c2059c4278e5294df010c5374fd5990219ac6434fb59f6a056c0ac8cb29f6b360c65bc16d196d331665c8cc502ce058c6664f998cd6393a7cac16d1c8d3de60fa81fb051d326e69c866b1a7d325664d866b19293d867b080c3019632527b0cc7f018e3c2262ecc5d1a0e02ec63f40c19ef203047ca4c5b9ec23442060c0c70182316a7cacc81017634427bcc0c3019602f46304f719d5219ac7504f6997fe32d27b2ce2102f63cfa7b0c77b1e413d560b381611ce231c49fc8e6c9dff05840b28d3c9def33840b28d729d7b049c08e8d88819f010c06780789d2f2ffc5c24dd99e1219ac7874dbf9b8a19ac6df4c5798ae33849ec8ce4998337646608cb299a30e6c873406999a233a40348cde9d27341c70b817b1e19365643d81611c89317606180bd18b92fc63768bf09b03048ca214cb5996a36540b08d809d0317ecb0880789cf333ec63bc1611c19087663b96331d25027610e809c9cd700ec66f4e33817e031462d4df582d2058474a4de782d205846c9407b80f605a40b08c749bb305840b38d8c9983058c6604cab8ce232aa6d5ca4d0de22d826d2c6711be9368e09e93dc9b1f363c6d181e903b63e0a6d1cd8f1ee2077c7da4d8f83ba07ac0f38f789ac709fc1418f54909f00ec6388e6b1cea39b403d81eb27b645bc4274d6183d6540a697c1e327e12fde2be83eb10b12b3622e834f8d320d3a543ca8716822b343d48bf69a4b19b470a4d1f8cda340a665cd0b1d3605b470d4cc59c0e3a740b08cf4997332e40b9815d02de333a65cc5d102b6056466d4bff994a2ffc0ac815f19cd32966528bff1b4932966758dff02f63a9a1eac46d07aa27f2650c287141d25462778950985b06fc29b836b1859327637389f899331bcc4d64c8d8de6290a645c6f114a131ae165834098cf1b8c4f04c658dc6278a62cc313061e2662243c461090e529262ac2ff215d31360a287cb216648d48464c4b896e460242ec13b01be2172269c4610a5a134a61fc31f062e266a619c683149930b6056865b229a51cc3b186132a81003e021800e86df0d243be878326020dba1adc34906b5307e07083ad08a903e624180e501f1301609e84c497ff056c7194bf580e656425d6c9b91432267c23889d09737166c22e8c2c92bf257c4c3495592aa26fa5c2ccef1d2e05847004aa394da09845514b699b1e368c0b08cc496cf0694ab8928896b711743509270968b167434e84a108ba0dac40787b521fd12a6a1784a8966f14ac3ef4af98dd627ba572c107233605640b08cfe85170a2c7264ad19d8a366c1408eac957f01dc22d4a99882e106c2ec47f7840e1fda537c0d300f129262a992510aa125de0b78e2692e727bc0a28a3c92d3272c37589c092cb31ac64e8281191910be1dd865f085d256e2e287d092b31bac4fc49559426) (ReplayFast.packedGroup 6 0xc2c36b832318ee385c65a866b01b2401419888491ca600ec91080a307c6075c0fe8cdd1c7233da10ec4c1097e160c92482c5064a4a5c79783448023108c2bd85810b06151c2ac80a7079601641fe83a7077e21947b084c9016604cc09f80c10ba231dc70b8bf5065a08549bb92fb0cd6353467b891b0e4e45bc10e93a90021219605384230b0215ec1fe83a710ca4ed4012868506c9219621180a70b0215ec98286db0616130434183fd074e151c2c183bf238a150499d8325016e31dc70b88490cd621949bd86b31b91219644f886b235659044af868710ca194c2308bac90d758f4510486592aa27b2424c25f04d2099c562884910be215c435888329622192585c32d1c2d108e21183ab0f1a588c20e95310986301499086830a22500c44f4429a91a1b6a211c4c308524c649fd8dab25b2108c70b83310ba1108e96c80a7187210a43c693fb161609ac32182330456108c1a04c39877a490a585d2d9098610a498c93fb1b56385a214c4c327f636ac3c69613014e4b6421493e710c60e9c98b86db121f0cc407f4429a5b2130c9fd8dab0d061e340538e5504d61b843218d8308520304585854d077a174463b8cb50dae0cb41138687121e223c715816102b230ec6788ced1872000c67d4b0b8aa214441dd8b0a9cab4b6426193fb1b561a0c3c680a71caa15348564e558f1a154471985110cc20eec1d79429077e549a719c5112806343a6d6cf951b7609f46d64e21819238ca67dc57903150916321824499c3185cad04c779c4233840ad8c7699c333ec0ac8ce09b933d448ad4d599ab2383467d81791da535666e48d5919c137260b9816d1cd9047608e8dc89c530b14704c325055d36ae9da924900460b141928e0899ef3464754816d1c51334e1d3868506cd31ee6028683075e2f2e2868f3694df34c4759816d1c8505561a1834101b20552147cbf11b562d5208ec66d02da3a22053c0a7051e15ec08e86890d9a1a0c3208f571ec209ac740411d851e15ec2c085470a822f2c053919914de3d8408e8325249202d444f411d9ec2456c95c8f5d023a4ed49f7827718f619ac7728f3d02b635c263dd03d1de20b5482d411d823a19ac8734a6f851e15048cc857b0b02151c5e580a714de0c94924889f21a63d02537c4c1097e4a5c1a1924914dd0a3e26190cf0f1a43545e5828f0a9a24a48628325016a492445f889f0ae63882211c6d70c450a3e05384c30d061e3486a93fb17961544aab91990cc231ec19895b704d649243708ea11b06108c21280b11d3e089c010801f0c7a0d84874962b051e334c72a8edb0af219ac71c8e7a98f71acc6874bcb8b064b6245fca15134e276445f8a3294df0d0453785d09737282c21d8a1c95cb118447445bda7322b14a4741398042570a07fcdd9120e056407f812d8ce23e6207fcdd91e1219b457240a799ee31ec09c80a70986151c2c1812d01fe00748a790cc87a7434c2e8411d97963ca4714816f1ee1029e63d813919ee132c7ea85590b0615ec9f2812d027213241d3811d2c9a029a08ecdd9120e32041e9916f0e4e062c5cd832b02390f4e64a807d1a1e4f142de83d3215219b48324cab803a02ca64acc950cda32aa7eaccf7098539e63368e8898f733dc63d857b098536ae3798daa9c13504c1564c7b99ee3824261854721a633dc26584c30b0638247ab910521fe1a24951952121ee31ec09984c90fe2242263dccb519ba0f5473c8c7b1faa056c63050ff99ee130c2a385411c12466486990f78986160c7ab889f276a04cc9248023099248340e7832d2261433619685d0a1932e544948f3c9c1333dc26584c30a82160c7048cf70d123a062658f572546241c26185831bb2151c7b0815b215a4ed49f78e811a7142b605a8e169d0319c487f4e099ec23d5c8cc8d0f075e3a040998f4097372e6c6ec44cb8756160442c84ca9b7f456c8f883449b4b36fc3368da4973738243368bca972f2fc453086f3149d2cc65988b9b172d29be0fd8a6ea15319c41e94fd988c21a844744f37972a343e85690a899ef1a0c79b4cdd9a1e33dc0ad815919b939e623683cf13f9385e5c290cd1c2e3f6473c4f37a192130425f857b0b06151c2a090f72332434c44f8f2f808a492495682171e572b14184434d8182156464195971e6e3cbc79583d106994416119948ea1ff241c0ad8c9aa1ef43242bd85810b06151c2a0919921ee1fec7a050f7a19215048cc857b0b0643dc1929249113d43de35b8344a1934324a989557065a4324a98850f21ed42b633890aca1ef1e3486a90c92a624b6434195b7172a49247a0cf4121cf3b6c79e50d58756116a572cae5120d432686490cf8d06145a864d0c90aa20cb486250c98aa243243c680b5125211443598dd9120e056c69c50cd8ce22e1269ccd390cda35d2864c32f218b1b6c30e84e8a15b19ac7f650a99fc219b483f4fd982b605643388ce09c2f19c47104b85970a385c0ad815919a9385e683816d1c2d3d063388e4b290e3ae2750cb95113d39de37889ae9c433884688816d1d412b960ac8e88913f39dc572889f233535660b78d5887af17b403c425187ae09447ec8fc89bb33d046ec508d9dde0564748506182c6059c66c4f7b9c4a05e468a4edb9dca05647424bcb97963b6c0ac8e749e433c84710816f1d4137d66fa8f7b19d14056a36911e9fe73b840b28e0a9147))) (q (q (ReplayFast.packedGroup 6 0x161c2c485591ec23d5c001921b1eba01a442740a3800600e490d807b1eba130c05182310b2a257c223823b10923c543568a3714b6286c23989ac814704f49dc80a292bf165422391d292ab05ec69c407b800601ec493d5d9249101ee00190f300f522fe35689c68e4f0044336838a87ab3d74427407b80720f5445f84c30ab2200400190d324363d5c7b08f5d00d309ac10a80c1109219ac7b28b6900d204840c5872722de025c03d8ef6917f000c1ea850d866a1b721eac003243600e47b08f5d016a213c00180391ec202d4261921b1eba3d5cb07813d2772162403c8c951b4a343c1d383d50a1a3592432cf4b1a32101c79c484f8e9e19b4424cdf5298d20061d58a9a87173bcc7d6434d9a4a380208ecd751d1205b477440e9920e143408e8d388073085c01c40e58c5218ac5054039800643cc01c86dd21a60cb434186d901ca0f441c583a701d2187430b921b04760d349c283e51002405434294bc90034dcc44f8ca517fe21acb208fdd1fe60dac3638a1c869b000c87980390dba434c198832d06461a0c36c80e507a20e2c1d380e90c3a486c185930509da0d34260850502a631dc78a8cb5194a2ffc4248fdd0cd609fc4af89b5100227221a6c511069a52fc2754039800643cc36c80e501d200e42ddc6b7068d00e600190f30db203941e8838b01d21b7419186830db2187c30b90f30612090c1a68021004e52fc2dd80b700710f4630e861719c20fdc2c383d08e9f219474944539c4231721e8c78d2c450e2e0998113046b00941a640e98c3a185c074878d1b4608d2074c5890b1a4c12072c003243643cc11d86dd06161a8c2298ba50716514472088bf118e0cd43418325065a0cc48688cd31e2a360c06085170ab20394a22818b0e4e1c641e88b6904fe4e9c4218927132e03a44e243d183161c9c38c8729006235841e88de714fe32ec0ee8e3887a309fc9d38843160a265c074c9b301d2479a072cf15295a529c6d38f6504fe26dc1e880e48e6b0ed4019438b80061b742298ba5243643cc11d86d90d461cd4191832523de22fc46389550ab212fc000884f0d6e21946408e410d06187c30b8d83068e3c5418481e7042a090c0cc8b0b1f420e2c3a7824d1a712c2e0fc911692ab433c45f48c78b0e114245fc0030dba114c19186d90c3a1dea432ceff293a3932427ce930ce23d923bdc4e302a51cd600184530db2187436e832325b2054c2c484e28a1b19ac33890fb1c9e05ec69f445380061b6430e90f30d0613ac22987350a1a12fc54d95aa8a1b114c00186d90c3a13ac34190f30dba11442868b95064a432449492491db51cd622980030db2187427586b30d0643cc36e8735064a492428a91990b2a474c44f473588a22f2a229c0030db2187434184eb0d661b7419a800321e6114c63d8589099746646874439994a31dc3358ef288470cbc36e403997fe329474b866d1a05004676394b48007000c85d8010800f36b46de4003800e000c00880391ec2503201cc0390b061504008800702a6108ca978323244d108e19183e385fa0d0a034cc7302c23182003c039002215042c080070af60ff41d38153000601a4264813f06463d847ab8345253209aa115ce791c8d001e0038011236a00e207bc92907c501a62c18850800f000c01c8583064601a42a3915b047615ec2a08559099600449dd946323de001a034d15b075e440c6df400781820c8c1158cc108720484211818b0e4e1cac8b787191eaa01a4a2f834103f63af413a88c701ee001c62b406982420bec17e833728ae3ed40348163118e0a0468e44398ce219b47bf44238456365464d43e3a09a1dec6b840398986000e00880390a82000c0a943618cd619c47df4003802200e42a085810af6000ca1982e1223e1b6ca46834d8d0a4e72001c6b3002200e42a085810af6000c34192ef2332036468740038d6e00e42a080110006054a115cf6d0cd6316a001c011277600e42a3822b0cba08ec8f785830b0203042bd8683260a1b5c6c184bf0a82156424f83452532578ca31911f2332515c1b0868523620d34660884f03163ed46218d211882000a1a6c34d18b508ae01c85410456004201cc01100721e34b1186610a9a08ae99d815282ab1cd41a240398d6600440aa8323236608ac61c815506461e3401c8011077f1a1421c422b8f1a00e4977801082ab1e34b09803925b20044aab86db09ba0f8ca4683a710c60554a9783448073004443284dd00720efca8d83fd064618ec2114039a7f621942a68011277638a43c691ff09c2137496c86830a32127c669822b0dae0c8c10b86850d6e00e4196826b044e24a445f8db112371bc44e440399bb2343c01c8573117d08ae9fd88650a9a372400893bb1c52074c34186850d6e24a471d822b13b1219600891c12aad15c618c8c2c8873020c7358423a97e4e7201cc03921522e3c2b88b3117390f8e3c692ee877f555c36d84dd260908ae3788b35167a2d0c5ac84391691029e59c80ad155500463708010814751541fe40118146108c2a38011228615ec2c08583014e3d5c7b083bf0dae0c949248e17065a09ac88c822b07c6227c65a8cdd08da28ac214c6ed14590efe05180a70846151c2c185810af600447b08f57228617449da8133278e0e9c214421d96161742051c0a70846004426084bf0d06151c8a185810b0615042ac821d0ba2) (ReplayFast.packedGroup 6 0x1df48b7871701360984057400f9bb214d4007841f07fe02747878f071e0a10541a489050f161e049728ef5042e08b40cd409d83ae110c1a680c50cda36a479c8f31120a082c3c5812322de3c5c04e81f71df904860aa90cf09760554115930b0112124424786e109da11e41e583eb07ca1a1401881e11dbe098c2de84530d6e085c1ae8121024e3fbc0b48d3e824f07941c541218242049c6dd438b80821be402d87810f220e2a1aecfd702d234d20f2c1e503d6363c8758f4e84c73f6c0b485bd1a6d078601886850922123c25e84bb0d460bc423c866d0cd21c9c5b485bd170a0e241a48b8f173a1cac13181db03c24ea438887150efa1e0c3fc837106ba16ac3ee87870f1e20ac3d286c90dea14947b78fab042e43aa395cb8f07120104064913f0e0a1cac388964527ee14946bf4b9d81922414105878b04c645bc9d44b8f996205a46314b85a0de05a46b44b698242049c35b8dcc81ab035474f4727a0ee05a42de8d6c8417010410545bd8a6a116e06a841f1d3d0e2e1a4930106e108ae04484bd01fe458435b868308460c941a2408982aa08ac1c580891bb10e2e115815507160226246884f01124bf424e438b845605540968165091a10ba115c22b1bb20e2c3368b85083a00421c5c38b083a33da1a6c66d190d08ae0aa84bb01fe16f4115815902c2347c29a80d5083e116c1f58e9e845716f41a6815b0cda08aa2decb85083a3b1a115c38b083a33a2096c12d0455123634193ea82ab05542de83af091a04f41978727186a456c38781908e4f1a2491f85fc891b1c9c2de83af02aa5164a708073027e1a242fd8345186a0b84a9e921b064a055c24693a28e4f05542de93c328b253840998689186a153cb1280b50439107620e85348b7b1c9c0aa93c32896343c2de8dd88e4f05541d584cd027a04fc1a281332c4a4a9485292310e4e1074240889f28061a241c1857319ed2d6607892ca8b7b15cc24040ff9bb2241c07f815f091e10ba0aac68302aa16f4a9e86b31c652d0e5a18a150a6228f25a1c51f0a4a284a598cb3114a214cc51e4b318a3e149c5234897861a225a585d44529590f161e29360813b031404e4b0582862ffa576c1231a5d250e27a8942959314c48f645c98d3a1722390c5310e4129fe2a394d0931b12dc993495f88d253a2497c65b2b79099601f826491ff0c64a3946158cb6185231cc6c10c7105560aa854f0b7921ee7388ed702e24162400cd3319aa05bc677423585c20d120aac4bb08a24c2411a88012156055443d489991321bacb1c415585c21adc0aa487b877a1a0c903887a9133572c5b2487b842e1a14184939d28d51c0e781887b19aa058c683423588a21c0c25d93090a6a1a0c2de88ff0db21b746708325064608d444c492782ca05a46724235846a440247fc6b7091e1a0c1a283231133500c0a9889e90d7057c0b48cfe90a32264b10443988722b2456784f3158d2006852936908a11dee06480cb1fc11d5637389908c7b1bac31e47038756037c22c463d8de22bb22dec683084514d606a962289930e841bf4473852a0a4c71e4439887213bc27e8adc88732b6427b8ae0885f43ec47f908088470fb41f9c6f128350fb652886e3149d0f8605e80c91a750f565e0892f142614d45184081a7a6505404043d1a6fa0ab2051c42f014503ae0fa80ea877f375c6e5827d1b650e9e01691948483189c316898c81d7085c0dc40e9a162488417540a387764c143aa83fc810b0214846815f02ca3842042cea51c4a05c47a3403998f231bc0b88c84803707dc75e401781de4b2a001c6e1002e000c49340178072000c90d8017003602141f6931901463d7421c912702a6141426140a3800600e400d808507da028c98c80170dba0cb419883231b063c5435984391092514c0a7822f01c619ac7b28b691ffa36c407593a6810b000c87980390036028c06c92ef002e000c90d90d3010a03a421c8139875e440a074c0a3007203a426084bf0b7903a6867801b802e000c00d83a70272000c90d83a7079600e405180170476434c12083e907c203a444f8f6917fe329466e8ff30e064172120c017003609021d3c01b0072028c00b800321e60364001921b21a620042ca927725de10e2075c71d0eda03aa051c0170072028c98c800324360f5209cd3bd0271090600181398b2a130a074d1270ef5028e00190f30072450c00b86b3109d02161f688c68037000c36c861d243643cc11d803922861b7400b868306461dec273889f17fe329403d886b2c820dac7f94017802e000c28640178036005c00188510b120214893936902a5021600b800324363d749dc80e90071006e001921b002e00e406b80a525aa021400d8c690be618f42118240803700e406b92ef0006005c9dc80e8802f04e400186d90c3a187c30b803921e6028c36e832f01ae04f40c88589097e0fcc1d3801b288e208c00b80210be24e7200dd2f303f2006c12443a7827a00e406b8191000643cc05186d90c3a162436e8323077e03a698c80e88273000c36c803921e6028c36e832f0d06187406b813d27324bbc96a819112ea511c2c481f909ce132a051c3ab0b1a4c2203dca0f143a13dc50940698ce243ec64d817b1c9d00e6001803900f601a409986d921e613241d383d080d301ec01c80032436130c7b08069016a02c4330813923b901a605180390986)) (q (ReplayFast.packedGroup 6 0x1a84139881083c30c540f0880c856f0adc7fc4a718d0a30aa0cfc20f033d25de12782531eed255682786711f9524ae810866b2031249e30c861d077a021a459ce9b02e2386a29ac5351165241e3c18e9d02fa37fa482cd0b02ea3a6a45cd60d2b35129e45c84a715bd22e6ad78bfc916b07dc0d8445980ea01b422c416382c63c82115c22b1aba39c40b68ed6845708ac67f816f19c91c5e38b8ea31e4605bc711478b8f1622d2432c86510b205bc67340099fc63b9c8188ca91be60024806478b92561e2a45ac92b1e8a159c79d487b9fbe40bc6538ee31be2002480547158e2a3c8c38a8ea302e6344a395c72b1dd921960b988588e573f9c6568df7206e403c004c0e7256e002229ac72b0a6921666af8ed902da39ca428ceef1d2205bc43d4845a0aa3a340b78eec908347fc2164801875225323d2c39b072e41fa257d2fd004212ba3c8c79102ba57c23c8ced902ce3402395c72b1f9e384c0b58e068f1715d42b18f3e8f0705c40bb8e1c8f0315d4688416382c605740ac8e6c82c73b4c0b18e0c8abb39347eb855d1fb51cae0ae81591ce51c9e0ad815919b11c5e92e8e1e8e2b1c5476a815b1ab51c560ae816719f91b866f38cc88d97357c73981611e4d15a62b4902680ab0154365868310a11b2e02a83ec8417082c7bd95248cd31aec342932e814750a405145bd949e270417c898a8b6f01cc9594573963a1b8c58f456f8ae615bc17c8a7c8ae72c7457d82f714e115be54a82f316fd15a6420846708d237421f8c3f12081015602a84068abf32744fa405580aa154a16ac2d504ed156e0d38a648a6b25dc75342e5862a441a02ac055082a0b9427440ef93ee2724179899280ab108c34180ef0ade015420a95390d16156c29a405580aa1052090c31d062e273202ac56f084603bc203868b23c2580c34186892a72114420b85690ae63ef402a81210abe3db22b9c30b024115be3f884228ab70c847de834312120b0a1b7c38b06dd10762ad841c8acb31642b2450f8eaa2652077c41501de0d1ca9c87f10a1d15a62ed9515070503be07784148acb266c18f831913c51556314862d1325111653288b5132903be077834717ea1592172c3bd07861142077c341082a15a43218407068e155420d82e501c2099c22280f101de05049e3456990b230d41a38b7d0d75119603884648acb2df435d8c348abf082c2b6816302ce338a2aec46b01f1156e2ae85650ab63c922aed0530abe3c8a2a4c2c50d7514d642c9581157e0b42287c90926190b0e16182c100f1133617b82f91369123618b831f1565114e2cd86c304de524c84b44438d86211220ecf2720aa15b482c4415883a5872203c407082a158c2b48f42883f15cc2b58f22883b15bc2b9856b1e75101e2ae8406882b420c2bb8f46880f15ac2b98f44871715ac2b98f1886df40d42bb8f1a86bb378c80082811ec50d3668b81791c4d098e1318a62869328ac2778a4282430d2409086e9138e2954aaf89f486932644374899484c728bc4fc828713c508b674894ff1ddd08ae0b981791c2108767018cf102c23a62105c20b02c605846ae420b9ce2059c67240c381863c2c0628c82818703240618c9683cb35ec0ad8eee83c3427440e41a7945e05564ca89cb141a3d9c52c40f7803e561a05ad5ed14b1003e05a800f060e1a0c07b40b583ca02d207bc90903c102d6007832d016a330c21140b5801e02d4196833b02aa069c24784230a2e54cc5ca80f6816b003c1968337041643c405a420b801e0cb419d81550416123c21186db0ba2187430b952f27d60fe2105c00f065a069e36e8422833752a44938e9102c235ea0aac00f07564e14986815504160bfc0cd854902a5066eaee815282ab003c1d581a702aa1a0c3f881e082ab0874007832d06760eac9c2854f02aa12f461a415587564e1407090050fea066c0aa421d875604cc10586830999082e00783ab270a07962a78422834f003c1d581a7060e1a0c0f0cbf50999069e00783ab270a4284288419b883a17420aac0af2052127209fc1751a1901a636c8422801f01a4007813d0d66516208ecf01100101a60aa80690d96145a034c155023a003c1d7806928b201cc2fd813f068a0b8491891b30a12486c61a4069801e0ebc0aa806926160474a2c813326320872034c00f023a01a42db94e080d3069c007811d28b204cca7093c302aa01a428791cf033501a631d83f700d208720d3c11d02aa58942a7819b8d9630d2093ca1f0dce286a090ca63139627e498e8a58823b1acc00740ff81fe33e40b08e0a81ff056c0ac8cde815f2c1465288b902ca401a034c3bb2359003e034800f2c4a153c044c09d090101a6034800f091e10bc9e1944b0112376204ec6f301371bac531406980d2055400793c3289603fc36593ea80d3003c03440898ad21202034c42f025a4f0ca2581651bb1003e25e800f289e003c0448069091e10bc04d8c9b065e05fc7e6866b1f89026e33686711a7205fc197905080d304b40aa800f011201a404d8c9b091a05b4483409b82aa003c04480690cda19c4246811c80d304b4217809b174e19ac034409b8ce22552044c4bd034d003e25e84bb02aa11e4044848f0922048486786e11bb24c2c1e583eb07be0f9434290df001e026c63f8f0f1e1a3c1c7828d07080e0dbc38893f681370d343368f391e62346443289050f16) (ReplayFast.packedGroup 6 0x234421d87930f3a102a032c515164e22b427680650a2a061445985970a7e2d841a9864b0dc6282c51c89e1143a1e5440b48b3a7be22cc9938a3a916722b45178b61116506160c288ac981f0cc435d418580ca165c9ef8515131a0d4c2ac84ed0a3214fc0c2864b0dc6282c50e88d10f26422c8638b6113c106162768a65141a287c4688799105a49e41788184970f1b9c50448338d1e3e1a3cac83311a10f1e1e384ea82b7056c3ca4b61858a19a2479ca3711e6296a5a9c59b0bcd25fe0df867e9233165c2a085148cff19fc5a9490f98062f1c6118b4f15ba2dec483c2730ae112a62548c2491ef350c694829919b5239e4dd86fb134122ce4fc8a6513c60c3c85382f124222e22295c52b14851336266897f05ea25ea3cacc130a5a30a23c1d33915191d0e6548cad20711b8613685708a5714ac51b44db8dda290a254cb87181e2d849238aea851b1a7425441e3862e24620c3c6e11b4d058e0b18a3b0a5a291a0b1c5330a7228c20adc5332b51040e9cd810502064e4c036801d213e02cc0574137826e52bc0b4816519c504de9178f4481ff434c63b40658f2a019428a85970a8214f429f851509ba1aec162935d121e058a032c0650f290396459815f02ca3812032c065030d030629a8783120e3f3c70340658a2a4e6c8c385590b2e150429f82170a2a137409b8105020601d4039806d004a00741be80a50166030426d8347030a09ac09b834704be0d04185939b020a01b4081801d0166390405281190d46176c10a832905220ac4342828d037609dc473815b01fe43bc0f1806522d2039447b85ab0fba1d0c8879353136101966448ef900ca3aaa622c20d17e90c564fa831513592c9e29e8596830f061c3cac5150f2a22b6662942a8f2b15042cb47918d1e1a6451b466382d6241a09fc13f0cc605dc0b5817f19d5198e09f87911d4e05cc68b413f8cc61e5409f8e9c8f2b057c0b48cf48cc71e4479345f5822a17420c3c1870b2d0f6e29d85391421061e28a85590a32150429e853f0cc606143438187143e283451789cb08762c9c6e9902308d640ba0c3c64b0dc6282c51689f7143a28e44e4843b08ba1a649018c4f18a611ac62241858a2a137428c84ed257625e447b85650bea299450f8a3b141a28bc4f1862908760ecc056845d0d42042420587a10f3e1e9c3db87950e4a1bfc24483db030e0614958812900c917d63718a0b143a28e421d83b3015a1a642fa46638d0e136a246c48d0b9b22b44fc44db8d6a0bc428a84db0bb613b4624834519be0c2411486630d0a173415682770aca237c5328a3b141a28bc93e89e299bf0bc417e868512f2337c0d3c6e3034d337e4e489932af6295a624c2f109da0c2c6248cdf14ca28344fc89cb0c561bec4d84cdf8dc628b44fb8a1d14722724137845d0d3256949354c49865a146417e83210aaa25e447b8cdf14ca287c51d8a0d145e272c4ca89e30d7a10ec1d9845d0d4209b4130820318924d0266fc5550d7e1b8c5058a1d13c2264c863843b0766098410188371892424a0b1ccdf0dc6287c0b18a0c99bf282c50e81638876058a46fccdf0dc628b452b8a1d11be272266fc6e31415237e21d88de8103111c0404865828621922b0c4ef0ac11e0e0af878299bb12ec24b47bb8a46495a304c6a10f75181e3048606915f14a44574b538d3a2d4a66bc4f72aa92d6e29b8b5a81f30e3407c4cd38dce28aa662c6e30dce2982661c5892895003e25b800e9207234c4b888551205330652b835914152d8e5f38bb917f2194c5ee448d8dc61232594c33305cd053e078814e87270c641898b2887132d8c37286e916c103fe66e8393071203fc79a4cbb81ba09aa10ece45047e39443a681b482b708740ad8d0902da38620adc15b02b2335a159c2b3055d32d62dc82429963037c86b4cad99521abc7fd4ca98d5a1aac7fa4ca79f763c42652c07500ee0b4264dce0502c233ca64bc12f18b5325635586af2005321e0f9954e990b4f0ca254c8387864b32640c00f0005047608e86711ab1316e089811500464d2a1b0c361206619b47dc4c3b98b630ea63fc689006d17f60ff85fd00ea0b4263dd0bd25ba125a2e7d6170b9d31e6106922098e71b9cb0d4c6f98de367c72e82991f092d9624a89670d752d8e5b28b630dde2d5a637cd9f052a0a4c71a45cf8b9e58ba239ccc508e6395a634cd891b6a0a746e3437984220de262dc24b18b529ce09581231ba902061fe948d0102526a536cdfb1df6420a535cdfd210a11ac8364a6994d629b4539828714d1318e1eb85d498c312f425d807887af17ac1eb4c5d9ac636bc13e8dc698b7093c69341b183f206c2559cacf155e0a1c5594c57805a4ffa132c0bf04c9310e10686411c8a39443114c41a06e120c7334c3b9ee634c2616c1a50c660892613c6e7054130469c990aa890b3adc218447b88f612147314bff8d42451a254c36b09512f2ea1f86ba9783192c5e04b958b362e525e0c6990a5647aa5d3cc0f24b22f720e3c5ed038e4efa5cec7c309612e56361826f25d111fe816902b08fe397a5c7c6ed18212e163768c2696ff0d04795834496d311fc23d8e7c890f1184349852906d6463424387d10fde1aac40f4b1f8d0e2fc258ec68309012b7e41c88372a6a2502159d48505652afe36195d4809b0134a4c4a9588ba4bfa53ed6290bee259c1d6842c901b))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcae070870f109d0b9660f8c0e84b70cac1848cb50d75042e9ae81150d761a149c440db81b6042c032857d09da29142828a0b04b628741d98a650a7628b421b83c714c21a3c17289ae878f0ecc1e382c50d761a142ed936d14ad0f1e4f08ba110761e6448e82df8d0a295a12dc8ad089611245058a2d14ca10dc43186bb0bb6427c0a183c70d0e27243428a5704b60d6488989f72c6a1f7418b826f0c2642cc16f43c7a13e0f1c3058155230d0f1e53289e10d36192c51686bf147244a429c845d0212205c3438c470b5620da1bcd4bf078d0b9618f8934858f04dc3578f148587474c05742559422283c4e890a713cd078e51d8a2f13c6429c4fc40db8216121c06d41038dc62e1206dc8ad02061454032857d09da26341cf868701b6078c54d8629058a0d141a383210d760c2c17882770d0a176c47388df016a28320f1c1030a2a461c27680650afa036c086898d073e18a42259351213e0b1c0a186bb0d0a25348d882ad06160b1c0f1834704ee0bc4364882521660b64371825481b71a1c4c6839f230e0b0cadf845501b62a6c037916102221a142758023036a36740d342c3a30e4d4484f815581e245848fc81ec8207042c24388ad021601942be82e50dc6283451781030d0e0b1435d86850bb6055452c9431171257b2081ca3b145e117450686290d7a278c35081090586287cadf8537076604547468c470d0e272c081826d1b2620443cb895e8587278c5178a3b141a11242258863213e44a434382c3171227e4187927c85c70ac40a0894c84b70c8412d834085871aec343939302822df411ac235068d096ea18832105c619141a28c832361042e26780650afa10dc276810b14ca14545168447089e11343078a1d076e14bca9b87d10dfa1e8c3ec883d08121b9c1b48a6110c6125435d8a390bb649ac1b5830b14ba0d142f4825f14ae189c339410b80ca15f427682c3088e113c1ef844d07d6096c4568687021609dc37184cf145e287c5c4950f04aa1daa12dc8ad06f21b8c12d8a3a86f3133c0b184370dc628bc50f864d2a7646e2107ceed0d5e3b12085c1e310c61aec24b8495064e172c1eb86230216083c1bc432783da4592161c4cf0a29078e19082c3068a0ab4157810d20090196032850503c629145118487148a13b42cb85470a8a28c419389ed02a6118c4eb8adf064a1c542518a4288c70a1c18790a714860bd434389be864f165c2a28a310a8e284c191832722b6275c520897916b6442423144878a0a0b963718a4683c7019428281e305ca28b427685970a32151c2a28a1d147253cc3e787d50f6e455424389f702a605142688a610946495493a89e1020e0c9438b44d193ee1a1c56f89c9135e316410391da890f165c2a28a390a8e2874191832722b627845ad8a5c85cb078c2cb85450a8e1464032850509da0b942db881d02a618dc8c887d10e9220743c1955b09a226b44d1848713551e0e3c1865b2bce02b41b488a5103623cc4f5828713a918de5088a1b0c6e128c612481d941e288451589e908c21a4c24395b51452556c4e945b783c6165c2a285470a321a1c56f85b70c6e46443e887d50e92455431b84ed0f06196caf380ad06d2207440d88a58cba456c2ec830b037609741038276903b27ac4de8c592539206e1b589f3183227723c1c99b134630644cc463793ce284460c89d08b6f283c51089d313d226840a28c1285cb165c2a285470a0a13b419185b722b60b944bc84d18dda24fc50d80ad11e50b96191915b09da4cec4bc864705ca117c31489790646456c4a986870a321b04268924505e248ea268c9d114322eb418c81bf164d0b965078a212c7e02b4498425584de1a1c4e541e380ca1414276825509a2299451689f70c1e078c2cb8a6514c21a3c2768519135e207441b9123213642520f1c9f705ca078c51c460f8cb226ba172c5970a321a1c62589c9143a09bc8d194c30faa455417289ae83c727dca6181e289a322b412a85970dc63124276862904b628ec343854317124cd450f425b8c5227e40a284d30dfa1a1c4178b890d9109560328255115a299428284ed145a13444f081b328620b1412d89c913261aec50e85db0d0a53cc3c18a5689a3192c516845f0b2e146436090c70d3620dc89184d10d0e183c2d5d59513910a6e4ca926913950956456806518920954a1881b30a0a096c37189950c6e0a6a12ac0651892141427682548537287c222933484ab165c28c897910361a1c2a18c6512f2193c2b2862908be1b0437189cb143e09b4a7b93352bce02b43e887cf05e211141b491b922fa1d24933931311720834335867114be208412c82550d0a175c4528a59182e17ac14d85ab2286028414188631979206e2cb85190aae1a1c632845f0d821b8c51d89cb0d4209b440d84450c86083486d8a5f189f1674940893898931b8c5174c25864a1c5638a87fb0e2d304e0568207128d2d865ad9109103d2c9e3358f8a92ff25fc2b84327864e16da56fc3252ab61a1c94b82c515bd16de95083272c3e4ab48ad8829056616dc0e74919a55e4ab4193865d28c620a4a42891895bf1a1435d8e09068a0c249c4826718b525861b595e6923358bc35d48b3aaa24a2c5dc410f821e125a3cec31f12c11e5656f90c684b71a14162943122fe0c8435d8345073a4a8421390ed04b5019648c806486a71bb450d41858766) (ReplayFast.packedGroup 6 0x289a00ac5fb0b5e098442d86172bb2085c19286630bc2182494a86830de6120418286890d9a17cc00a859906764e546e28fe908d23fb200ac5af28920052331c6090bf60c342ce86c30d06277c316821710b6271c330826f14361aac51b8a2b0cc61a241c146ab8d06216c3308a1b0d5616ba2fdc30d0b3a182436186830bf6277c10b885b138e19842d7868904de286c1c18a551456189c3318a370d5755e42f38a428cc7167434e8a95103d17ee1868609252a1a0c33185fb0fe11a3e4eb94c10c1d198e361897d042e576442d897b0cc209bc4c18663130e44cc2a5898b094a2622331c6910b3a569c3f5880f08ba2612186c5af0c1209cc341830d0cc61a2c34489c7070629548cb926d27561fac13e91cc8cc70c340df82070caa09ccac294ef0bc219163f991e70dfe05b412e46378d122952309c5e10ca5183e37984808c134a5413b45fb8de60c1424045e98bd2276c1438a268bd317a414389b32abe25f22f4c9bb2abe26122a9ca5b13ba0a1c51444a5894a16bc3798683040e26443458a2b138e09bc1798950894b16bc2f48683040e0b4c2ac84cf0626051428f84a50fe21a2cadb84ed04b6146c23087d5106a45548ed89b2894b147c0a285e905a6133c0a986830ab2154c2fd86e9147612942618eec8bf705141898683040e28dc531883f23b64b7a2f4c6830bd2026c341854f0d12286cafa8a548bd3081c2f4854f0fe21a2c34484ed0bf61f548aa8313028a476c4dc95f5138517ee0a2851f2aa24a2c50745e98ab2133c59886e92a1e0c4c2f487770dfa204c51745e9840e476cad845af86da269c64c836d134e1a0c73b436d93361b0c1b689a30b5e26942f485412bb2486c4cc89ab0d4209cc2ce89a108ba203c8df87b516b6267a2f4d355136116be4cd85af0bd20bd44cb868726ad17a62d78629133617a41858317136253244cf9335134117a62d7862906da268c296899b0bd2209436489a9134117a62308c4c86db266c1b689a50b5e4d544d89133237e151490d8999133e26ac13985310b3a1a7c02889a086db16bc1b691330bd10db62d7899b18b20db42f4c6e313610db610b8997268a26742d7899b239e0db44d044cd8f2228ec3498a6281df133407745cb82d224122d5c57d0b56576423dc57b0215040e08186e308f516de05896148b57044c2d540e581ca3b4473381591e3915f6089810b0afa15ec89385ab8d8a22b22bec10b02261b8c00182628227042c2be857b097e13043628587096e044c37186c50b560c2c31495d909da26c44fc86fb042e272a089c2c5064250648bf83452566044c802868528f6452401280d9273a228c28a45ab858a085c5bf457d821612dc924857d0af61b8c2d58003093e1af434389cb02c6291c51d826d0212311c30445ab8dc6042c25b800313c515f608584b7000631240858505096e000c3718a3b09da127c001821713c61af422e86a1141a272c136877f0a6b1a1452c4121824217320f1c10b096e000c08584b709da0ca42b281e30a6a0bc463545358d8a14d40f1c6e303c514d63718b88818314d433180c086371a6c32c831a8a5f1b8c5dd44d1892a2f248b18496890f02b43a487a3249a19c412c44718a5a14c45db404d84da01342384033828a09bc17a86c900662094309954a88ff1774238447b8a5a2e3a18dc31b23d5118e3508c4e88972f2c1a3440997821b9c188432b834a2242085c10b06561024182c50b0a0e112c4f68a0114461b0c3418a43050e275c8df95d92ab644cc50983050a3229043fb8a308897142c276844b13ca27f43418a09050e273c8df955b226627ec1828a0712c227fa225c46308f648243ea91550fa218ac225830488f746fc4f3827b0609118e4f4862b0d1246fc5138a0f16a60c12225c64f05851026085929506550f964c883a314a90f7e18093130c82083496b93ad275e01be03781f5259d0cae085850b0a0e1a0c193832b170e0f7c19543278d06142c28382a10d122e1c150868307ca0a84299832687bf1a0c1ef83e58dce290a1efc6e70d0627d45158317028a5354182432b8d0628345318a47145e27e40a2948b25d90c9e1508683064e1f7c66943278542192c34187d10dfa20f43738a2b14aa431c33289df04024a9a161c207252219f42e24137873e27c2085c3df026e036c032857d09da5764161810b064e0cac28291cf2b7e0452195c57d09da5764161832723a6486c9cd851507ca0dfc204832b086a02b42988d791a02359c664814508d627a221ac9d11942279a204c9a113360a1c4cc437f935a286c056837e864f486c22486610896153c8af953124f6045408b8073004a00742fd838101620c9c1d88434864f0c9c80b832b0a5a1022193ca6114b627d44d68a37148618a4327859d028a081c2308884821715f4aec921b237e1b7408591cf0a2a1134193849488131bb451c43eb8dda27da1bfca5b13be27d44d6879b14850b0e8df82c286571bb4522432786fe0c9c012940084b728dc4ea8a21050e27aa09bc3df02a61414032944d0afa036c0a995d9126e096c09b912922c2153cadf4137abb2486c4808137065654c422a83ad10921aac51b8a1b14b6277c4fa89071359096e49b95d901ee46fc34386dd0db256fc17286170c3e45841f5868704b50fae3a78e45161613348ec89ae87bf019406d857d224d0f1e23f847b1881)) (q (ReplayFast.packedGroup 6 0xc94191833505ea0bdc36385910a9e434c5f885450b8e01242ca819b097212d44a580ed158a3de453445c7866a042c25c84b5158a085c5344591846e029c17a86c70b221a847894591842e26f2263c0492492066a210ce9b1d7e33cc2e586af02c23b44766886d1c09091e2968ae4814f091c2c886c5064a0a3c2c88325048e029c11b8019066a097c18584d908410fbe103814507dd10863768aad169a2cec5b68b4087df11842e34247814e164411b801906620cb41928323066a0c2c21084c709b210240f180490d76166422586d70d0a07f4172844d0087190c2fb8043262a0664ac683ef048d131e5a58aab098e0bd43438af2898f081caac8b3e88431bc42c840a78b2208dc00c8325066a0c2c2f480a721e6154c2ef40a78bd2486c2c886c500320cc41928323066a17e4a9880a7239e0a3c11dc335009212d49d983790841029e90d84c721a62d445558a4d168e2ce405385371a961abc11d45f98b2215645f845e98b221b1411b8325061615042a6828f0bbf097c34386f115562ce48488af284770ffc056836b21a635e411d8d6a8b8f497c1db87cd0e89164600a832513c1154e204852b8a820122294c1450a620edcafb44d98a9e151c263c0030091112e2258598881312dc0014237864609da113c8050ce501460cd86c7161501260858592808f105c5e4404384d2197490d841721ae2a6c2a285ab1e5a471411b822729890066191885706620cb4192833506160124429961104be00640238043119a0a1c458404792da0a1c49d4043840e09cc34f81bf0caa10243a387450ec2426c1529107008e010c028401984e6584402380430d0600644b888d30d3e06fc32a820708121d1c3a2876121360a948838051ab9205b468240198b5e0bd435182730086081c028869f28ea06fc32a84090e8e1d143b087ed21360a942e39107023e07ac15e8767042e1c6400c94ed02b232da028d61110ed0126b088043008a0cc41968325066a097c18584c704e613644818049040e21548c5877516161d2492f892d0a9a46fc4ab876f12b9012613996110092010c02288c916161a7c02888c10ede22f447788fb116e4c9445540518a325844464859d0a8e150445588b100a222f226cc06100c61a0c34485f909b214a4356852a8a53258c294896c8a57010c0228ca68a5321542ef88cc89b3011c0228ffb1cd20a647c444c7ac22010c022806100c60cb4192833504be23e426389030d061a2447e85f911ea177c78f8d5702c239a2263c32504be22840228335065a010c58584c70de223c2263c5470a82238449088ec894b0c0488c83de8947128c42382f905ea29ea251cb7b15220bcc58b443582161642204c341068e0c2c8c743e789ea0ed4332820123910f96103831321961dc48ed432b8c0e1e52186c59b14e10c1687e891c8593051422f8533253d097618e90f51741084e1918a49224d083e189831f13f1023e0478683002a133495e943106424a9c15087ad0d12050c62a82010b5e13b42838659041e084c51f956d1409084e047943105421eb434492bd02864a9c100832118aa13b428385af0cb2083c2cd821313fe261c31c8a3084270c8495382a10b5e196462a850709da080495e81430f5a06cca18868304261e74500421388ba166c31888db148626fc4c484a30655083e51089fd144e2a0451188070b36256a047c683011e0a843458cd305421a0c10786e713bd083e34482a10d7e1eb43418015099a309c51b89c71412295422e826d0b362ffc39687cf0fba2cdc1f28a430a0e1fc2047c08f0d06005413186e713e9023e34182d304b600541318cd30c96083c283868b0fe2023a107c64b05a61a0c00a84cd0dce290c295831108121b545c388370d16446484d83070f89023e1698317252620dc84d86e70f8900561078003011e53041868609041e00542d7865d10b64a5434183050d161fc4344865b040e456c185921b0a32096c05682130bd2176ca69892f037610dc12e85990e8e06243b0872124b6275a109c9df0d62290a047c30d07fe083c00a85af2436146432e885b252a1a0c2a88481011e096c3798a0913be28ac16481090d4222a4263408f8c7e30e4284862309d21fc40478212861b005432e885b252a1a0c186933f086a286a186c683061a1a3c50d430d8c121a0ca988481094a3232107d29504ee005490d85450cba54b42a7820f061a051400a85af040e486c2a2915b0616197442d84a513b21fa42438774861b005490d85450cba54b43418a430de628f200ac6830c12005418683e7148255e42a943e7861a00543048683094a292c8998552861b00543048683061a2864330885b0aa50c3600a868314b60c345208a350d12294c29483b708c21a4c30481450d1613644e284430f9d0c36a6086f31495005633186090bf60814186859d0d86192431680150a9e16bc1f389d118b2179c95889d70e8a571c84983b3139d0f9e2d7854f0b3a44ccabc820f0de6179c51e420f942a129450940158cc617842fd830d0c120054107821710b619842d789b904c20f9c3448a168d1f1bcc50a420f80064a544e889d50de62764a6094c90a8e054c4eb85af028a14b4130820f06623aea00ac5fb0c5a19243318609040a0c342ce86c30d0600544ea95a70fd6424c1db868e802b17ec2d78261042e000c33185e10c1200544dd83e70d12) (ReplayFast.packedGroup 6 0x3b60a289f280cb01942cc40a7879a37bc235907280a3151402440439d0e403414c8f9e803303b400c83350086154c02880ed008654c41638683014e08dc00c8331065a0c9419a825f0616085c07f921b0db2187432381e30a562c14585813915520bcc0018a67097612f4562413982721fa45eb8775037e57820f1c6bb0bb64e1c275878b02862b848b98c2e81ff03b4021953106620cb419283350dae152c07f852b022e045434286bb004a008c03a807306fa22e498a40ff8086152c02880ed2a620b1c34180a7046e0cc419a825f0616078c35d8685270e07b41138ad7180e04e405680ff02b21e046894227aa62152c34281ed0d764e1c13986c304be1a8408480ff144a2b84186845d040e497c37f868081ff105426e80ff0aea15e471141ed97722f445df8bd30b361a320f1c0430a96000a09cc207299e1fa2028c21700a2010c19a8323064a0cb41988019046e03b416381e30d0604e42769531014e097c18581ed0b5e574412a41ed8de23ad20f1c1390d0654b48e7854b0cba05540f68cdd16162b14378856e80a30cd41918325003203b402181392a620b1c0538237065a097c185953d00a2078c61c84e1042e089c17284fd09fe2c045c5843915690b96512850116062e3421c8ab6844f0cd41918325003203b409c9531058e1a0c11b80a704e60c2c44f852b0d0a0b942d787d7082a081c75a959883c70cd4192832d01da010c163953d0646006409c80a7046e0cc40f1800300a21464a9e95310d0e1aec9c384e9082a050c894948905ea2a9c5848c131621078e19a8325065a03b40218323003204e419886c709d2078c34386bb07161a14512920727264fa42b441e3808654f40014051aa7a1b6430e84e72252014209cc1e32666150430e84e2808703b43418237014e09cc00c8331064a0c8c19a825f061604e402181450b5e081c94887750ee61ddc3a486fd24be089c1f791bf03c6434c11d84a3176e11c47ec44a389ee541c28c84c687df051451295bb2a0e1a7c28c921b21e62f32113c7b7044e28945e8854f1832301a113d1bf1772089c24f84b7121a2efa113d1bf021608ec60c8bbe80870c2c19a8323064a0cc400c8237014e03b409c868304e6010c56e8ac715b2078c11d8ad30d42117400191bf157a1a0c56e825f0d0e1aec2cc8aa50bb610dc17a95110c021934113423b896e129a021c30b066a0c8c1928331003208dc05380ed02721a0c02184ed0476044c31486fb0d0e2c5211dcc1b237e042c44a84b70cba243a021c237040e0c2c19183310032029c07681390d0609cc12f8043183646fc1f78bc680870c2c19a83230662006411b80a701da04e411d800306160cd400c8237014e03b41918331027208ec3438685008646fc5128c01162a3054ac486a105ea2e52021c0ed06621aec0fe86850d0e029c11b8019065a0c9419a825f0616128c22585930b321b5c17283ad008508ee12f854f04761a1c25184a78a8a164a251cbc3162a10e617a95d08477097c25b84bb097a2f0c5628a8f2ba104e609c823b0de21a0c3618be70872300c35092eb0f761a1c3da8b170d0a253c60e44398c9e081c341825f0a9e2f1cae880ad24be149421e874b0dfe4564405840b0c0619cc2ed86bb042e12ec25e8ac5094508ee34186f115b904e62ac868304be051428f823b087204e43788acf094e299c22f87d10f9e09a413388350fb21edc302860d17ca2b5c2a78c6115861aec21e88868477147c0a28273040e4a443ba87770e921bf492f823b0de2129e269928b1166153c5ee423b84e6147c27984ef1772153c5ee86a125d623a209cc205213220d422f8ace81db0054076830b06460c9411b80a7027208ec2538ab315d5129e12f854f094e09cc10392910eea1d2492f8bd9050e2ee2253c27315ba2f1c10383efa4be1d1484d94c3220d08ee00a823b027203b40538237064a0c8c5d386a102124bac1f784ed237e12042538523091212a43da82871566448c84d909517cd0fbe11d8019066a136400a813901da0c941918ba725d6029c08486a10476198411b8273066a0c2c24084c3094e148c20384150912105c3de876524b60a8c0dd85d927960fbc21c893909550fbe79984a8847708ec192924921a604e407680a7046e0c8c19a825f0616054c0578519002a0fba11dc015064604e411d83250a3203b4053823704be0c2c1f7ca61050e2f9c5d38ab307de2ee217bcba715662ee42b88bf884770cd41918325027208ec00c8049090108ee86985590aa2054c0578115249201d49c2878a8273005411b80a701da08ec09c854b0a9a1204192832304be0c2c5d382f717b22bac5fe80ad0cb61eec90c92e2827308ec24082c7047654c4192832d046e029c07684db08a2486c19883350f1614ac09c801514c114ae92493b3239d136ea9c8a6105ef0a1c51642c7aa62434a11dc335064a00642a0804924360c8c26c823b000503b60768019066a0b1c5f88019064a0c8c19a854109b215f490d823b8476473a163d53d000614ac5f841399e2a0b1c3568139109103b626d8237014e09cc00c8331065a0c9419a825f06160514076924b0eea1ddc8aa87490dfa20c466b82f717e21bb400184d90092146421089211fb22ef2210cac129422b5217bc14517e2153c86985452436012458584b9096a45845628421150d03b611b8019065a))) (q (q (ReplayFast.packedGroup 6 0x1c617f91190d062a0c55c826105421a0c17f91190a662a0c2cd868904822ae418f82030c2a2e441bb838f00e201d403b8449075606cc21786990a862e7a1d5c68305422ae418f864b0d7e17cc4b3865f11ba4a9c59990c710761d24aa68259076244521c7c68905fe44641508683071e4b240d9883b0bb645f45468391842e271a1c7c69b0d2e1a645998baf173e0c843e9843886ef0bfc88c868315722a0c34482a117ea242425681b30d2e1a645d78439173d06ce10182a1063e0bfc88c86832592430c41d81bb22fa1fbc9df8baf27820ddc59981b3138d0cae299832a870713c427a8a2486db12dc21a4315829a13aa188d601054e1a0c63942a7ac021a0cb1086f314c5089e8088fa505323a3a0e4cb21138d06de94584d5076a27f202fc9170ac6017a099c227206d033e28c9216806f12dc01b80cf0c4a22b2067c037026612dc24f82a10f5a0bfc34480cf10f21b340a1861922ba1b9c52a8a091286290a067c0370d121a2c3d682a1026612dc24f84ed0a0e129437389c7132229545048a43034a117c4484037897212d425b81b726860e0c0e4836d006e033c53189f9132a1a2c34489cb14b2178c3ad40cf896a12e41c181c9006e12dc188403789861a2c18387f10d1216242bd850706860d1c16082a702a600dc06780ae86231b9c18a838f132107261c181b703924d0c09984b704c6049c41986e706220e443f8838f0ea90e46276850708ae290a1c7c9f5040a1a2c3449567138e1f148708a54870706dc9a1838e8393150c1e241b7826612dc0db89f503924d14521845f07060dfc1c7c4b711590dfe899854f06fd0e0e3618a5b0b3a0054285868b14c61a243f889c70d2e29541c1899104de4d1a0e4c4b7036e27d43618a5b0c9216740998a090c5607241c784ed09ea1a243f88a4314aa0e0c4c8853d09c6444c10283b129ad0e3e09984b7093e1a2c4e3826f14b600545318697071e290c8ea8a1b0d120ecc21d8a5507064db21c7c6c308be1dfc31b41c9896e282431589f50d86167453081c913be1b8c53185450dba153c2d7830b2aea286a0e4c4b7226622b20dbc6ed036e297400a86e714bd06de09986ed0392167434881b7268a0a1c36186e7061a0054285868b148e1a243f889cb08be29644ca826f2926229a0dbc6490b3a04cc37681c9050e127c37381cf061a18ac00a838f148e1a2c29e850709ca138c4e588270fe2050c1d8826f05e206dc4ca438f802a117c27a951f25d90c364f0913314c9073e5058015141907264fb8015193904ce25b8a2b026628bc00a8428826712dc66940d58c3e186c06a4059a83245fc1628321286201640e481cf068a07bc0998bca839f037c09782e50a920eac2c6830c839301648bf82c5064250c419f943f03de0e3a02cc2c5064201640e4818f01ba0cfc1c882c5064201640e4818f0d061aec342962922b6108a0e4d43122fe0b14a0c8059025e0c84aa3833f039e01dc0e481f30a92003c3b484c5255a0bbc2c485830c3e1884108941d01620f041bec3d5085d073ea0c8059025e45fc1628321084e0bbc885861f039e0f5c1be8548884f04bcb1b876909761aec342839d07ae4c9c8ce40598b561a1419082c50682152400784ab28324a6c8bf834503de50c49be8683084e171c25d80d900b215ec959813e80b34acc95682ef227a0164a9091990ab61b8c4c98a57141627247a48a2c8b8f0c8416283410b561524007917f068a07bca18878d04d516ae35982c506420d148bf943103de09ac34283210d0658a48ad8065084512ae8bf82c506420d14a18806d2a8904ce09984fc871f152416283ab09560d020f0c2f303c102063d88080808b01141c74435808a10d2024c04500910196022806483c701140f14553808a154a028c04500a1036e02280da82270114089410b808a042a2c8c0450b5515f6022885c8adf011463143d7808a0f5a2a8c04518c1015602280548a9b011448f452b808a590a27fc0451a5513f6022894a89e7011446544ef808a30f2275c0451745136e0228b988493011412444d9808a2df2269c04517d1131e0228b708987011456244bd808a263a25dc04512e912ae022896e890701144b54029808a00a203cc04500f111960228862832b3b9c3388eba82f305e4709406382ca3432030d0491ce6120c82a405f8c62119202ec1950fc101160228883002a1a0c43e86e71115011602286e31115011602286ed10f9011602286f110dd011625588572c2221dc02f805d008a01840318e290d0e214c2d78897109512ae8df885f2c2221dc02f805d008a01840318979224e38a4343854510a6212c370886689530cd49ba8e451ca210c2253c5dd26d9128e2a0911109cd1286250907888f719341d9843b081511c61ff80b711ad119622f83b5241d0e3e2bf847a86e33a2c0ac81611dd651446bb41c3871e170c0e1837088731fd4952846512991016068957c8657117c34d826d0655100e31a8734880303c491643ef875a01b440a845917ee106c31143cd9266291c2988a1e87234f0c007878c871709fc9f6884286fb31442e9435ba11e1252186c00f18090b961d6894c858f0e441ad425584aa352c80684032011095612a8d450802351a12ac405197108de13691e6844f403c13f8df683db11a407c41e3831e063403c41398a0249e2086c89f05c2522207fc10d0931) (ReplayFast.packedGroup 6 0x18ac1e58437125210ec07a86c5028e287c0a485410a8a284c0018a1109f21c2c3e887d522aa1bb450d80650afe053c4f38667058616ba0a7c4371252000c0328a11123225e44e892d302120c641918e70829310ec0a38a1f0292449c4f341498876051c50f85af2bb2274490d8a1901ea225c4dc86ed16d5051e37180f58876287407a80f98d06286a07ac43b143a1b9c00a8a1e81e71b9c50f40c7963a293a04cc2c504d2099c25d8549013202541d6810b0d0a1a1c02c80c7240e428c22a83bd0c863044076d0ab297a053c17140c784d2099c25d86850a92026404a84d92712556c0858593018e468454c8556818f0164162826904ce12ec2a48099012a13640a9810b0b26512434293892ab61a0c0e590ed073a03fc2ab91af088e08a48cc83410556227a04cc26904ce12ec2a482c50d0a1a1c12f8059031a0cd41eb8967055e0ab464b81bb2266263424a85190b5e09dc107809901672964050c005148d02662d782070c96430c12b86770cf21a5c3a28a4101da4a7a04ac4bb021612f203fc09500b201fc4fc40958d0a29642cd82170d06299435e8a2f139602545c4820d0aca208404c809fa6e201148a0409993c609b40a58099013e28ec25b91870a7a48b4024409f88f204248948e2b1b1209f46c2409993c60ad48fc918714761a8460540958b5e272c4f1826d0b361af451780950a0a4d146088a3b0d421174340876522aa462c4fc91410aca44a408482a31c5a362a04ac9e304da2834a8c95ed06b204e42ed882d10561e643b088d10aca287c9df860b0376453451d407f842e272c137868314ca1a1452c862f05a62e2416285af145e081c03f9519041e566203fc9cb0d0a0ef428286431822481ca5e809f014216bcaeb8a1f016602b46a08d1b050232fa019c0331472025402f85af147646fc508807f012f28e4019c0150d0600cc51d407f93d61b8c51d862900fa28c403f80958de228ca03fc9eb0a82486caec8a3513aa096c44b8687137901f618983b70a6205142f3867b0cea19f485c405f80661a0c027c6e3147100ce3738a36805f14dc2d792d1015a54ac6b58ce701f23322006c58b02150016017868314ca133c517802f000a00cc4e5800d0b4627e410682fd2626305c04f8c8b099e0bf4a18820d0d0621d4321845f0d8225e44f1847f14be436c50f94f30fa21f3c3d18bff147612dc176815101e22b241b4849880670034027802f0d06272c0198994809f00bc3418a2f099e21d2019c9f912f229942228033053500be01788ac80671d0443f402f801a133c03889f8805713dc019400d945e051401589cb132a09bc31982f3040a003416e87750d0645f44538a62805728bc00289cb0c4e0c44006c4cf14ca21d40194005945e00ac4fc8a0d09ea0d641da845f001a272c10680050fa21f3c37e917d0f5e20bc944847505064d6c0278a64800b2834002802f0fbd013e1808641239100be2ed84cf079a058c95285dd14bd00ae506802b0f561e4c002804f0b4e272c0d185a5005e09bc0068215076a28bc22f84f5256a2f3c10c846f07b2031c141839b11121be48b7939f012e01fca6f404f80561f744a48a0c805728343e59209145d003600289cb0b361b040278a2f08be00ac4928923150a2dbc31981a504de0bcc10285e5012a46a4111822503d201f402f809901ea1c44144890b0e661d643a9814722fa42cc39685b126560d540068197053e092c079409585e609bc0d2863308be1cf439f87870eae110c41685b105120a1423686a724d22ecc3418bb480fb0814179826f034a18cc22f87050e2201f404a82250e7a1cec3ab844321660a1499586a7052e0e9a079c5c10389025602f809880fb0814179826f034a18cc4858c930292026202fc2f300fa0ee4100402b809e28bc00289cb00be15640798095111200aa04ac1e903d61c244fc402b87461f943d9821909ea117c0d288911222025401595cf0bc614b4a8b40f3809e28bc27a83590c620ed400289cb113622740de8a77153e1b240798402837b00142f186831539017e02f8631034a06f42b08bef186506f60d286311ece1584618405f87062a2c54b805f0ace245a079c82d105645f43cc87af25120f74a1b8219034601f41cc80c717c1013e2d184cf00e2156a002c0051419002e29695fe800b28bc446852d0d82272c517845f122a13d442683b526da031c1cb91130fba1f2ca4b87e50f662f3c10c835901e601f43c7843b009e189c13c8363273e1c44386877d241209c4002800b06961c141b9942329de06f41044271871e09c444486f6871f166c352872c86c7272c2d1821506c60bcc1bb855a86c728bc27a845f1396444c42682792a860ed49b6849f111a14643ee86c1099e0e3c2cd83630d521cb21c7c43704de163c28a8377854227e213cc6c108be245444684f5109a0ed49b680c7087e0e5c88987dd0f96525c3f287b3179e086413c84b10f8e1fe437a427986b2189c7b386ed2bda4e7c13c871108fa2e72120d42524d1086622f84f506b22f3c092846e8403117c102826f12160b743ba877722fa1bf484b846d09ad01be10693ad262601bc0da4071854201c437381b38d0628aa038c6830d12309c52a8c2705fe1a0c471961922320f7c521859b0d120904150864b0d0601c427a83590a661f7cae787d10dfa1e642e2883d0402086486392a714f1)) (q (ReplayFast.packedGroup 6 0x3a2107c0ef041e57e49698c6f00061d0c4e38aad16560c4c14d420f82420a6c7f888bf2041026613d8099052e085c0c6833b067a0cd408282790b5e083c142c285053731743ed4285abbe271a13dc18d067a0cd413d81ef0559026619e833501320a1214bc33b067a0cd49138285aa8e0ab213ec6dd008a504213cc18d042e0cf419a81f507a2026413c88ad04f757e48ad8c5b055d09e6344962c82b71b7445641038206056a030c49b02c6018401942718b5e316418c89cc844f38ec3358227192a1abc7c1829d1cb5096e637874313bd095e25f82298bde1aea112c68904ee244c05086e72ace264210cc64f0c922ba2109c0d127de10ca104cf8f08e639c414c8ffe83d70ebc4a6410181a204d4af293ef0201064e0ee819304fa1ffc39882b883b3035c033835683970aa40f8935f118906a614993a5035207620dec1fb074a038401a41a383fa134a0d0cde31b3605bc6c9419da03e39740bd8d4e823704d4871403d823600b401e838d17f5061642c8149829205d40b88cda829333d40bd8e06818f12043418ae0809b013458f80c6809b2c741f6804d13de16bc4e0826f0292061402689ef0b5e081c58e8eb5138209bc18980c70c5256642768b9700fa02b451e953d146614dc4a390c113b2041c7144185809a27bc2d78207163a3ad44e0826f0626031c314959909da050c4b99531005e42ac5014149942a19842a790f32a62216c5198519147a3f644ec404d818e06144ec819d131601340a481a1138249a4371882d14a21d24191821312f2471c18c92b1142905260a481a1818e1b8caf18a5082930684026819d1316031c4e09269104a422c0a48a3d214a068c0178a028293031c0ce898b009a2704934882b030a27641368a250d7a117c9338a4b02924d9c52841a3834206144ec90a5282e28545d08a508343031c58e85110dc629442a59126809b01340d0802f140613b458e80c72806505ca10404d946612040c289d9018e1af4512845d0292294400195e3267616bc4e0865d0632013452541a1963a0fb4330933a833b2c741f6832305fa48ea0c2c0c700b22fc20a4c6cf02732c741f640f585e257b2079c64b0c9a2f6a017c149005e0194456407f806e0122032c14900fe01943718a2c80cb00bc0a484230d0a03cc03f853b0306052403283cb096e1a1c3718a57037a0d64522853d18f6067483390631bd203d4234906a80ff00bc0a480f300ca29945178501030a297c3428a59123a1e5c3c9879908461e1c3e5882d0d0e4a24a4f81390536068452382f100fd06160a4802f14ca28bc280806501e60ecc2538534830700bc0a480f30c9a053c0c18a65145e14042d780ad030a0d6429a418381e600bc0a7814900ca1b8c1d9864d1472060c41d87a3081602b42d741838d32205c32b89e100b227da0a7c53b0a6e28ea09bc571021214dc1b5867e805f05241e5802f0a2e011490d8183026e296c3768a5c826f060c0798149005e13b41e58517008a145409b86cf034629840a7830d0c4a16a20d1c149005e0f2c28b818301e61bb435e80450c5657644ef85af24fe081c89389f4830701940798149005e13b41e58517008a145409b83b3028e10249ac858b0b5e4b44893868706660cbc35d80ad0d0a176c6a8936d22d104de3158a2d085228ac9ac830b0b5e449c34389e90df626ea017c14901e60f2c0d181830de207ac5158a25081216bc05681cb144214dc23d879f2246472c51185410946163c2c995d9026e4e04894802e83971514a9e9199039507ae0c186f1034607ac52682092a7a4d0c312837e841314040798a370a6e08242d792d104f602b46bd85411485082607980030b261504521827b0b5d07ae0c185010de207ac2d783cb08a203cc032827b015a28f46b8953d25a21fec8f790e683d7060c28081a301e60f2c20481cb0a321504280864d0b5e09ec056818506b207aa0e5d21b0dba163c2c98323064a56fc8e984d10b5e4b4c0198137015a54ac5b48d7a8307068c0a480f3145a29841048409039616bc51c853704f602b4522847b0a824d6425187a70b260c2c0a187250312060a104c14901e601941e58451018e13ec0e58003094228e20e5c5af2a7a072a0f5ca430d0a28fa0d1c0f30292068c21485af0dda072e13d8a448347052421486a302922e5c07981490dda1504a9e814f9472486caec8a5d13c217845b04149802a03e607c868301e601940a48a6318e628ac0d1868914aa298c1ac81bd14861a2452a86cd280a209c30c86410a7a26442668a3708ba114c0a789f4837b13d418295368347298c2768507148628ac3449537060a29520a4c0f300ca1b9c0a4414f80e24574047414987661934315868914b228bc2f1936d09da1a2c3f882a1029209da04ec015013903e600a8689042e03cc1d9864d0c5603e417f8307029e09da07cc689042e1a0c07983b30c9a0bfc18380f8832f1a0c04dc6c5018e005404d414f8dce0526361899513962964102859b29ae229a07cc9f51322271c5318a550d860814aa687752add03d622888c7001903ce07a8a1d01e603e20a3c409021503ce07980f5002a287207ac35301ea1b8c50f921b224e576450c85af13ce27443438897137103d628c86bd0dc61bc450f8a150a8215143438a13142226e438584610f9e49cc17c82f51306279ca18933b13a219749608a1880cb) (ReplayFast.packedGroup 6 0x2724378804d137616bc31489b92b9a26fc03e9335286a26d2149c87113660a4c99f8294852716bc4e28661052626f418c81bf21e654c436d8519137e0a6c19189b4853711843a8429385260a56026801512350a4e2a789b90a8a16bc01789b7268a26fc00a9127139226d4147c62900f90a160178a0a84fb200429582b084f71764a3285d4817f09ec05f8c9084f734c40628c5e84b73e447e5824d1abd095e46a92d11a5108be4f08a5d045709cc1038655037e465c3229172844f1b0c40641c383be070a112c3170591083e3458c7e8413120c18a41f5808a4faa0f7c86100e107262c28cb0801b161c00641a3867e004c1a040a38776028a06ec55116c9019628b805480c3149c28f96050dde30a2009c01301ba58dc19a801300c2068c03281c9067a0aba0e4c015051d04d609a86f107262aaa032c335067a068c8ad868500ca04f4ab941a380c2004c06e833d066a068c3418191025e0abc44c41a3802602220adc38916aa50245ab4135965a0c4c5574127939a26cc17a89e081cf136427e86ba80c3018409a806480c30cd40308013253248fc65d40bb88020ba2030c01300c202663418015011101862d7808d05220cf419a80610176456c8688f7d037e27cc19a915b067a0cec7f880990de21b6c33090d329e22f5a04cc013185e0bd410b8b1a80c316bc046801306760cf419a825f00c2085c04c82732b661dd43a480e70376193c88740e781ba58dc6374099852202648ad90d1246e27ca04cc29101ba026414d81f5033231bc7c2812f25a606fc61a89f30aa20f5c35d409995f62bf43728afe80c301840098099042e09fc57d86f115f9026600980dd2c6e0a4404c90d1066a456c05dc013084502662d7821700c209fc091808d0026037419e833504be02ec14c809910861c6c38e87130eda0af457681d71e9a193c887874521361fa41358215045e439464740bb84fe037471b80bb1cea1ab44e3944b0d7502ee0ee827f024613cc73786af057a1d9c38c872f01ce381c9ba8cdb017638bc2d092e1042a503c63840bb83fa32ec10a822f18e202ec97c40998d5a1abc7c984f31f190186030812f00cb004c886406185220cf419a806100ca023618c85ae80cb56340f7801306760cf419a8dc7042e066414d8065138e02346ef86bb009a15d42b585631bba37846f183ef09b1023609e84fd09e637743358de480cb1ab43578de509e6377a030cc6900c236dc14c8d8c80c30a541498d8680270cd419e80dd0676063410b80990026160c030804518aa4de487482e908020194093808d08e60822093c5af066a0cf406e833b031a085c04c80130b060184932804518aa4de4874858505d210040328105024e0c6447b80ad0d8e272450e829b0a7e07d445d81b52332078c1af83fc824f0cd419e80dd0676063410b80990026160c030804518aa4de487482e908020194046c9e113660be4913897c80cb01140828c6f13a615a40d186bb04b5018604c827101320cd404695f925a6532486980130a82011419d941100ca01840c485af045609dc363807b0e422912046c06500c2004c2c180450a32063410b809906760cf404680ef0986049c35d85db0bd6056c6338b2e82b716bc5c4864f0d361b5441d87ef0dc6465c52e412780c2085c19d8013008a0194456808d8d061fc4366861915620892032c0130b0a160c022818d042e041404c833b067a0cd4200815301ee15048748127011a0a6c03286890d061fc4a028909095a089a032c18d042e041419e833b066a03dc00981530a82023414d858509c214fc0308583008a037407788ad0d76068ca3c8064824f004c0a9853f0a7a15040a1818d042e041404c833b067a0cd40c4815b024e0a6a0adcaf115ee2a84577869924dd049e00981530a8203dc046c217067a07d40da81e30d12095c4564061802616142c18045031a085c08280990ab20cec19e833500c2406480e8ff11b9e406c1cb8a7308d21abc25987c70f821db438c8aed25ce3d6c7648199080231bc15d8f8480c302641384013831a085c04c833b01ba0cf419a80610dba056c0f18cbb097608a435d85eb2532048406e84bb16ca4b4c00981b5003e03dc05881848027041406e84bb0d7613644b3812716ca4b4c65d829b03924c6496880b1011a004c21541c994fa06140a9850500cb01944db415b866a018436e8683031a085c08280990676037419e826703ea07f435d858d096e4b4c0ad926501d207242b2829b0fce26f429c8444839315940ce415b81de12344954061831a085c082809906760cf419a8061024e056c13381f503de09ec107415b866a1b7465d80610fe222b2093c4f309b2163a030c33500c21a240ad4061824e09ec0308589031a085c082809906760cf419a827d115a456c138829b138e072464a905684fb0634082827c841f083c13ec27d02420a12093c1f503c609ec2c5809901ba0cd414e95f9053e48b400e80b106ea16bc1318471024d0a7e2c48496853b07d406e8335053a4b4405894c9003e4ebc456429d84f60a7407b809925a60cd436e827b01320cd40908184853b07d419a93af02b50a5eb05807084f70cd436e827b2c1622b213dc3350dba09e603888ac80c307f406e833504d64a640fe80dd04f20cd48ad818d12ce162404c833b024222b4413849525a6018213cc50d0be61a2445640e9a81e)))) (q (q (q (ReplayFast.packedGroup 6 0xbc506401f80c2028409080a101060ccc0c7805f03e2073400f802301ee02c4462818480bf16bc04183330672004c09d8087098e1a0c166805f001a0e7c277854d050a4b4485a825125a61b1c0ce405f898e12fc16682cb0d0602840418333031e0ce400980a512aa0d845c485330a7214ec3718a4500be167c50e40a58276259c24a92d300660f1c5c4853912a9028619c818f0666004c041803b01d24de405d8297010e131c1658cdd054222d42b29265033a1f9c222804f8a72013a041c083014201842b240a18142020c02283330672004ca64915b014a09c49bc92b903a2507c2d782510d8e30ea052c3330672517c0c140a1808a02a419980a1299257e48ad8541143a28e452e8a450ca617842ee82df14c10286041804501520184532831d13c1020e02280a90276020c2c18333031e004c2ac80a102b60294826415b82b63f140cd866d20a1066e825852b2c9240fa0adc6710cd63f1c7e681ff0a56259c7e08fc3079e119c16387850a0502a6199833928221a0c04340a18276020c02283330672028405486c70ce23eda054c3390666011409d80830142004c052c6711f91028680c86c72099021e19988ad010e157c1938c54810f0ce4456868922320184199801305a6098c3738b87062e334c52a83590d1632942fe8367208a19b47e040618666063c19c801302760b1415f82c1115a446434480610abe021c18b8a59141a0284017853f104d01860c78060810f22b434482b52b1e4464054800d02b6066c1078641014a021c00f938b288d02a616988ad0d120a4c3f880a9049e143c0dc819b193d060e15f8293058a04ecafc86dd002a00cc28c80830a8216bc0a8826f0626060c70a82f50d262b9452241838672056e7db8671203105461f589f4829303c43b4812f03b104ce9a2853f0786141431d9145088e0fe41af931927f9040e1fb858b07f503f68d984dd00e207d206bc14902fa05fc0bb8ccc817f33fc0bd8e10814f486cb1440838b0a513a032d5c10411018614b93b7215d012e7af8f5905063fda021cdc11b720934663403b804e083401d82ed01ae4f2402193792446068c342938a8087009c106801b00760bb406b93c906661aec0fc93810d0e50c40cc840127c64c64893804b124e0194271944d008601342b385631d0605ec6b740438d0622640218061026601a62ba804c80c315cc2ba86711fcd012e19986bb262616e201dc20d014e00ec893923f052e22b201dc02701ae08349e4804b27c650c4200801b03460c8c0cc80690046052c9d7803b090206342778497020616e4217403b880215641fa85110ab2056c030803a80d3009c06b820d2792012c04193e303460c8c00d81512a7230d4032c18d09de14142c7404ba86204ec19981f724460b4200dd431004e035c106804b00ca0ccc96d922300364f22032c04b004e035c106806510464f24897806905d50196025820d00ca029e175937100d30c8c13c40658346009c98c93e3047a012c09e80d706460d5c8c48cc3202a019401b8069041257bc0d6939c80d30f549c1961480cb009c0329189085d01960fc8248809704f401380d7041a449c17693e327920d5c8c48cc3096e12ec80a81f9035606bc9ce8209282a0df201dce911f4e0a648094027841a310c12282ab004e00ec02585bb0b12144a025c06500760aec9a6804b047d0196032803b05764c4c91f821c80cb00ec11f934d0576009c155820d048a310c25f804b0b1a078c0fc84ca80970d1c989938a807739442718027055600ec2c485ba8077391462180688063162408940278062009c1068b288063310c03284351c8a01a2013d227068e083415582ed004e019411f86bb03f2176c2ac86a305520914621934d042a50c415d818d03c612a40c7840121d603f49ba84d307ae259c1c38cdd0062012c0538255007614dcb258bde807700ec6f79073119e0774132827f017e1c1a053c52f1771012e0c1804b13fe117415c8537014d0ae635e8bac804f0194155820d1c8a4d3411f86bb03f20bb4a1882bb0952100487581b5092e009ca32912d2629019615580650d760834594806505561aec154820d05ce0bb4a5582b90b26125c02a42b9841a0914621810b0a2d0196154820d048a310c7288e45269a08fc0fc83ad0bee0ae4161845126360dec03242c3847e394410682450572012215ecdfb04fe404a15cc3ad287a003415c85b885771a1c155426583ba44dc7468fa31af23f9c08f826483bb079c0ee8f768573138c98942ab8552310c45642a99c8a0c8c36f41879b4e379c6598165030d0a8686c82e8849f1a0c344801504ee143c3848a550dce29620cdc29305e6143a0a6c14d0336093c0cd80130415066e150819b06620aa20cdcce522824e04150819b05560c8c2d787f1015a0fcc026853f143a1b8c50f42a186420ae410b8e4b1b223394732829305060a8471842b9842e45049c090d9046905368a0814d26ea24dc05b8e851c4a15e4ace804c8557450400982ab28a2082a155d14106620aa45fa92f48553395c1548e64854316bc0cc82a08553364410b829e8543093471e429f84fe0a4a127cce51c9639c412785ae853b1afc34d8809218d012e4ff8b93176a2cd455d804b17610a6e0858598852b39843388e4285270a4c4e586e7138e0a5434189c8852b0a4c37189ca85270a4c01789b7002a) (ReplayFast.packedGroup 6 0x1aea038c7e90ef24dba012c1d1039e2fc40d7809d00e202ec03e819d004a0544a644025839e074405d807d033a0424350846108f206bc04e8165035616bc0568319032e22bc1b48a5b05221af432e85d9004a06ec3ae82a5186e4a020cbc09d032e01f20d5cb7326ce2f520b2c1cf03a202ec296807d02121a8404e81ab158205940cbc26d0721059623086bd08c501f60e880bb08c214b423c81cf0c5206bc04e8197035a556c10b89c702ca051417a826f00fa1084573869d157d01f613784610d7a01f4189929d29b22f520b2c1cf013a06bc0d6955b064a074423c80bb099e05940cb852d16e627cc34e81ab2a1617220d6c19703a202ec0e78629035e02745568b3b0c9e02b403e8b2b0646456c5ae836b126213dc5a04197839e2fc48df81ae8177073c5f881af013a02ec0cb91bf178a44d459d41978176065c0e881cf17e206bc04e81ad0a8254c456095f3063219240d941ad8176065c32481d1039e2fc40d7809d15b62f1418c94c9064606cc5bc4197839e2fc40d7809d032e308499f8bc4832f073c5f881af013a150490d953117a902ee0e88479039e2fc40d7809d07fe14dc0cb81d9052204240ee85410176486c96981ad15cd077604e8a4283b307642a08b4d2ab630820ecd5d924362d720cbc1d10a6e0ffc0d784790006073c5f8809d0b7e0dac0ec81970a8257640248aad00264b440568d3d1ad619b49838d7e832f07640e8836b0a6e11e40e781af013a2b6c5a6832502ca085c5bc89c706264a74589819683b307441b585bf0a6e19341ff8479039e2fc40d7809d052204240ec897f15b507662a080bb00264b4c7268e7f0cda4c1c74a41d1839e2fc40d781d103ba07641928183268602741bf41dd813a28da0ecc1cf17e206bc04e95f9146d07460e78bf1035e02743128a36839f02740e6c07114c106ce1398939045606fc3b1866d2bc106be04e80711159066e17e8049002600ea0abc00514c90276373809d000a22b204ec60f0dce001437681af013a153c89993432bf2060c18581cf0bc2055c1158b4f03362cf20abd13305a62aca04ec60f035e1b9c00286ed013a15042a381b303b2073c8ad801929860a4432e80250dda074408482d303ba055a012c115022e01cc0128023039a09ea0abc65d0006383c724806b02ae19b413d93a3279e3a3a0eec109061e09cc34a86c30d5e0a8c005875f2b8a2b720ecc09d0c1e06bc0d982870a8e150437380050dda16fc2f08b628367151c2a086e7000a1bb437981d103b206cc0e741d98a82456caad830b155e501c0cd8b4e83a32b5c5df81b9180506ce2a38541042e06ca0e7cc2315d22f5c0dcc313033506ce52286930c262b0c586826f048d027637380050dda57644f095d90c1e000c02492d30312486c0d782d30dce0014376828704e60274a9882f6813b0b4ca61815303662b5c04e8adc83670c3c1399585220e308c60687770a5a4c8a0d7c6e7000a06bc0a8c32302a102ee0c18541017506be37686e7000a183c0d793590dce001437695f91472456ca648a1d043206cc3098a5c836714dc0848c2315ba06fc1b5867f0ae106be0d995f9147227848ad95f9299257642a0816513e606bc5ba4165a2b605920d9c32506462cb20b2d2ad254220a40b282b2835f184c5bd41ad815a574a0d5c3b708c218a435e836b051a1ee4245419d8d421af4005419b83361dd43e885288337081c2434197815a193c206840f0cd61d1c3f6881e829729ac0a5906908da37e20a5c469032d036e01b853d0c4a0a5c0a584e528f64dc419780da829700dc29e8049029600dc916819a8307060c29e8037092d066e29e8496832f119c6f541838a7a4d140c1850702f256b48e78185805e0a143718a0c830714f49a290a5269210049d9847722c105e620093b3009101e61d680df00f1002e139830f08c242fc005846123d10596959807323390186030825a82b721940c281791a0104ee0b8817519c904e66a5816d1cb103e6761950d20250276084852d1c25026e841857520f9026604c8510812700dc2c9401580e21b9c002c015013a04e4049800501f2475434480b2812709d400a95b0811f05946364005802a4bb4002801506ed001600a86c5039e023c049868b0009023e04782a71329023e1de85090d1601c4149808f028613a2049c07106222a4c3458b192a1e023e13788a7040a0bccab0407180e2023c34191190135023e049807103de1a0c34589c705e20c1c00a89f51486298c0a2899113ea08141378a4314560b743bb86fd011e29341a4851c811f27d44c88a2b0c7e142c3448a55011e0ec4100409380e207bc341868b138e18fca9c8509077a0bc418386892156050c047c27713222954102826f05ba1dd48be873f212e024c61640718d0604ec0cb89f5052e023c29e80708277056c09d86831322290c3f885070135056e3458683002a298c515815b138e1a245b38a5482b71a0c504413b8d1206cc09d845f0d861a0c00a8a0914aa2644531859b060e1a2c32089c704de0f9c3e887390da21f7a09dc1b30d0600545048a5514c60e442cd8359076a18c4102845f0d860e8c0d284530fba573c3698700813b1a0c04e40e99a9633241408d228177000c02440a9896e0122052c1f900f1028612885ae810f104c1e4408382164572030c9771a5a092c69e4029842200a202fc54d09de)) (q (ReplayFast.packedGroup 6 0x57e400180c30dba456c2c2801301924b4c08e40c9858a152415782ad03e6325a061c12725a2042a05ed1fb05dd01460cb8050817309e402d827480c716bc0ab89f902424a7202ec9e3145e1174113859b0a69016e0df8655026d015e844907d0cde3faa029c1972bf101060bd8062807f094c0d440358d0a085c08386bb0d4642f402980350aee09c42bb812908f2015c01f849303963e6c7d48db91eea01041c681e918ad00fe0948479092a48540a59477073612c43e187292c8900d6083857700a6085c85e8685020e11e43518035007e04a402b805b03b60174016866d1bf901769ff9517071a052c90a907480b700fc7f68dc10736077c62b405781921dec061947707d24ca2029c107025211e435d86a300b6014c2bb8a2500ae164c3e185430e5215240c591f9017232ac1f0405b820e15dc10b90bd020e11e435d86a300ae1f040e587191b724bc42a491fb1d5d014e083812908f21a8c2bb805700a61f0c05e8baa80a71aec098810708f207ec351805b144a015c0708593047614f427787c70f7e146424982b3144627f439b8a2f0c56014c35d833120b6070c823405393fa0ed40ae831f063a06dc02981c503821f442ce865100b900d608381290d4611e435d81fb00b6038401a838709621f1c39b839f03961efc0de8217066242f40a581b302ce032c0e181851b71032e6f6846b20bd016e35d8217066242f43428599144a016c249921514da05ac0d9405b88f2041c3d281290b3203ec3e387370f921efc35d8217066242f40e585d700b602e406580bd20fe41c40e18f9c80b71e94094805b1f5219ac7ce405b807e0b5402d802d10e616b46fe42d583be416c0b3815d1afa514477842718d760cc409881fb0a920cdc8fd804d034a150c2a2829b002b13bc00a41c383761e24083839b0d7607ec23c83690386170c24c85d705220dcc19883ff04d6055486990b104e23572083d085020e3a2c16a866d1fc90b5635d833120a6152419b91fb05d240d416a8eea820f42147a181070cda0dc47f2418588d63e5a00ac01503090bfe00a8b9681e7005407942f9802a58c209ac01502690a1600a828485ef00541f940ef802a03ba179c01508890bae00a8b8885cf00546d042e3802a155216fc0150b790b6e00a842285b3005431e42d1802a226203dc01500f50b2600a8eb4858f0054af442c3802a21d2160c01528050afe00a958285770054a6142b9802a45a215ac015234d0ace00a91a4856300548cc42ab802a29d2154c01518550a9e00a8b5e854b00545a442a3802a2b72150c01515510a5e00a8bbe851f0054586428d802a306a144c01516ed0a1e00a8a44850700544c9427b802a278213cc01514b909d600a8a1c84cb0054505425b802a300a12ac0151845093e00a8ace849700546174249802a2aba123c0151679091600a8c06847f00545e8423d802a2f5a117c0151819088e00a8bc6843b00541844219802a2bd210ac015162d084600a8b24841f005428b4201802a2c1a0ffc015152107de00a8c1c83eb00545e941f1802a2c8a0f7c015181107ae00a8a5683bb00545c141d9802a2fca0e8c01517f1073e00a8bdc82bf00545874159802a2a22047c015177100e601c815902be023a0accc7502b231f20d9c1b3039e410c2348dda839f11ac2338de083670fc482941ada27a0bba0d5c3db029e287a0d2c6dd034a04fc49e8015027e03042b280b1003a440402495e9083a01320d2c1a3002a0b144564197806e151490d854f06660c9424a8025092e1aec8fb922c82cb085c9ca4151802a28b20a3c13d03d5012e02583be821b04341054127a3a64b442cc40f7802a0fd207ac45b23a500a6885802905dd038e2908b4480fb01f4aaf400581c61b3c002804d237e27344f089d10b5e0a3c4eb40e3809a11e434386cf000a049c05d40dda4561a144ed40bbaa62000c2a993590a820cbc969832324360de41c283c6813b09bc18b82d880fb0694319820505e609bc3ba877322fa1cfc3ab90972352088c9468289072a079c1d34007808a001a027c0150a29001e00a800701761624006809d0ab222b403e86a3003e063c0c683d7000203d428a80f703c603742698967070e013c28a8fe71fc6038c6e186e317364bd484f40f780ee075c2f8836701ee3f5c3718cc1145903de35185390dc622045168a571472282c1ac81831fa23f4c7d78291072e110487c40f5817602742c488ad003e01f400391c301ea03dc29986e3148903de0fc81f31f663d4c07b939b042e370c08dc281052503de7bb8fb31c9a0ac414c8c6681eb02ec2c4809d115a007c8e1818d031e1a8c03e855903c603742698967070e058c7f380e31b864e6c21992f51c9a007475d816d0b6e552469e40e39fae15745f680e326c5001e05d8589001a0274012800500fa007c0c7818d000e470c059c6870d0a02ca003c5db14ca28bc28a8a0d005e427c9c08841279a259c10b85f10526296407a80068177027405d80250226055a05dc01502161b8c006809d115a28b41b6864b147202ec35c8539085d02ee22e849f068a0d1c18582f1069e4a4c29c89e1107220dc78680590f6e426c4fb85af11ca0b6a04ec0250d06051c02286dd061616bc8df921b0b124b44aec8687224e0ccc0c7818d02360cbc14986bb000e176c13b93cd0b7208bc24a80f705ea4b4c537407d803e) (ReplayFast.packedGroup 6 0xb140d1813d068a048c2a4940b025e1a1436e915b019258a45f14069811a04d202bc6cf05a2016457c400981ee037c097819101a2002416380bf20b235ec0b98eee8013037c097912d247e136c5d4939b0136004c199800900ae01a424085670ac621ea034c0df0666015c15f86bb001204bc0c88685014e2cc202bc00901be04bc0c880d1225a48fc5d480e309220b1c272842d1685002606f8333225a48fc09784db17524e6c04d80f70026002407c8069058e1acc02b406980d21caa07cc01301be4e6c04d912d247e04bc26d8ba90012120464285750e55037e16380df0666026c07b801300c603e406884050322512c02681190352158c77581711d1506a681d8feb1d2237ec84181e70d5e0e2a06fc6dd058e03dc42884e51661026e07b832f0136064409780df035202640ce800483531b74002804d28f623ac42840df813606440978123092d026e091832f01ee037c36e82c709ca0134598809a833b4dc4197947a832f51bc0584029880a4e04219801d2b5a5522010c0d10162008400e8028831730fc444418586260b64571417b8ba246cc105416592b22e0209ec13d05b5051e34282a8827b0134012832d22b60cdc00986db190203ec35d84150d0a07f4b1485f704d60ea41199317041d048e071801b001e3212021cd53008609fc6a48f81049a3ec2065c0cb1c7d038e00d92d880c30b2437582ea807f3b646cd8ec51d623ab45688d01024600fa00dc01b006e001200dc03701c6006c02c81ae803706140bd832f02ca004c00d80e3031e160c2c4858d029604f40c5901500c206ac0b1884104120e846288381038e4e0a030c42f028e4dd403085ae83174b4c10b829301c6004c0d6910b02c62144093818b036210ba0c5c35d15a225940b7828a830b05ec19780130036038c0c78589281a4c6491081ad2292058c969858302b505ee009801b02961634071821703460c84969849f0b5e06040bd8a3b13c6042414a418185e605ee32c86e302cf025c13d8acd02a1052e0a5833300de007a0a7c41925a1052e16d8003029604f48868333289601342d780d101ee0bdc8ad953324820264128414b858a0bfa00dc2fd0b06006a05ec2cb017904ee8d085cf01fd04de19282c501920d12076c54b2bb2473c90d815481c70c8c03740a58d76251411480a4819f084432f828e8187332c3938c9a80671a1c85e4005800a00ca05fc0b519fe05dc6ae40b582fe05d476b4063845a04ec05f403180623a9468a81751e8d00c643581e48017004c1e94005800a06bc005804d000a0bda005c0c3000a002c05a89e30062428c00280c302ae033c13b4031800a02d409080c313c6018c0c7818d003e055c13b80310d76176c1eb8a5f045616ba067c19d148d02d600580050186055c3148277042e28bc14982eb0056291c85180310a0a15243428a0d00bb176c05a400b800a030c0ab80630c52007c0058479005e283402e8217145e0bac0678505077a5074071858509c5038e1de8505031e06340099479055e09f4197836080c7017400580c3000a018c0178a0d0c86287c0ab8629022611e410b8a2f05d6033c60880e9029e038a074c3bd240e0b142a4829b0d0a0eb422780ec81c7030c0028063005e2834005821702ae044c23c8629145e0bac0678c11077a481c14982c50c86287c25f84c1098616bc1a38685297a0d940568239228651e42c080e8819f287c0ab8a4707aa4912031c0050186055c3148277042e28bc14980630056291a031c1570226428a02ec005018609dc02e8773042e030c00280630525030e00281af04ee085c14986e302a2192c03e80bb88ba1a6429c920280fb166c34281ea8017002c0028995017606bc2d7829100e209dc18986a3000a055c444929d00fa14d205dc0050016098c13b800b000a278c1398995040a0be405d82d700ba1dca05dc0050b9901c6343829280171b8c14185af04ee1a64002853903c253f4149400584ee1b0c00580250d0e0a4c13780050de209ec192887102a2456c13a80e304f10016012800b009a0014192806e801709dc14880710016009423c868705260bd405d80b98de20132005c2770b5e081c03886a1061e1b0c012868705264a7444b800b0de21dd4520804d0cba4cfc90d80cf142501c613b85af00e202e402695310a46193c10386a104e609d421e80ad00b623fc13c81bb0cba17641b48151081a22a485b40b984ee16bc03885412a62486c05c4071840e0c3c1398287057614b40388819128e0ed41db80c30156099413a8a7f009904c634d947c80a301bc25b805082530b140d14127931221a414140c38eee1c8c37e87730f6e243428d856d0185032e1268ce6818704242918180817b0bec0d1406fa2b657e400180250dba4d6436d80450c2e187c06580bd0026166407080fb08ca57f417e921d21621a14226806e817b57e4001802526b2032c48c86db0c3e1b7402294c90186049c2cc8129017a04c438182cf059a13bc2d7802f04c22602098c12707c6032a094c6dd008a16648ad8106824f009436d86dd0b0a01140658127260a57e400193591232456c95081d52992030c15880a0824f57e4001935912324b4c36e85852992030c94c940f0239032e01286dd008a57e400180cb0b324d640a994c90186456c08382cf058a17d2083c34501f71aec1d6914a819700949ac81532992))) (q (q (ReplayFast.packedGroup 6 0xbf401d805480b716141d691c308a9014e9b28e1a80a301040b5817f199d00ce699817719dd00ae14c8068800700cc05c80330056000c1498005268a014c13b82f5006e007c01286e30d761a14506805d145d00ce002802b0006004c01980370a7a060c9a2810f050a125cad690a3029256e4006800726fe01d4722805b004900ce0158003052609dc002804d05b606242a590f30b5e0a1413a953f0a4a050c1f2402b804a000c1498277000a00cc04080530dc600aa019c003052609dc00282870102014c00d818f031a007c0ab86bb00fa192c299815107ae117c13c86972405000e1498277000a000c0418025096e0144019829b0046021c37182bb050e0a1413a844d02a213fca5180550faa0bc48aa809c810f055c015ca47005628ba041c003000a14f403f4003800a013404182f700060092041c277000a020602682f70de2153c1438275037216ba03ac5af04c20a0a039c0590305011e023802480db393475d816d1a7901ae08a811700da4fba034c21b032501060be80408007000c191953101da152c480921b093a0de426440678a7e0122030c5050266020202dc4b70d0a0b142a4853d131a01241ce963a8057051401582f504de181430182dd0ef2520202ac3470016068a023c323000500d61618a2e8033025c084827a8017085c0054017806a2c2a005c00b003206ba005c32d0026002c02a8017008e030c07280d321a6512421288dd05da0012023c01700aa0014196832105da311408a401780320b6c02a800b0662004c00b9129174a4acc19086bb053650fc0238152802f0cb4a28801306624e4c02d84c1097e130c14980170d0a03aa02dc6bb0282136414d40558016006419683310026015402d939305b612dc14d94e30d7603841eb80fa80b7030c869802305b501561988019065a004c02a82db096e0a6c02486bb01c2124c0fe84d901fe09ac8f9832880ab006400980550642477c0a9809105b6015e25b808280ab03c41988019065a004c88091610d7601cc03682db0536019c054818302a601a45fa4033896e042a00bc88f194e40941408e2b02c2346a005c05b001600cc106826904ce006419683310026018402b86bb05da2d6400b814101ce259c14d849901320152030c00b00660834190826904ce0064196833100260b6c04a84bb013e036c03580e680b7002c019820d064209a41338019065a0cc4009805b0d760bb403082db012a039c03480db00d744a4410814080d308341769313223e566c0348685182d01a61d695bf010e105c20d874d26290186005803300b600640cd82da80b7002c13482670032015e25d82da806700640198060806b3c5413f818680670064005832904d2099c198830b0026097c04a84bb086e039c02485490a321a142ed82eb0c961b8c0238057004600cc01a405780ea04ec2ab4047801a428cadf8643182203a201ac6e30ce62014401908b0daa4a4c33c81cf04b6089414440338bfe189c0ee81f103b202ec0f7400b801603ba011c4b70a860122005c013003200cc190803500460b4c023806912122fd4185825f0c96015c10c82ab0542057c10a869b218e080c18d825d218620ec100828f037606fc3a483bb088e033c10882590536312c2ea800b0ade02ac2bd80d90145015e009801900660c8401a833100460b4c0238069065a0c2c12f827b0c96015c0ff805b054501a628c80a902c5016e101825d04461a6c86390c3107606ec0df917d04aa1a149df959f03ed015e3258533218e20ec8be874900ae056412787fd0f524ac40dd81d1011e1a149df959f03b1015e29990c710721a6c35f832b08be13b48a3844b093e12dc1a7868503dd011e35f896900ae0ad434d86eb018e289414692c908be20e48a38146806b16bc019864b0dd60c840118019065a0cc400982df0306027c01a8049093e060201ac18301fa112c24f816680670064179402380321b8c179400b89b21212001c00b0db6198432386dd0a32456c03780230066000c152824705ce0a9c12480ad06d610343d087ed01b9000e005915b00de04a409e8003026d00ce00586db0cc2456c03780350066031a01ac5af0522456c00586db0cc2000c4a98687063200d41178297037e02b412b40358632042401a828f047a08dc2ee868503e900d602d82788067091411f805b0495008e378803280171b7436d86612a66029c0198023006a01a40d1800b25a2004c0a5804702a60472023c1c90931002e0d18023014e54cc36e86db0cc2456c1a1800b00d61adc46c8047093101a601980230dba1b6c33080a7006a003c034833911b2107c8e9817a80d301bc09e915b01360d1201ac0a700de1b3c0468068806701bc02640238dba123c01980a72a661b6c330861f0c2e456c037804d0582026405f89530142026c20a91d3260611640888023003a085c342821d036a04f4083824304a21ad49e880350b6a16cc56540a18dba123c8ad80bf12a654cc053806f01320b0402686db0cc2068c34391f9059a1ad4011801d0d0a06d405b80c900260282064c1a3082a0dbc1a18035057206f42d940bf8dba54cc0378099091e04a4037804d22b6026c20a82c5020d029e02c80a70db6187c8ad815505dd029e037915b2476026ca9986db0cc2187c17782f100de47bc16080990219026e0078339225a48fc8f2408d80b202340c28164811b) (ReplayFast.packedGroup 6 0x4008c0250dc60044059400180060a1c012801102ae0b6c32580370d0e023c149827b0a661a6c136831d17d620ec41c800104ea05444a085af0c22121a000c08f0a86125c0bc80008023025401240038006013416d86f10006013402386f301060732007c09b001e097c2c28235004a026c0238016801f009400891e10b0a01140078543002a52e40479128802b003c2a1801123c21614022808f001644a4105400f8136011c2c08585002a038400795fd1795005611a82cf059a0052008c585013600940238011046a005e16782cd00be13bc2a686e30509004604d8025008e16042c2843701c2023c00580bd0526003c17195fd0d76176c26c9393028244a40c1802300f600d432686e30ce609ec0a8828700fa20141368130801f002c94c400d8d661662004c009000e000c0128001012a06340c780e3011e020c343819b003e1aec052805b07ae470c2c7930709be00340f1894d0be2067c032400da60e000403b83a906a208240e9819e8007009410b80730005002603f8001000e47bc00380090a0a16441424009801a0024057805d0092003405790bb001a003c10b8016801f1adc118400d80022e940244007804a14fc00086870036004426083c3000e015c29f80032566003400e811300b2003c170800928a20064096401d801a001cace400d801a428a00dc6b30023019c003c0830a7e428c00d80110026066c03a80068023004400dc4b701c50046343853f000201848df818f031a007c0cd86bb2146003442089670be2069a007c6b700a9002602080868003026c0078013002200040ba819d224e0024858801b006616bc13089950a66262200dc0090042003a004c009001e063c1978197001e002400d800d065e449c0ce800105da187c31084310799006e0078333002600ec1978009031e0044000817102ea006c9cd801c8037003c199801300760cbc004818f002200040b88175003600760cb8cd919aa018c36380748037003c19982170012004c190832f224e06740c78001245a007405882ed0c3e009c0214001801e002400d849f00024e6c097801300520ccc04d818f065e085c0ce803b0642449c969922d003a4f84176861b0c420094052835b0442040c15582b1009e0af415b4029813600a400780131f96002403782ef041a16bc13080750dc62652014c00900de003c00080132736006c008855902e6007c04d8021221633246a58029024a4b9c23486af0e3e36040d18081042e1f246918cd1036235fa014c17300de332469e8d7b1a9600b409286af001a35cc1cb856503160a448de400180520004004806f001e007c01580a10ac900ae1578120805300c40088001011a4c64015800900de006c00785591ce63f2c062801f2002079c3578039034200a40808277010605145214039807a41240a789548063004c007402b98ea05bc65140018022003c19780011cce05b40188d548003003c19980130012063c0c6808b0036127c0088559006201b409c86af004a1aec33883d7000200ac74382e5019616ba015c12b02da00e403c82e503f234b40158d228073079c095816d1ae60e5c06693ff021246f2018c00f065e00240c78025032e020a00dc009001e006c0098fe7031e06343368671210e41ec2be83ad129a01e48078fa303f23dac018939b042e046c6fb403180263f9c4228e8d065e047c14c8069206d009e158949b07990046013801100620234109800e804f00940088031011a003c009800900361a8c24b8027032a384c77681a1001a12bc77781ed1dc1009e004800f003600c40088497004e01bc0b14031804e0024008806f001e063c0c6801b273600c410b8003003e42c404892d30096186c3108c79004a1aec052835b190e040c158803f009e02d467f40318022003c010809a804f0044a3d809a8023003c008819d0135004610b800f00260044004800d065e009c76586711d65009e007833300260044004818d020a00340138671000d009e6cb829f1d81004600780090036163c1978333031a0044277844703ae00943518687011e1aec2f690e30006134419192d307aa366c7098eed1d8a3b44092838a8023003c00482b100360cbc1998013031a3b3c7758ec31d720094343866921c6000c76e8d99007611ac13f8aa2801f002402482170006003c09f80af00120c8401b9248801f00440078009001a024a008c00f001200dc2cb400fa632002410b8003001e00c4060803900a24dc4072800b0022009c10f8283024e1644042405181020304004800b0b2a164403a80108063003c10b80030012165c92480590049003e10b8003095e0144177800f064201aa007c0f50c2e0024006841109ce000c042800f024e002c00882610b5d003e86e82b08013026c05180470012027415f8099058200c40268b311e8e3bbc0ae9059064201ac203800f0111028e0238009057e06940058099058200c40268b3126323fac81d8027195e087c46140a1a2920c8430d861f01825474046409d857e002404c82c10109026e10b8002812b1a1c023800281230094047c0590105014630f8621244a0354215404180a2010466d81691c39023606b815a810f021c3654017802e0a4a025c40105dd010e14980430332012a021c293008616ba040c3030101021e449834c81071a1c001408185fa000a02ec2e10009014e83080528077)) (q (ReplayFast.packedGroup 3 0x443718a3b13c60424006809f2252003c0a686c7052a002c00991e300a63972006c001000a009402382db0006001c01780110dc628343438293147601644f18109001201140d582f1010226545178015003e4d7416682cf066e13bc006812c802b000400280471476117402c89e30d421af400a87b5129e14d200ac001000a011c51d845d00b2278c13681090d42122424f86850d7629642ed87e308d20902008c001000a011c16d8003000e06ac0128059012e055c13d80f30d0e0a4c03e815108ba0a72001c02500e2000400280470022055c3258097004a016413d881710720a1c34c826d00fa25040a840018006) (ReplayFast.packedGroup 0 0x1000a009402c804705b6000c0038009008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29154 : (runProg 6 (evenMask 217) (s29154,get4 s29154 0) p29154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6039 := (m.poolC false [6, 12] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6087 := (m.poolC false [6, 45] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h56 h64 h78 h79 h87 h96 h106 h120 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29154 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7702,(R u1 Z7 1)⟩,⟨Z1023,(R (R Z4841 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1982,Z5789,Z1982,Z1982⟩,⟨(R u53 Z2723 53),Z7176,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4043 u14 14) u78 78),Z7840,(R u65 Z202 65)⟩,⟨Z1302,(R Z5128 u106 106),Z1302,Z1302⟩,⟨Z2197,Z6787,Z2197,Z2197⟩,⟨(R (R u57 Z2929 57) u58 58),Z7276,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R Z490 u106 106),Z4362,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1535,(R Z5353 u106 106),Z1535,Z1535⟩,⟨Z2365,Z6929,Z2365,Z2365⟩,⟨Z3341,Z7415,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4756 u14 14) u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,Z5571,Z1815,Z1815⟩,⟨Z2485,Z7037,Z2485,Z2485⟩,⟨Z3633,Z7584,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,Z7739,(R u65 Z30 65)⟩,⟨Z1093,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1093,Z1093⟩,⟨Z2016,Z5829,Z2016,Z2016⟩,⟨(R u117 Z2751 117),Z7196,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z270,(R Z4196 u87 87),Z270,Z270⟩,⟨Z1363,(R Z5193 u87 87),Z1363,Z1363⟩,⟨Z2243,Z6845,Z2243,Z2243⟩,⟨(R u57 Z3015 57),Z7301,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4506,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 Z1580 96),Z5403,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2406,Z6955,Z2406,Z2406⟩,⟨Z3462,Z7455,Z3462,Z3462⟩⟩,⟨⟨Z864,(R (R (R (R Z4774 u14 14) u78 78) u87 87) u106 106),Z864,Z864⟩,⟨(R u68 Z1853 68),Z5680,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7072,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3683,Z7621,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3891,Z7771,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1124,(R (R Z4878 u14 14) u78 78),Z1124,Z1124⟩,⟨(R u56 Z2046 56),Z6085,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u117 Z2788 117),Z7227,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4228 u87 87),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 Z1425 96),(R Z5265 u87 87),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2287,Z6892,Z2287,Z2287⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7347,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z595,(R Z4582 u106 106),Z595,Z595⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5470 u106 106),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2430,Z6982,Z2430,Z2430⟩,⟨Z3534,Z7477,Z3534,Z3534⟩⟩,⟨⟨Z938,(R (R Z4792 u14 14) u78 78),Z938,Z938⟩,⟨(R u117 Z1909 117),Z5724,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2622,Z7114,Z2622,Z2622⟩,⟨Z3726,Z7652,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7800,(R u68 Z162 68)⟩,⟨(R u56 Z1186 56),(R (R Z4901 u14 14) u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u57 Z2095 57),Z6725,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2846 117),Z7251,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4328,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1476,(R Z5296 u87 87),Z1476,Z1476⟩,⟨Z2336,Z6911,Z2336,Z2336⟩,⟨(R u64 Z3265 64),Z7380,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4674,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1760 u106 106),Z5506,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2459,Z7007,Z2459,Z2459⟩,⟨Z3575,Z7528,Z3575,Z3575⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4811 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1954,(R Z5761 u106 106),Z1954,Z1954⟩,⟨(R u56 Z2671 56),Z7141,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3778,Z7674,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,Z7715,(R u1 Z15 1)⟩,⟨Z1044,(R (R Z4846 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1998,Z5805,Z1998,Z1998⟩,⟨(R u53 Z2727 53),Z7180,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4047 u14 14) u78 78),Z7849,(R u65 Z212 65)⟩,⟨(R Z1313 u58 58),(R Z5155 u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2212,Z6796,Z2212,Z2212⟩,⟨(R u122 (R u121 Z2977 121) 122),Z7281,(R u122 (R u121 Z2977 121) 122),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4382 u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1551 u78 78),Z5366,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2382,Z6935,Z2382,Z2382⟩,⟨Z3357,Z7428,Z3357,Z3357⟩⟩,⟨⟨Z758,(R (R Z4760 u14 14) u78 78),Z758,Z758⟩,⟨(R u4 Z1822 4),Z5586,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2493,Z7042,Z2493,Z2493⟩,⟨Z3642,Z7595,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,Z7746,(R u65 Z34 65)⟩,⟨Z1104,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1104,Z1104⟩,⟨Z2023,Z5837,Z2023,Z2023⟩,⟨(R u56 (R u53 Z2755 53) 56),Z7200,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4210 u87 87),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1375,(R Z5206 u87 87),Z1375,Z1375⟩,⟨Z2263,Z6871,Z2263,Z2263⟩,⟨Z3062,Z7305,Z3062,Z3062⟩⟩,⟨⟨(R u4 Z564 4),Z4521,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R Z1605 u79 79) u87 87),Z5424,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2412,Z6962,Z2412,Z2412⟩,⟨Z3471,Z7459,Z3471,Z3471⟩⟩,⟨⟨Z888,(R (R (R Z4778 u14 14) u78 78) u87 87),Z888,Z888⟩,⟨(R u68 Z1860 68),Z5690,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2581 u58 58),Z7080,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3690,Z7628,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z3982 u14 14) u78 78) u87 87),Z7779,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1128,(R (R Z4883 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2061,Z6469,Z2061,Z2061⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7233,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4236 u87 87),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1430,(R (R Z5270 u87 87) u106 106),Z1430,Z1430⟩,⟨(R Z2292 u106 106),Z6898,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3183 u58 58),Z7353,(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z619,Z4597,Z619,Z619⟩,⟨(R u1 Z1663 1),Z5479,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2438,Z6988,Z2438,Z2438⟩,⟨Z3540,Z7484,Z3540,Z3540⟩⟩,⟨⟨Z952,(R (R Z4797 u14 14) u78 78),Z952,Z952⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,⟨Z2639,Z7122,Z2639,Z2639⟩,⟨Z3732,Z7656,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4017 u14 14) u78 78),Z7810,(R u68 Z166 68)⟩,⟨(R u96 Z1222 96),Z5073,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2149,Z6740,Z2149,Z2149⟩,⟨(R u64 (R u56 Z2874 56) 64),Z7255,(R u64 (R u56 Z2874 56) 64),(R u64 (R u56 Z2874 56) 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4334,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5305 u87 87),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2346 u105 105) u125 125),Z6915,(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩,⟨(R u64 Z3270 64),Z7386,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u15 Z714 15),Z4689,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1765,Z5525,Z1765,Z1765⟩,⟨(R u64 Z2464 64),Z7014,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3583,Z7544,Z3583,Z3583⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1963,(R Z5769 u106 106),Z1963,Z1963⟩,⟨Z2694,Z7149,Z2694,Z2694⟩,⟨Z3784,Z7680,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,Z7725,(R u65 Z21 65)⟩,⟨(R u117 Z1069 117),(R (R Z4850 u14 14) u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2004,Z5815,Z2004,Z2004⟩,⟨(R u53 Z2732 53),Z7184,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4154,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1341,Z5170,Z1341,Z1341⟩,⟨Z2224,Z6819,Z2224,Z2224⟩,⟨(R u57 Z3001 57),Z7287,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4410,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1566,Z5383,Z1566,Z1566⟩,⟨(R (R Z2397 u78 78) u106 106),Z6940,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨Z3375,Z7434,Z3375,Z3375⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4765 u14 14) u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u4 Z1831 4),Z5660,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2502,Z7049,Z2502,Z2502⟩,⟨Z3651,Z7602,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3879,Z7756,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1115,(R (R Z4868 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2027,Z5852,Z2027,Z2027⟩,⟨(R u53 Z2759 53),Z7211,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4216 u87 87) u106 106),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨(R (R Z1391 u89 89) u123 123),(R Z5232 u87 87),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2267,Z6881,Z2267,Z2267⟩,⟨(R Z3076 u58 58),Z7329,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u68 Z580 68),Z4546,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1637 96),Z5447,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u15 Z2416 15),Z6972,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3493,Z7466,Z3493,Z3493⟩⟩,⟨⟨Z911,(R (R (R Z4783 u14 14) u78 78) u87 87),Z911,Z911⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R Z2585 u58 58),Z7089,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3712,Z7639,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z3990 u14 14) u78 78),Z7785,(R u4 Z151 4)⟩,⟨Z1141,(R (R Z4888 u14 14) u78 78),Z1141,Z1141⟩,⟨(R Z2077 u120 120),Z6623,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u53 Z2817 53),Z7238,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4246 u87 87),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1444,(R (R Z5276 u87 87) u106 106),Z1444,Z1444⟩,⟨Z2316,Z6903,Z2316,Z2316⟩,⟨(R u64 Z3217 64),Z7359,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4617,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1706 u105 105) u113 113),Z5489,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨(R Z2449 u79 79),Z6995,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3550,Z7502,Z3550,Z3550⟩⟩,⟨⟨Z967,(R (R Z4802 u14 14) u78 78),Z967,Z967⟩,⟨Z1937,Z5736,Z1937,Z1937⟩,⟨Z2658,Z7129,Z2658,Z2658⟩,⟨Z3738,Z7661,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4026 u14 14) u78 78),Z7819,(R u68 Z170 68)⟩,⟨(R u57 Z1244 57),Z5081,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2159 u58 58),Z6755,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u64 (R u56 Z2879 56) 64),Z7261,(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4344,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1500,Z5318,Z1500,Z1500⟩,⟨Z2350,Z6921,Z2350,Z2350⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7393,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩,⟨⟨(R u15 Z718 15),Z4704,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1789,Z5535,Z1789,Z1789⟩,⟨Z2469,Z7023,Z2469,Z2469⟩,⟨Z3591,Z7567,Z3591,Z3591⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4820 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1969,(R Z5776 u106 106),Z1969,Z1969⟩,⟨Z2707,Z7158,Z2707,Z2707⟩,⟨Z3791,Z7688,Z3791,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,Z7735,(R u65 Z25 65)⟩,⟨Z1082,(R (R Z4854 u14 14) u78 78),Z1082,Z1082⟩,⟨Z2010,Z5820,Z2010,Z2010⟩,⟨(R u117 Z2740 117),Z7191,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4182,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1349,Z5182,Z1349,Z1349⟩,⟨(R (R Z2239 u105 105) u123 123),Z6826,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨(R u57 Z3011 57),Z7296,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z546,Z4486,Z546,Z546⟩,⟨(R u15 Z1570 15),Z5396,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2401,Z6944,Z2401,Z2401⟩,⟨Z3413,Z7448,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4769 u14 14) u78 78) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z5670 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2506 u128 128),Z7064,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3675,Z7610,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3883,Z7761,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1119,(R (R Z4874 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2032,Z6037,Z2032,Z2032⟩,⟨(R u53 Z2763 53),Z7220,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R Z4221 u87 87),Z334,Z334⟩,⟨(R Z1415 u32 32),(R Z5255 u87 87),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2275,Z6887,Z2275,Z2275⟩,⟨Z3098,Z7339,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z587 68),(R Z4570 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1644 96),Z5457,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u15 Z2420 15),Z6976,(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3517,Z7472,Z3517,Z3517⟩⟩,⟨⟨Z916,(R (R Z4788 u14 14) u78 78),Z916,Z916⟩,⟨(R u53 Z1891 53),(R Z5715 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u122 Z2601 122),Z7103,(R u122 Z2601 122),(R u122 Z2601 122)⟩,⟨Z3721,Z7646,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4001 u14 14) u78 78),Z7791,(R u4 Z157 4)⟩,⟨Z1153,(R (R Z4893 u14 14) u78 78),Z1153,Z1153⟩,⟨(R Z2081 u120 120),Z6715,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u53 Z2821 53),Z7245,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4289,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1470,(R Z5285 u87 87),Z1470,Z1470⟩,⟨Z2321,Z6907,Z2321,Z2321⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),Z7367,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z706 15),Z4641,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1729,Z5497,Z1729,Z1729⟩,⟨Z2454,Z7003,Z2454,Z2454⟩,⟨Z3568,Z7518,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4806 u14 14) u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1945,Z5750,Z1945,Z1945⟩,⟨(R (R Z2665 u113 113) u123 123),Z7134,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,⟨Z3756,Z7665,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4037 u14 14) u78 78),Z7833,(R u68 Z174 68)⟩,⟨Z1294,Z5099,Z1294,Z1294⟩,⟨Z2189,Z6764,Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z7269,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4352,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1518,Z5332,Z1518,Z1518⟩,⟨Z2356,Z6925,Z2356,Z2356⟩,⟨Z3321,Z7401,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z4751 u14 14) u78 78) u87 87),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1805,Z5563,Z1805,Z1805⟩,⟨(R u64 Z2474 64),Z7028,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3596,Z7576,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z1012 68),(R (R Z4825 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1974,(R Z5781 u106 106),Z1974,Z1974⟩,⟨Z2716,Z7165,Z2716,Z2716⟩,⟨Z3805,Z7694,Z3805,Z3805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,Z7703,(R u1 Z9 1)⟩,⟨(R u53 Z1027 53),(R (R Z4842 u14 14) u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,Z5794,Z1984,Z1984⟩,⟨(R u53 Z2724 53),Z7177,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4044 u14 14) u78 78),Z7843,(R u65 Z206 65)⟩,⟨Z1305,Z5135,Z1305,Z1305⟩,⟨Z2198,Z6789,Z2198,Z2198⟩,⟨(R u122 (R u121 Z2973 121) 122),Z7278,(R u122 (R u121 Z2973 121) 122),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4364,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u96 Z1537 96),Z5356,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2374 u14 14),Z6930,(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨Z3352,Z7425,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z729 15),(R (R Z4757 u14 14) u78 78),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1816,Z5575,Z1816,Z1816⟩,⟨Z2487,Z7038,Z2487,Z2487⟩,⟨Z3635,Z7586,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,Z7742,(R u65 Z31 65)⟩,⟨Z1098,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1098,Z1098⟩,⟨Z2018,Z5830,Z2018,Z2018⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7197,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4198 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1364,(R (R Z5198 u87 87) u106 106),Z1364,Z1364⟩,⟨Z2245,Z6853,Z2245,Z2245⟩,⟨Z3052,Z7302,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z560 4),Z4509,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 Z1583 96),Z5406,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u15 Z2408 15),Z6956,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3465,Z7456,Z3465,Z3465⟩⟩,⟨⟨Z879,(R (R (R Z4775 u14 14) u78 78) u87 87),Z879,Z879⟩,⟨(R u68 Z1854 68),Z5684,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2560,Z7076,Z2560,Z2560⟩,⟨Z3684,Z7624,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3906 u87 87),Z7772,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1125,(R (R Z4880 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2052,Z6087,Z2052,Z2052⟩,⟨(R u117 Z2789 117),Z7228,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4229 u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u96 Z1426 96),(R Z5266 u87 87),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2289 u106 106),Z6893,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7349,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z599,(R Z4585 u106 106),Z599,Z599⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5471 u106 106),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2432,Z6983,Z2432,Z2432⟩,⟨Z3536,Z7479,Z3536,Z3536⟩⟩,⟨⟨Z941,(R (R Z4793 u14 14) u78 78),Z941,Z941⟩,⟨(R u117 Z1911 117),Z5725,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2623,Z7115,Z2623,Z2623⟩,⟨Z3727,Z7653,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7805,(R u68 Z163 68)⟩,⟨(R u56 Z1195 56),(R (R Z4902 u14 14) u78 78),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2140,Z6729,Z2140,Z2140⟩,⟨(R (R Z2857 u87 87) u120 120),Z7252,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨Z387,(R Z4329 u106 106),Z387,Z387⟩,⟨Z1481,(R Z5297 u87 87),Z1481,Z1481⟩,⟨(R (R Z2342 u105 105) u125 125),Z6912,(R (R Z2342 u105 105) u125 125),(R (R Z2342 u105 105) u125 125)⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7383,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4684,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1761,Z5507,Z1761,Z1761⟩,⟨(R u64 Z2460 64),Z7009,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3577,Z7536,Z3577,Z3577⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4812 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1957,(R Z5763 u106 106),Z1957,Z1957⟩,⟨(R u56 Z2677 56),Z7142,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3780,Z7675,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3832,Z7718,(R u1 Z17 1)⟩,⟨(R u117 Z1056 117),(R (R Z4847 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2001,Z5806,Z2001,Z2001⟩,⟨(R u53 Z2728 53),Z7181,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4048 u14 14) u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u122 Z1330 122),(R Z5156 u106 106),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2215,Z6798,Z2215,Z2215⟩,⟨(R u122 (R u121 Z2979 121) 122),Z7283,(R u122 (R u121 Z2979 121) 122),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨Z523,Z4386,Z523,Z523⟩,⟨Z1553,Z5368,Z1553,Z1553⟩,⟨Z2388,Z6936,Z2388,Z2388⟩,⟨Z3359,Z7430,Z3359,Z3359⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z4761 u14 14) u78 78),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),(R Z5653 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2495,Z7043,Z2495,Z2495⟩,⟨Z3644,Z7599,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3876,Z7749,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1105,(R (R (R Z4865 u14 14) u78 78) u106 106),Z1105,Z1105⟩,⟨Z2024,Z5841,Z2024,Z2024⟩,⟨(R u56 (R u53 Z2756 53) 56),Z7204,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z281,(R Z4212 u87 87),Z281,Z281⟩,⟨Z1384,(R Z5215 u87 87),Z1384,Z1384⟩,⟨Z2264,Z6872,Z2264,Z2264⟩,⟨(R u64 Z3069 64),Z7310,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4529,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 Z1633 96),Z5428,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2413,Z6967,Z2413,Z2413⟩,⟨Z3472,Z7461,Z3472,Z3472⟩⟩,⟨⟨Z891,(R (R (R Z4779 u14 14) u78 78) u87 87),Z891,Z891⟩,⟨(R u68 Z1862 68),Z5691,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2582 u58 58),Z7082,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3707,Z7630,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R (R (R Z3984 u14 14) u78 78) u87 87),Z7782,(R u4 Z148 4)⟩,⟨Z1134,(R (R Z4884 u14 14) u78 78),Z1134,Z1134⟩,⟨Z2065,Z6477,Z2065,Z2065⟩,⟨(R u56 (R u53 Z2808 53) 56),Z7234,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4242 u87 87),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1433 96),(R (R Z5271 u87 87) u106 106),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2293,Z6899,Z2293,Z2293⟩,⟨(R u122 Z3203 122),Z7356,(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨Z644,Z4602,Z644,Z644⟩,⟨Z1680,Z5481,Z1680,Z1680⟩,⟨Z2439,Z6989,Z2439,Z2439⟩,⟨Z3542,Z7486,Z3542,Z3542⟩⟩,⟨⟨Z958,(R (R Z4798 u14 14) u78 78),Z958,Z958⟩,⟨Z1924,Z5732,Z1924,Z1924⟩,⟨Z2645,Z7124,Z2645,Z2645⟩,⟨Z3733,Z7657,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4020 u14 14) u78 78),Z7812,(R u68 Z167 68)⟩,⟨(R (R Z1231 u87 87) u120 120),Z5074,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2151,Z6745,Z2151,Z2151⟩,⟨(R u64 (R u56 Z2876 56) 64),Z7257,(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4337,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1497 u125 125),(R Z5310 u87 87),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2347 u105 105) u125 125),Z6917,(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,⟨(R u64 (R u56 Z3272 56) 64),Z7388,(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨(R u15 Z715 15),Z4698,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1782,Z5529,Z1782,Z1782⟩,⟨(R u64 Z2466 64),Z7019,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3585,Z7558,Z3585,Z3585⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4817 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1964,(R Z5771 u106 106),Z1964,Z1964⟩,⟨Z2700,Z7150,Z2700,Z2700⟩,⟨Z3786,Z7682,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3839,Z7727,(R u65 Z22 65)⟩,⟨(R Z1070 u87 87),(R (R Z4851 u14 14) u78 78),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2005,Z5816,Z2005,Z2005⟩,⟨(R u53 Z2735 53),Z7185,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z228,Z4162,Z228,Z228⟩,⟨Z1346,Z5171,Z1346,Z1346⟩,⟨Z2233,Z6821,Z2233,Z2233⟩,⟨(R u57 Z3002 57),Z7288,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4413,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u15 Z1567 15),Z5389,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2398 u78 78),Z6941,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3376,Z7436,Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4766 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),Z5661,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2503 u128 128),Z7050,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3671,Z7603,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3880,Z7757,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1116,(R (R Z4869 u14 14) u78 78),Z1116,Z1116⟩,⟨Z2028,Z5861,Z2028,Z2028⟩,⟨(R u53 Z2760 53),Z7212,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4217 u87 87),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R Z1393 u89 89) u123 123),(R Z5233 u87 87),(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2268,Z6884,Z2268,Z2268⟩,⟨(R u122 Z3092 122),Z7333,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4553 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1638 96),Z5451,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2417 15),Z6973,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3501,Z7468,Z3501,Z3501⟩⟩,⟨⟨Z913,(R (R Z4784 u14 14) u78 78),Z913,Z913⟩,⟨(R u53 Z1874 53),Z5706,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2598,Z7091,Z2598,Z2598⟩,⟨Z3713,Z7640,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z3992 u14 14) u78 78),Z7787,(R u4 Z153 4)⟩,⟨Z1146,(R (R Z4889 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2078,Z6653,Z2078,Z2078⟩,⟨(R u53 Z2818 53),Z7239,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4248 u87 87),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1447,(R Z5277 u87 87),Z1447,Z1447⟩,⟨Z2318,Z6904,Z2318,Z2318⟩,⟨Z3228,Z7364,Z3228,Z3228⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4622,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R Z2450 u79 79),Z6997,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3563,Z7509,Z3563,Z3563⟩⟩,⟨⟨(R Z968 u87 87),(R (R (R Z4803 u14 14) u78 78) u106 106),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1939,Z5741,Z1939,Z1939⟩,⟨(R (R Z2660 u113 113) u123 123),Z7131,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,⟨Z3739,Z7662,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4029 u14 14) u78 78),Z7824,(R u68 Z171 68)⟩,⟨(R u57 Z1248 57),Z5085,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2160 u58 58),Z6758,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u56 Z2882 56),Z7262,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z450,Z4345,Z450,Z450⟩,⟨Z1505,Z5320,Z1505,Z1505⟩,⟨Z2351,Z6922,Z2351,Z2351⟩,⟨(R u64 (R u56 Z3281 56) 64),Z7395,(R u64 (R u56 Z3281 56) 64),(R u64 (R u56 Z3281 56) 64)⟩⟩,⟨⟨(R u15 Z719 15),Z4721,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1790,Z5539,Z1790,Z1790⟩,⟨(R u64 Z2470 64),Z7024,(R u64 Z2470 64),(R u64 Z2470 64)⟩,⟨Z3593,Z7568,Z3593,Z3593⟩⟩,⟨⟨(R u68 Z1006 68),(R (R Z4821 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1971,(R Z5777 u106 106),Z1971,Z1971⟩,⟨(R Z2713 u120 120),Z7160,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3792,Z7691,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,Z7736,(R u65 Z27 65)⟩,⟨Z1087,(R (R Z4856 u14 14) u78 78),Z1087,Z1087⟩,⟨Z2011,Z5821,Z2011,Z2011⟩,⟨(R u117 Z2741 117),Z7192,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z251,Z4185,Z251,Z251⟩,⟨Z1350,Z5184,Z1350,Z1350⟩,⟨(R Z2240 u123 123),Z6827,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 Z3012 57),Z7297,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4490,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1571,Z5398,Z1571,Z1571⟩,⟨Z2402,Z6949,Z2402,Z2402⟩,⟨Z3417,Z7449,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4770 u14 14) u78 78) u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),(R Z5671 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7065,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3677,Z7614,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,Z7763,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1120,(R (R Z4875 u14 14) u78 78),Z1120,Z1120⟩,⟨(R u56 Z2033 56),Z6039,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2785 117),Z7221,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4222 u87 87),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1419 u32 32),(R Z5256 u87 87),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2276,Z6888,Z2276,Z2276⟩,⟨(R (R Z3103 u123 123) u128 128),Z7340,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4572 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u96 Z1646 96),Z5461,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u15 Z2421 15),Z6978,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3527,Z7474,Z3527,Z3527⟩⟩,⟨⟨Z917,(R (R (R Z4789 u14 14) u78 78) u106 106),Z917,Z917⟩,⟨(R u117 Z1900 117),(R Z5716 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2602,Z7107,Z2602,Z2602⟩,⟨Z3722,Z7648,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4002 u14 14) u78 78),Z7792,(R u4 Z158 4)⟩,⟨Z1154,(R (R Z4895 u14 14) u78 78),Z1154,Z1154⟩,⟨(R Z2082 u120 120),Z6716,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u53 Z2822 53),Z7246,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4290,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1471,(R Z5289 u87 87),Z1471,Z1471⟩,⟨Z2323,Z6908,Z2323,Z2323⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7368,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4642,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1734,Z5498,Z1734,Z1734⟩,⟨Z2455,Z7004,Z2455,Z2455⟩,⟨Z3570,Z7522,Z3570,Z3570⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4807 u14 14) u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1948,Z5752,Z1948,Z1948⟩,⟨Z2666,Z7137,Z2666,Z2666⟩,⟨Z3763,Z7670,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4038 u14 14) u78 78),Z7834,(R u1 Z176 1)⟩,⟨Z1296,Z5107,Z1296,Z1296⟩,⟨Z2194,Z6773,Z2194,Z2194⟩,⟨(R u57 Z2926 57),Z7270,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z466 u14 14),Z4358,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u96 Z1527 96),Z5333,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2359,Z6926,Z2359,Z2359⟩,⟨Z3331,Z7407,Z3331,Z3331⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z4752 u14 14) u78 78),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1808,Z5564,Z1808,Z1808⟩,⟨Z2481,Z7031,Z2481,Z2481⟩,⟨Z3613,Z7578,Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4838 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1975,(R Z5782 u106 106),Z1975,Z1975⟩,⟨(R Z2717 u120 120),Z7167,(R Z2717 u120 120),(R Z2717 u120 120)⟩,⟨Z3806,Z7695,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3827,Z7706,(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R (R Z4843 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1986,Z5795,Z1986,Z1986⟩,⟨(R u53 Z2725 53),Z7178,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4045 u14 14) u78 78),Z7844,(R u65 Z207 65)⟩,⟨(R Z1310 u58 58),Z5137,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2207,Z6790,Z2207,Z2207⟩,⟨(R u122 (R u121 Z2974 121) 122),Z7279,(R u122 (R u121 Z2974 121) 122),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4378,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u96 Z1539 96),Z5358,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2376,Z6933,Z2376,Z2376⟩,⟨Z3353,Z7426,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4758 u14 14) u78 78) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z5579,Z1817,Z1817⟩,⟨Z2489,Z7039,Z2489,Z2489⟩,⟨Z3637,Z7588,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,Z7743,(R u65 Z32 65)⟩,⟨Z1101,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1101,Z1101⟩,⟨Z2021,Z5835,Z2021,Z2021⟩,⟨Z2753,Z7198,Z2753,Z2753⟩⟩,⟨⟨(R Z276 u78 78),(R Z4206 u87 87),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1367,(R Z5200 u87 87),Z1367,Z1367⟩,⟨Z2248,Z6861,Z2248,Z2248⟩,⟨(R u64 Z3058 64),Z7303,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4511,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 Z1586 96),Z5410,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u15 Z2410 15),Z6957,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨Z3467,Z7457,Z3467,Z3467⟩⟩,⟨⟨Z882,(R (R (R Z4776 u14 14) u78 78) u87 87),Z882,Z882⟩,⟨(R u68 Z1857 68),Z5685,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2573,Z7078,Z2573,Z2573⟩,⟨Z3686,Z7625,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3914,Z7774,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1126,(R (R Z4881 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2057,Z6145,Z2057,Z2057⟩,⟨(R Z2805 u120 120),Z7229,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4230 u87 87),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 Z1427 96),(R Z5267 u87 87),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2290 u106 106),Z6895,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3158,Z7350,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z615 15),Z4589,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5472 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2433,Z6985,Z2433,Z2433⟩,⟨Z3538,Z7480,Z3538,Z3538⟩⟩,⟨⟨Z942,(R (R Z4794 u14 14) u78 78),Z942,Z942⟩,⟨(R u117 Z1913 117),Z5729,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2634,Z7116,Z2634,Z2634⟩,⟨Z3729,Z7654,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7806,(R u68 Z164 68)⟩,⟨(R Z1203 u32 32),(R (R Z4903 u14 14) u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2143,Z6733,Z2143,Z2143⟩,⟨(R u56 Z2865 56),Z7253,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4330 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,(R Z5302 u87 87),Z1487,Z1487⟩,⟨(R (R Z2344 u105 105) u125 125),Z6913,(R (R Z2344 u105 105) u125 125),(R (R Z2344 u105 105) u125 125)⟩,⟨(R u64 Z3267 64),Z7384,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u15 Z712 15),Z4685,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R Z1762 u106 106),Z5508,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2461,Z7010,Z2461,Z2461⟩,⟨Z3579,Z7540,Z3579,Z3579⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z4814 u14 14) u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1961,(R Z5765 u106 106),Z1961,Z1961⟩,⟨(R u56 Z2678 56),Z7143,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3782,Z7678,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,Z7720,(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),(R (R Z4848 u14 14) u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2002,Z5809,Z2002,Z2002⟩,⟨(R u53 Z2729 53),Z7182,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4130,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u122 Z1334 122),Z5164,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2220,Z6803,Z2220,Z2220⟩,⟨(R u122 (R u121 Z2981 121) 122),Z7284,(R u122 (R u121 Z2981 121) 122),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨Z529,Z4394,Z529,Z529⟩,⟨Z1564,Z5371,Z1564,Z1564⟩,⟨(R Z2395 u106 106),Z6937,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3372,Z7431,Z3372,Z3372⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z4762 u14 14) u78 78),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u4 Z1827 4),Z5656,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2498,Z7044,Z2498,Z2498⟩,⟨Z3645,Z7600,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3877,Z7751,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1107,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1107,Z1107⟩,⟨Z2025,Z5844,Z2025,Z2025⟩,⟨(R u56 (R u53 Z2757 53) 56),Z7205,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u15 Z301 15),(R (R Z4213 u87 87) u106 106),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z5219 u87 87),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2265,Z6875,Z2265,Z2265⟩,⟨(R u64 Z3070 64),Z7317,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4536,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1634 96),Z5429,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u15 Z2414 15),Z6968,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3477,Z7462,Z3477,Z3477⟩⟩,⟨⟨Z897,(R (R (R Z4781 u14 14) u78 78) u87 87),Z897,Z897⟩,⟨(R u68 Z1863 68),Z5697,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2583,Z7083,Z2583,Z2583⟩,⟨Z3708,Z7633,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3986 u14 14) u78 78),Z7783,(R u4 Z149 4)⟩,⟨Z1135,(R (R Z4886 u14 14) u78 78),Z1135,Z1135⟩,⟨Z2067,Z6517,Z2067,Z2067⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7235,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4244 u87 87),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1438 96),(R (R Z5274 u87 87) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R Z2294 u106 106),Z6901,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7357,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z645,Z4613,Z645,Z645⟩,⟨(R u65 Z1689 65),Z5485,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2441,Z6990,Z2441,Z2441⟩,⟨Z3543,Z7492,Z3543,Z3543⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z4799 u14 14) u78 78),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1928,Z5733,Z1928,Z1928⟩,⟨Z2646,Z7126,Z2646,Z2646⟩,⟨Z3735,Z7658,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4022 u14 14) u78 78),Z7813,(R u68 Z168 68)⟩,⟨(R u57 Z1239 57),(R Z5078 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2154,Z6748,Z2154,Z2154⟩,⟨(R u64 (R u56 Z2877 56) 64),Z7259,(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4340,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z5312 u87 87),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨Z2348,Z6918,Z2348,Z2348⟩,⟨(R u64 (R u56 Z3275 56) 64),Z7389,(R u64 (R u56 Z3275 56) 64),(R u64 (R u56 Z3275 56) 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4700,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1787,Z5530,Z1787,Z1787⟩,⟨Z2467,Z7020,Z2467,Z2467⟩,⟨Z3586,Z7562,Z3586,Z3586⟩⟩,⟨⟨(R u68 Z999 68),(R (R Z4818 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1965,(R Z5772 u106 106),Z1965,Z1965⟩,⟨Z2701,Z7154,Z2701,Z2701⟩,⟨Z3787,Z7683,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,Z7728,(R u65 Z23 65)⟩,⟨Z1076,(R (R Z4852 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2007,Z5817,Z2007,Z2007⟩,⟨(R u53 Z2736 53),Z7186,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z244,Z4167,Z244,Z244⟩,⟨Z1347,Z5176,Z1347,Z1347⟩,⟨(R (R Z2236 u105 105) u123 123),Z6823,(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨(R u57 Z3003 57),Z7290,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4414,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1568,Z5390,Z1568,Z1568⟩,⟨(R (R Z2399 u78 78) u106 106),Z6942,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3378,Z7441,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4767 u14 14) u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1834 4),(R Z5664 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2504 u128 128),Z7053,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3672,Z7606,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,Z7759,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1117,(R (R Z4871 u14 14) u78 78),Z1117,Z1117⟩,⟨Z2029,Z5872,Z2029,Z2029⟩,⟨(R u53 Z2761 53),Z7217,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4218 u87 87),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1394,(R (R Z5248 u87 87) u106 106),Z1394,Z1394⟩,⟨Z2273,Z6885,Z2273,Z2273⟩,⟨(R u122 Z3093 122),Z7334,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4557 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 Z1640 96),Z5452,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2418,Z6974,Z2418,Z2418⟩,⟨Z3503,Z7469,Z3503,Z3503⟩⟩,⟨⟨Z914,(R (R Z4785 u14 14) u78 78),Z914,Z914⟩,⟨(R u53 Z1879 53),Z5707,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2599,Z7096,Z2599,Z2599⟩,⟨Z3718,Z7641,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z3994 u14 14) u78 78),Z7788,(R u4 Z155 4)⟩,⟨Z1150,(R (R Z4891 u14 14) u78 78),Z1150,Z1150⟩,⟨(R Z2079 u120 120),Z6679,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u53 Z2819 53),Z7242,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4273 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1450,(R Z5282 u87 87),Z1450,Z1450⟩,⟨Z2319,Z6905,Z2319,Z2319⟩,⟨Z3237,Z7365,Z3237,Z3237⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4625,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1720,Z5492,Z1720,Z1720⟩,⟨(R Z2452 u79 79),Z6998,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3564,Z7513,Z3564,Z3564⟩⟩,⟨⟨(R Z969 u87 87),(R (R Z4804 u14 14) u78 78),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1942,Z5744,Z1942,Z1942⟩,⟨(R (R Z2661 u113 113) u123 123),Z7132,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,⟨Z3741,Z7663,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4030 u14 14) u78 78),Z7828,(R u68 Z172 68)⟩,⟨Z1288,Z5086,Z1288,Z1288⟩,⟨(R Z2161 u58 58),Z6761,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u57 Z2920 57),Z7263,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z456,Z4348,Z456,Z456⟩,⟨Z1507,Z5325,Z1507,Z1507⟩,⟨Z2353,Z6923,Z2353,Z2353⟩,⟨(R u64 (R Z3287 u32 32) 64),Z7399,(R u64 (R Z3287 u32 32) 64),(R u64 (R Z3287 u32 32) 64)⟩⟩,⟨⟨(R u15 Z720 15),Z4722,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1796,Z5540,Z1796,Z1796⟩,⟨(R u64 Z2471 64),Z7025,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3594,Z7574,Z3594,Z3594⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4823 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1972,(R Z5778 u106 106),Z1972,Z1972⟩,⟨(R Z2714 u120 120),Z7161,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3801,Z7692,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,Z7737,(R u65 Z28 65)⟩,⟨Z1088,(R (R Z4857 u14 14) u78 78),Z1088,Z1088⟩,⟨Z2012,Z5826,Z2012,Z2012⟩,⟨(R u117 Z2744 117),Z7193,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4187,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1358,Z5191,Z1358,Z1358⟩,⟨(R (R Z2241 u105 105) u123 123),Z6836,(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨(R u57 Z3013 57),Z7298,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4494,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u15 Z1572 15),Z5401,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2404,Z6950,Z2404,Z2404⟩,⟨Z3418,Z7450,Z3418,Z3418⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4772 u14 14) u78 78) u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),Z5673,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7068,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3680,Z7619,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,Z7764,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1121,(R (R Z4876 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u56 Z2038 56),Z6077,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2786 117),Z7223,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4224 u87 87),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1420 u32 32),(R Z5260 u87 87),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2278,Z6890,Z2278,Z2278⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7341,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4577 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 Z1649 96),Z5462,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2428,Z6979,Z2428,Z2428⟩,⟨Z3530,Z7475,Z3530,Z3530⟩⟩,⟨⟨Z924,(R (R Z4790 u14 14) u78 78),Z924,Z924⟩,⟨(R u117 Z1905 117),Z5722,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2609 u113 113),Z7108,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3724,Z7649,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4006 u14 14) u78 78),Z7797,(R u68 Z160 68)⟩,⟨Z1155,(R (R Z4896 u14 14) u78 78),Z1155,Z1155⟩,⟨(R u57 Z2086 57),Z6719,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2843 117),Z7248,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4314,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1472,(R Z5290 u87 87),Z1472,Z1472⟩,⟨Z2325,Z6909,Z2325,Z2325⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),Z7373,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z708 15),Z4656,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1735,Z5500,Z1735,Z1735⟩,⟨(R u64 Z2457 64),Z7005,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3572,Z7525,Z3572,Z3572⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4808 u14 14) u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1949,(R Z5759 u106 106),Z1949,Z1949⟩,⟨(R u56 Z2667 56),Z7139,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3775,Z7671,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4040 u14 14) u78 78),Z7837,(R u1 Z180 1)⟩,⟨Z1299,Z5108,Z1299,Z1299⟩,⟨Z2195,Z6776,Z2195,Z2195⟩,⟨(R u57 Z2927 57),Z7274,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4360,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u96 Z1528 96),Z5338,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2360,Z6927,Z2360,Z2360⟩,⟨Z3337,Z7409,Z3337,Z3337⟩⟩,⟨⟨(R u15 Z724 15),(R (R Z4753 u14 14) u78 78),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1813,Z5569,Z1813,Z1813⟩,⟨Z2482,Z7032,Z2482,Z2482⟩,⟨Z3620,Z7579,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1015 68),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1976,(R Z5786 u106 106),Z1976,Z1976⟩,⟨(R Z2718 u120 120),Z7168,(R Z2718 u120 120),(R Z2718 u120 120)⟩,⟨Z3808,Z7699,Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3829,Z7712,(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R (R Z4844 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1995,Z5800,Z1995,Z1995⟩,⟨(R u53 Z2726 53),Z7179,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4046 u14 14) u78 78),Z7846,(R u65 Z208 65)⟩,⟨(R Z1311 u58 58),(R Z5154 u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2210,Z6791,Z2210,Z2210⟩,⟨(R u122 (R u121 Z2976 121) 122),Z7280,(R u122 (R u121 Z2976 121) 122),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨Z493,(R Z4381 u106 106),Z493,Z493⟩,⟨(R u96 Z1541 96),Z5361,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2377,Z6934,Z2377,Z2377⟩,⟨Z3355,Z7427,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4759 u14 14) u78 78),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1818,Z5584,Z1818,Z1818⟩,⟨Z2491,Z7040,Z2491,Z2491⟩,⟨Z3641,Z7593,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,Z7744,(R u65 Z33 65)⟩,⟨Z1103,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1103,Z1103⟩,⟨Z2022,Z5836,Z2022,Z2022⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7199,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4209 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1373,(R Z5201 u87 87),Z1373,Z1373⟩,⟨Z2254,Z6869,Z2254,Z2254⟩,⟨Z3061,Z7304,Z3061,Z3061⟩⟩,⟨⟨(R u4 Z563 4),Z4517,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1592,Z5417,Z1592,Z1592⟩,⟨(R u15 Z2411 15),Z6961,(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3470,Z7458,Z3470,Z3470⟩⟩,⟨⟨Z885,(R (R (R Z4777 u14 14) u78 78) u87 87),Z885,Z885⟩,⟨(R u68 Z1859 68),Z5687,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2576,Z7079,Z2576,Z2576⟩,⟨Z3688,Z7627,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z3981 u14 14) u78 78) u87 87),Z7778,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1127,(R (R Z4882 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2058,Z6221,Z2058,Z2058⟩,⟨Z2806,Z7232,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z347 4),(R Z4234 u87 87),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1429,(R (R Z5269 u87 87) u106 106),Z1429,Z1429⟩,⟨(R Z2291 u106 106),Z6897,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u64 Z3174 64),Z7351,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z618,Z4594,Z618,Z618⟩,⟨(R (R u96 Z1658 96) u128 128),Z5474,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2435,Z6986,Z2435,Z2435⟩,⟨Z3539,Z7483,Z3539,Z3539⟩⟩,⟨⟨Z947,(R (R Z4796 u14 14) u78 78),Z947,Z947⟩,⟨(R u117 Z1914 117),Z5730,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2635,Z7119,Z2635,Z2635⟩,⟨Z3730,Z7655,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4016 u14 14) u78 78),Z7809,(R u68 Z165 68)⟩,⟨(R u96 Z1219 96),(R Z5071 u87 87),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2147,Z6734,Z2147,Z2147⟩,⟨(R u64 (R u56 Z2867 56) 64),Z7254,(R u64 (R u56 Z2867 56) 64),(R u64 (R u56 Z2867 56) 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4333,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5304 u87 87),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R Z2345 u125 125),Z6914,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u64 (R u56 Z3269 56) 64),Z7385,(R u64 (R u56 Z3269 56) 64),(R u64 (R u56 Z3269 56) 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4686,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1764 u106 106),Z5521,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 Z2462 64),Z7013,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3582,Z7542,Z3582,Z3582⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4815 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1962,(R Z5766 u106 106),Z1962,Z1962⟩,⟨Z2680,Z7146,Z2680,Z2680⟩,⟨Z3783,Z7679,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,Z7724,(R u65 Z20 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2003,Z5814,Z2003,Z2003⟩,⟨(R u53 Z2731 53),Z7183,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4143,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1335 u89 89),Z5165,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2222,Z6809,Z2222,Z2222⟩,⟨(R u57 Z3000 57),Z7285,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z535,Z4397,Z535,Z535⟩,⟨(R u15 Z1565 15),(R Z5380 u106 106),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2396 u78 78) u106 106),Z6938,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3373,Z7432,Z3373,Z3373⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4763 u14 14) u78 78),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u4 Z1828 4),Z5657,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2501 u128 128),Z7047,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3647,Z7601,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3878,Z7754,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1114,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1114,Z1114⟩,⟨Z2026,Z5845,Z2026,Z2026⟩,⟨(R u53 Z2758 53),Z7206,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z304,(R (R Z4214 u87 87) u106 106),Z304,Z304⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5220 u87 87),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2266,Z6878,Z2266,Z2266⟩,⟨(R u64 Z3071 64),Z7328,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4545,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1635 96),Z5430,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2415,Z6969,Z2415,Z2415⟩,⟨Z3489,Z7464,Z3489,Z3489⟩⟩,⟨⟨Z903,(R (R (R Z4782 u14 14) u78 78) u87 87),Z903,Z903⟩,⟨(R u68 Z1864 68),Z5699,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2584 u58 58),Z7086,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3710,Z7635,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z3988 u14 14) u78 78),Z7784,(R u4 Z150 4)⟩,⟨Z1137,(R (R Z4887 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2071,Z6605,Z2071,Z2071⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7236,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4245 u87 87),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u96 Z1439 96),(R (R Z5275 u87 87) u106 106),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2295,Z6902,Z2295,Z2295⟩,⟨Z3211,Z7358,Z3211,Z3211⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4614,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u65 Z1698 65),Z5486,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2444,Z6992,Z2444,Z2444⟩,⟨Z3548,Z7501,Z3548,Z3548⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z4801 u14 14) u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1935,Z5735,Z1935,Z1935⟩,⟨Z2649,Z7128,Z2649,Z2649⟩,⟨Z3737,Z7660,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4024 u14 14) u78 78),Z7815,(R u68 Z169 68)⟩,⟨(R u57 Z1242 57),Z5080,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u58 58),Z6749,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u56 Z2878 56),Z7260,(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4342,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5316,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2349,Z6920,Z2349,Z2349⟩,⟨(R u64 Z3276 64),Z7392,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u15 Z717 15),Z4702,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1788,Z5531,Z1788,Z1788⟩,⟨(R u64 Z2468 64),Z7022,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3589,Z7564,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z4819 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1966,(R Z5773 u106 106),Z1966,Z1966⟩,⟨Z2706,Z7155,Z2706,Z2706⟩,⟨Z3789,Z7685,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3841,Z7730,(R u65 Z24 65)⟩,⟨Z1081,(R (R Z4853 u14 14) u78 78),Z1081,Z1081⟩,⟨Z2008,Z5818,Z2008,Z2008⟩,⟨(R u117 Z2737 117),Z7190,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z249 u14 14),Z4178,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1348,Z5177,Z1348,Z1348⟩,⟨(R (R Z2238 u105 105) u123 123),Z6825,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨(R u57 Z3010 57),Z7295,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4470,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u15 Z1569 15),Z5395,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6943,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3385,Z7442,Z3385,Z3385⟩⟩,⟨⟨Z833,(R (R (R Z4768 u14 14) u78 78) u87 87),Z833,Z833⟩,⟨(R u4 Z1836 4),(R Z5665 u106 106),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R Z2505 u128 128),Z7062,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3674,Z7608,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,Z7760,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1118,(R (R Z4873 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2030,Z6033,Z2030,Z2030⟩,⟨(R u53 Z2762 53),Z7218,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4220 u87 87),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1398,(R Z5251 u87 87),Z1398,Z1398⟩,⟨Z2274,Z6886,Z2274,Z2274⟩,⟨(R u122 Z3094 122),Z7337,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4565 u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u96 Z1643 96),Z5453,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u15 Z2419 15),Z6975,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3505,Z7470,Z3505,Z3505⟩⟩,⟨⟨Z915,(R (R Z4787 u14 14) u78 78),Z915,Z915⟩,⟨(R u53 Z1885 53),(R Z5708 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u122 Z2600 122),Z7098,(R u122 Z2600 122),(R u122 Z2600 122)⟩,⟨Z3719,Z7643,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3996 u14 14) u78 78),Z7789,(R u4 Z156 4)⟩,⟨Z1151,(R (R Z4892 u14 14) u78 78),Z1151,Z1151⟩,⟨(R Z2080 u120 120),Z6714,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u53 Z2820 53),Z7244,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4278,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1469,(R Z5283 u87 87),Z1469,Z1469⟩,⟨Z2320,Z6906,Z2320,Z2320⟩,⟨Z3257,Z7366,Z3257,Z3257⟩⟩,⟨⟨(R Z651 u79 79),Z4632,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1726,Z5493,Z1726,Z1726⟩,⟨(R Z2453 u79 79),Z6999,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3566,Z7516,Z3566,Z3566⟩⟩,⟨⟨Z970,(R (R Z4805 u14 14) u78 78),Z970,Z970⟩,⟨Z1943,Z5745,Z1943,Z1943⟩,⟨(R (R Z2663 u113 113) u123 123),Z7133,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,⟨Z3746,Z7664,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4032 u14 14) u78 78),Z7830,(R u68 Z173 68)⟩,⟨Z1293,Z5087,Z1293,Z1293⟩,⟨(R Z2162 u58 58),Z6762,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u57 Z2921 57),Z7266,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4350,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1509,Z5326,Z1509,Z1509⟩,⟨Z2354,Z6924,Z2354,Z2354⟩,⟨Z3317,Z7400,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z721 15),Z4729,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1802,Z5557,Z1802,Z1802⟩,⟨(R u64 Z2473 64),Z7027,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3595,Z7575,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z1010 68),(R (R Z4824 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,(R Z5780 u106 106),Z1973,Z1973⟩,⟨(R Z2715 u120 120),Z7164,(R Z2715 u120 120),(R Z2715 u120 120)⟩,⟨Z3803,Z7693,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,Z7738,(R u65 Z29 65)⟩,⟨Z1090,(R (R Z4858 u14 14) u78 78),Z1090,Z1090⟩,⟨Z2013,Z5827,Z2013,Z2013⟩,⟨(R u117 Z2745 117),Z7194,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z264,(R Z4194 u87 87),Z264,Z264⟩,⟨Z1359,Z5192,Z1359,Z1359⟩,⟨Z2242,Z6839,Z2242,Z2242⟩,⟨(R u57 Z3014 57),Z7299,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4505,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u15 Z1573 15),Z5402,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u15 Z2405 15),Z6953,(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3420,Z7451,Z3420,Z3420⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R (R Z4773 u14 14) u78 78) u87 87),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨(R u68 Z1851 68),Z5677,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7071,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3682,Z7620,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,Z7770,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1123,(R (R Z4877 u14 14) u78 78),Z1123,Z1123⟩,⟨(R u56 Z2044 56),Z6079,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u117 Z2787 117),Z7224,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4226 u87 87),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 Z1421 96),(R Z5263 u87 87),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2285,Z6891,Z2285,Z2285⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7343,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4581 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5466 u106 106),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2429,Z6980,Z2429,Z2429⟩,⟨Z3531,Z7476,Z3531,Z3531⟩⟩,⟨⟨Z935,(R (R Z4791 u14 14) u78 78),Z935,Z935⟩,⟨(R u117 Z1907 117),Z5723,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,⟨Z3725,Z7650,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4008 u14 14) u78 78),Z7799,(R u68 Z161 68)⟩,⟨Z1182,(R (R Z4897 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6721,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2844 117),Z7250,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4325,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1473,(R Z5295 u87 87),Z1473,Z1473⟩,⟨Z2330,Z6910,Z2330,Z2330⟩,⟨(R (R Z3263 u123 123) u125 125),Z7375,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u15 Z709 15),Z4666,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1750,Z5501,Z1750,Z1750⟩,⟨Z2458,Z7006,Z2458,Z2458⟩,⟨Z3574,Z7527,Z3574,Z3574⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4810 u14 14) u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1952,(R Z5760 u106 106),Z1952,Z1952⟩,⟨Z2668,Z7140,Z2668,Z2668⟩,⟨Z3776,Z7673,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4042 u14 14) u78 78),Z7838,(R u1 Z181 1)⟩,⟨Z1300,Z5114,Z1300,Z1300⟩,⟨Z2196,Z6781,Z2196,Z2196⟩,⟨(R u57 Z2928 57),Z7275,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4361,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u96 Z1530 96),Z5339,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2362,Z6928,Z2362,Z2362⟩,⟨Z3339,Z7414,Z3339,Z3339⟩⟩,⟨⟨(R u15 Z725 15),(R (R Z4754 u14 14) u78 78),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1814,Z5570,Z1814,Z1814⟩,⟨Z2484,Z7034,Z2484,Z2484⟩,⟨Z3621,Z7582,Z3621,Z3621⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z4840 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,(R Z5787 u106 106),Z1977,Z1977⟩,⟨(R u53 Z2722 53),Z7173,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3809,Z7701,Z3809,Z3809⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29154 ok29154)
