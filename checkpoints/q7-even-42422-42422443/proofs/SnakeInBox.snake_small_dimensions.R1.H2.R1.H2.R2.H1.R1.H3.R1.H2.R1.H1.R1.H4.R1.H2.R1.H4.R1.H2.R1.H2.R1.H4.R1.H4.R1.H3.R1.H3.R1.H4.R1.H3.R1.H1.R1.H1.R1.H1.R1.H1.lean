import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s25945 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506535) (lf 90117) (lf 90117)) (node (lf 15637815465) (lf 126451354222638) (lf 15637815465) (lf 15637815465)) (node (lf 7047094345) (lf 1022425977399590938) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 792716001010778134) (lf 811083) (lf 811083))) (node (node (lf 11476770955) (lf 100064618741814) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 954865383906115642) (lf 3959857203) (lf 3959857203)) (node (lf 62127843434513) (lf 1022435875286089788) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389599349) (lf 855785088431357984) (lf 8389599349) (lf 8389599349))) (node (node (lf 14161240211) (lf 102266661453876) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719541) (lf 981897976786665550) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571222) (lf 7674584201973245181964) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162371) (lf 7674701319752812838968) (lf 3162371) (lf 3162371))) (node (node (lf 120958896783500) (lf 14630649946) (lf 120958896783500) (lf 120958896783500)) (node (lf 1581121) (lf 1022408384273760268) (lf 1581121) (lf 1581121)) (node (lf 14967054545) (lf 8117423154432903200782) (lf 14967054545) (lf 14967054545)) (lf 3408183))) (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 918833288352202804) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 124809468690464) (lf 1679437) (lf 1679437)) (node (lf 9224444023323630321834) (lf 7231916392896497319958) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 13758472331) (lf 1026937272333533268) (lf 13758472331) (lf 13758472331)) (node (lf 33538661720085) (lf 918839885153534016) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916739) (lf 1022439174492110918) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 999913472794427424) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665770) (lf 1035944470581657684) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357961290) (lf 7674728317161321299980) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326221)) (node (node (lf 55528894341157) (lf 17046683772) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362477601) (lf 1022408384407977998) (lf 4362477601) (lf 4362477601)) (node (lf 57731139018789) (lf 8559982885914686996500) (lf 57731139018789) (lf 57731139018789)) (lf 3293509))) (node (node (node (lf 1105927) (lf 1105966) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 1035926878395613236) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1022424878693253158) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 8117504223624242528278) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 9060712568) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 1035933474928508992) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307530437) (lf 6493893502061884063756) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 8560226089090658467876) (lf 1024123) (lf 1024123))) (node (node (lf 3825410069) (lf 116561118134336) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 1035947768579670106) (lf 33539064504365) (lf 33539064504365)) (node (lf 1567303803656110156) (lf 6051207674188580175886) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3293463)) (node (node (lf 8412526040113757855876) (lf 8486367059599694495788) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042054213) (lf 1022413882368851988) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798886) (lf 6494001592850987663380) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369))) (node (node (node (lf 79791760605869320014184452) (lf 1015815) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 62126769446953) (lf 7896134305132256542774) (lf 62126769446953) (lf 62126769446953)) (node (lf 122609573945543) (lf 1022438073504071728) (lf 122609573945543) (lf 122609573945543)) (node (lf 811059) (lf 1044925280483049504) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 11543707692) (lf 14027202705) (lf 14027202705)) (node (lf 7010591510958326464662) (lf 981896876469731404) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775721031) (lf 6493929530858903093260) (lf 52232775721031) (lf 52232775721031)) (node (lf 1148555360443678942) (lf 7674701315354766327856) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14698111115) (lf 13825343566) (lf 14698111115) (lf 14698111115)) (node (lf 12685058221) (lf 126451891175526) (lf 12685058221) (lf 12685058221)) (node (lf 69825364418639) (lf 990869989521358862) (lf 69825364418639) (lf 69825364418639)) (lf 3260711)) (node (node (lf 3825541159) (lf 94566322405420) (lf 3825541159) (lf 3825541159)) (node (lf 98530627489893313900199942) (lf 1022420479572934678) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 8560117993903508357140) (lf 66527500738633) (lf 66527500738633)) (lf 3473755)))) (node (node (node (node (lf 548871) (lf 3391851) (lf 548871) (lf 548871)) (node (lf 3959791659) (lf 139646433427502) (lf 3959791659) (lf 3959791659)) (node (lf 6107537483) (lf 124805710135328) (lf 6107537483) (lf 6107537483)) (node (lf 1958125) (lf 972859988789952534) (lf 1958125) (lf 1958125))) (node (node (lf 13624270987) (lf 102263641997370) (lf 13624270987) (lf 13624270987)) (node (lf 12148170915) (lf 1026922977944174650) (lf 12148170915) (lf 12148170915)) (node (lf 12396716465226540187664) (lf 1022424880303865918) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389566565) (lf 891816085010481184) (lf 8389566565) (lf 8389566565))) (node (node (lf 10182981044251920580612) (lf 117659824472116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288703145) (lf 113258020143182) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 7231916387398939181068) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 8560280143281303289912) (lf 3383707) (lf 3383707))) (node (node (lf 158333969637400) (lf 15301738596) (lf 158333969637400) (lf 158333969637400)) (node (lf 35738356162593) (lf 1022424876948422668) (lf 35738356162593) (lf 35738356162593)) (node (lf 14899937488) (lf 8560226076996030562318) (lf 14899937488) (lf 14899937488)) (lf 3277113))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 954862085102796852) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132727140365) (lf 1022418281489170468) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 8560081966206000955414) (lf 7584194637) (lf 7584194637))) (node (node (lf 112711552868493) (lf 117656804884566) (lf 112711552868493) (lf 112711552868493)) (node (lf 103916265447603) (lf 8043735284817523802176) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 1022438075651555408) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 1044957166320730144) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 139650191573046) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559963) (lf 1144030862041284692) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610379350171) (lf 8560181039900245147660) (lf 122610379350171) (lf 122610379350171)) (lf 3260687)) (node (node (lf 88255274414894044026257412) (lf 6862999537914772619308) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557171377) (lf 1022424877082640398) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307766132901) (lf 846758097832902676) (lf 130307766132901) (lf 130307766132901)) (lf 3260743))) (node (node (node (lf 581639) (lf 12886007872) (lf 581639) (lf 581639)) (node (lf 34637904994319) (lf 98964368916532) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854107422429315212) (lf 1022438072832983078) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927727) (lf 8560036932408750424090) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957263) (lf 139647037456508) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 105561438683200) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510599237781) (lf 7969633027961332547596) (lf 121510599237781) (lf 121510599237781)) (node (lf 2089211) (lf 7674674288259443916838) (lf 2089211) (lf 2089211))) (node (node (lf 5973155865) (lf 12885819456) (lf 5973155865) (lf 5973155865)) (node (lf 68723839311925) (lf 119855089844314) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810651) (lf 7305586271203111387150) (lf 1810651) (lf 1810651)) (lf 3211553)) (node (node (lf 88859811084653856798556166) (lf 918828889500385324) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681115941660810297348) (lf 1022424877485293588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266394310) (lf 6789194534027151147028) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490133))) (node (node (node (lf 1187973) (lf 94567060668460) (lf 1187973) (lf 1187973)) (node (lf 91882494649641645491159056) (lf 963870384137617462) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609439695047) (lf 846777891659677752) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007251) (lf 1044926379994693664) (lf 2007251) (lf 2007251))) (node (node (lf 1812111379) (lf 12885426222) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1026932873280389196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 8559964867118130970636) (lf 52232641372183) (lf 52232641372183)) (node (lf 9408965512754617893054) (lf 8117450194722365145136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12684845205) (lf 119860995244116) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148527) (lf 1144040757646000230) (lf 34638576148527) (lf 34638576148527)) (node (lf 14967070927) (lf 7305658328797149446158) (lf 14967070927) (lf 14967070927)) (lf 3440941)) (node (node (lf 7046766629) (lf 1144008871808827436) (lf 7046766629) (lf 7046766629)) (node (lf 1035941177349128326) (lf 1022435872735952918) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108807751488355205487591464) (lf 7305793440084505690132) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 11611234443) (lf 837768495059386420) (lf 11611234443) (lf 11611234443)) (node (lf 14698520779) (lf 124807186710560) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 6936714444521079078934) (lf 1958115) (lf 1958115))) (node (node (lf 1155085) (lf 1035933476472012864) (lf 1155085) (lf 1155085)) (node (lf 12282388627) (lf 102262903799866) (lf 12282388627) (lf 12282388627)) (node (lf 14027432081) (lf 1022431477776384068) (lf 14027432081) (lf 14027432081)) (node (lf 7852564533) (lf 1044939574134423584) (lf 7852564533) (lf 7852564533))) (node (node (lf 12147925139) (lf 12080578612) (lf 12147925139) (lf 12147925139)) (node (lf 864792845495992472) (lf 8486484175180238897236) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12691900403601495359512) (lf 8191147079233580695564) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3260681) (lf 8560226103384309628990) (lf 3260681) (lf 3260681))) (node (node (lf 2617548835) (lf 15435956326) (lf 2617548835) (lf 2617548835)) (node (lf 35738222010401) (lf 1022438071088152588) (lf 35738222010401) (lf 35738222010401)) (node (lf 843875) (lf 6493929535256949604372) (lf 843875) (lf 843875)) (lf 3440955))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 130304007577765) (lf 981883682330198068) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082829) (lf 1022431475628900388) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 8560117995003019984918) (lf 7315693613) (lf 7315693613))) (node (node (lf 43433863553039) (lf 1035953267681312868) (lf 43433863553039) (lf 43433863553039)) (node (lf 103916265447589) (lf 963875880890449984) (lf 103916265447589) (lf 103916265447589)) (node (lf 1744981) (lf 1022438076188426328) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 8560081973902582349860) (lf 16577781975) (lf 16577781975))) (node (node (lf 963870386017198214) (lf 119859250413626) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029082) (lf 981902374027870294) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029609626) (lf 5534689832924518449166) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3227925)) (node (node (lf 125905692565667) (lf 9371756731943835041836) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115490054320) (lf 1022438071222370318) (lf 106115490054320) (lf 106115490054320)) (node (lf 9003074085041039229124) (lf 1044916484389994516) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3440973))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122169870) (lf 7084387493895012302902) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523106831) (lf 846773493613166640) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911055) (lf 7674728324857902694426) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (node (lf 93696104730988573316399126) (lf 1144019866925105216) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510330671253) (lf 6051198665889813790732) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389500989) (lf 8117423167627042734118) (lf 8389500989) (lf 8389500989))) (node (node (lf 12416393365) (lf 113263388508236) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187757) (lf 1035953266674679908) (lf 106115557187757) (lf 106115557187757)) (node (lf 14832804045) (lf 7674539167076483022862) (lf 14832804045) (lf 14832804045)) (lf 3326241)) (node (node (lf 819747502366670982) (lf 9371900847131911159852) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 125908377247941) (lf 1022438071625023508) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 7305703368091958116372) (lf 1908841) (lf 1908841)) (lf 3490135))) (node (node (node (lf 1384601) (lf 116557292929070) (lf 1384601) (lf 1384601)) (node (lf 864788446778294416) (lf 1144014369366868022) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8191291231262545068174) (lf 1022424879901212728) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023603) (lf 882802288551657504) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 14362001454) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 112158240014412) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881991) (lf 828739301008474124) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523817073) (lf 8117504237917893689392) (lf 8523817073) (lf 8523817073))) (node (node (lf 14832607387) (lf 14228095060) (lf 14832607387) (lf 14832607387)) (node (lf 106115691405495) (lf 139646433460344) (lf 106115691405495) (lf 106115691405495)) (node (lf 17114587343) (lf 7674638246268285353998) (lf 17114587343) (lf 17114587343)) (lf 3457327)) (node (node (lf 11342766245) (lf 105561169854510) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 124804904779802) (lf 4899528773) (lf 4899528773)) (node (lf 128108541542568) (lf 8560226080294565445652) (lf 128108541542568) (lf 128108541542568)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8412580087702768582708) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 124808529051680) (lf 13893197963) (lf 13893197963)) (node (lf 1859755) (lf 8560027923010472411158) (lf 1859755) (lf 1859755))) (node (node (lf 9887797121270128132100) (lf 963882479503720524) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1482805) (lf 1144016568390221882) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 1044959921273897028) (lf 6107603027) (lf 6107603027)) (node (lf 16443416757) (lf 936857579513495584) (lf 16443416757) (lf 16443416757))) (node (node (lf 14295441557) (lf 112162400469046) (lf 14295441557) (lf 14295441557)) (node (lf 1531963) (lf 8486529211176512684116) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 7969822179145682452492) (lf 14564368537) (lf 14564368537)) (node (lf 3195149) (lf 8117504250012521594950) (lf 3195149) (lf 3195149))) (node (node (lf 11476983971) (lf 1015920) (lf 11476983971) (lf 11476983971)) (node (lf 4362575905) (lf 1022399588314824718) (lf 4362575905) (lf 4362575905)) (node (lf 1892579) (lf 7969669061156398088212) (lf 1892579) (lf 1892579)) (lf 3547567))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 6936768500368374268044) (lf 1026919678603984948) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724033677) (lf 1022413883576811558) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 7674728322658879438870) (lf 15906676909) (lf 15906676909))) (node (node (lf 79174434898054) (lf 126452897808486) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002857885867424759972) (lf 8486529200181396406336) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51132995510293) (lf 1044959922884509788) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121032761) (lf 8117414159328276348964) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214797335) (lf 12483264570) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 1035945570093285462) (lf 1548349) (lf 1548349)) (node (lf 51133398294605) (lf 7969660050658608447502) (lf 51133398294605) (lf 51133398294605)) (lf 3162391)) (node (node (lf 6641602578041397330052) (lf 9371783753541599313964) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 1022401787740766228) (lf 13624729795) (lf 13624729795)) (node (lf 9003074083391570215076) (lf 7231862348601457147924) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440975))) (node (node (node (lf 598033) (lf 1089656) (lf 598033) (lf 598033)) (node (lf 62126769446959) (lf 8486367065097252634678) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929465358) (lf 1022425978875985968) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129454063665) (lf 828752495148040224) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456911) (lf 117659287601196) (lf 11879456911) (lf 11879456911)) (node (lf 101717107859607) (lf 8486466156383682871372) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 7969660049559096819724) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523604031) (lf 7010591507102250238000) (lf 8523604031) (lf 8523604031))) (node (node (lf 1270064574753816586) (lf 13691191372) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107373) (lf 1144039658134306916) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 828740400520101902) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 1035927981061849222) (lf 1026915281094344748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276964839556) (lf 1022407285433204758) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129454243913) (lf 8191147083631627206676) (lf 62129454243913) (lf 62129454243913)) (lf 3277145))) (node (node (node (lf 1812045835) (lf 9060712494) (lf 1812045835) (lf 1812045835)) (node (lf 105564995911824) (lf 864793391358541882) (lf 105564995911824) (lf 105564995911824)) (node (lf 8781650092016033906830) (lf 1044959920468590648) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1859763) (lf 990888681219162144) (lf 1859763) (lf 1859763))) (node (node (lf 10403111059) (lf 983086) (lf 10403111059) (lf 10403111059)) (node (lf 94298575369917379513745432) (lf 8043735292514105196622) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 122609976631447) (lf 972854491231813644) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599297) (lf 8560289146082511536176) (lf 8389599297) (lf 8389599297))) (node (node (lf 14832607373) (lf 14362280022) (lf 14832607373) (lf 14832607373)) (node (lf 105565935583414) (lf 1022399588180606988) (lf 105565935583414) (lf 105565935583414)) (node (lf 140202699579599) (lf 8117396132835138928654) (lf 140202699579599) (lf 140202699579599)) (lf 3309873)) (node (node (lf 11879653541) (lf 1035941170838618158) (lf 11879653541) (lf 11879653541)) (node (lf 5436416069) (lf 1022413882771505178) (lf 5436416069) (lf 5436416069)) (node (lf 1007725) (lf 6051225692985136201750) (lf 1007725) (lf 1007725)) (lf 3457381))))) (node (node (node (node (node (lf 90119) (lf 3228009) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 8322416686) (lf 15637881001) (lf 15637881001)) (node (lf 7047159881) (lf 1022431474957811738) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 828744798566613014) (lf 811051) (lf 811051))) (node (node (lf 13624254603) (lf 100064618807350) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 963872583160873018) (lf 3959873587) (lf 3959873587)) (node (lf 62127843418185) (lf 990895278759051324) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121131109) (lf 936849882931986464) (lf 8121131109) (lf 8121131109))) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 1035941172046774350) (lf 101717107974313) (lf 101717107974313)) (node (lf 9076770979996205891734) (lf 8560027917512914272268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3260675) (lf 7674737348549831868472) (lf 3260675) (lf 3260675))) (node (node (lf 120958896734348) (lf 14630715482) (lf 120958896734348) (lf 120958896734348)) (node (lf 35738356228145) (lf 1022413881831981068) (lf 35738356228145) (lf 35738356228145)) (node (lf 14832836817) (lf 7674728318260832927758) (lf 14832836817) (lf 14832836817)) (lf 3424567))) (node (node (node (lf 1204363) (lf 3539315) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 8486430114392524308532) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132458688581) (lf 127558583386144) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941613) (lf 7305703369191469744150) (lf 1941613) (lf 1941613))) (node (node (lf 112711552835723) (lf 1026938371845161046) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337380) (lf 918839885421969472) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916691) (lf 1044959921408114758) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 1044949469739221024) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 12214730806) (lf 47832446984211) (lf 47832446984211)) (node (lf 94905178124558541550600218) (lf 9371981933915436531796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 7969876222341210996748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162383)) (node (node (lf 88253503491431971867082756) (lf 94566053429292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691421881) (lf 1022413881966198798) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280644) (lf 738671705165398036) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342661))) (node (node (node (lf 122887) (lf 12080701492) (lf 122887) (lf 122887)) (node (lf 8707709976289488437388) (lf 1035926878664048692) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8117504253868195217548) (lf 1022425978204897318) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211023) (lf 8560226081394077073430) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973581) (lf 139646903238776) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 1035933475465379904) (lf 1499191) (lf 1499191)) (node (lf 119311307530389) (lf 7231763265011608305676) (lf 119311307530389) (lf 119311307530389)) (node (lf 1040507) (lf 6789194543922755797030) (lf 1040507) (lf 1040507))) (node (node (lf 5972893717) (lf 117660629778496) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860085) (lf 1035947769116541018) (lf 68723570860085) (lf 68723570860085)) (node (lf 1567320846287667276) (lf 6124994650483552600078) (lf 1567320846287667276) (lf 1567320846287667276)) (lf 3326231)) (node (node (lf 1368103) (lf 864785694508711980) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 1130500273425743892) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563297027211302) (lf 7305658332095684329492) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3260753))) (node (node (node (lf 1187975) (lf 1106044) (lf 1187975) (lf 1187975)) (node (lf 62126769446929) (lf 927841587118587958) (lf 62126769446929) (lf 62126769446929)) (node (lf 114912858267791) (lf 1022439173015715888) (lf 114912858267791) (lf 114912858267791)) (node (lf 111830139851395718072385586) (lf 792724797103849504) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 936845489248256140) (lf 11543740460) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076653869361651925158) (lf 981896877006602316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232775720983) (lf 6789077436038792790028) (lf 52232775720983) (lf 52232775720983)) (node (lf 1148555360443678910) (lf 8117423173124600873008) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 14698373275) (lf 13825409102) (lf 14698373275) (lf 14698373275)) (node (lf 864795044787683500) (lf 126452159610982) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1576312102422495310) (lf 1044913185855111182) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3309863)) (node (node (lf 7046766631) (lf 1144008871808729132) (lf 7046766631) (lf 7046766631)) (node (lf 98531217785703672605851654) (lf 1022424877619511318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642313) (lf 7674692292762348781588) (lf 66528037642313) (lf 66528037642313)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3441003) (lf 155659) (lf 155659)) (node (lf 3959808043) (lf 139646433460270) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 96763667415072) (lf 6107553867) (lf 6107553867)) (node (lf 1941731) (lf 990874387567869974) (lf 1941731) (lf 1941731))) (node (node (lf 11476885643) (lf 102263642062906) (lf 11476885643) (lf 11476885643)) (node (lf 12148170899) (lf 1035930176393625658) (lf 12148170899) (lf 12148170899)) (node (lf 12396716465226405969936) (lf 1022435875420307518) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389566549) (lf 936852081955274784) (lf 8389566549) (lf 8389566549))) (node (node (lf 10182981059645083369476) (lf 119858847760436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288703129) (lf 8043744303011894837332) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526426882133) (lf 7305703363693911605260) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178761) (lf 7674737350748855124028) (lf 3178761) (lf 3178761))) (node (node (lf 158333969637392) (lf 15301804132) (lf 158333969637392) (lf 158333969637392)) (node (lf 4362592305) (lf 1022425976460066828) (lf 4362592305) (lf 4362592305)) (node (lf 14765719760) (lf 8560280120191559106574) (lf 14765719760) (lf 14765719760)) (lf 3309881))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 954862085371232308) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 1022420480512458788) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194605) (lf 6936804516513626652694) (lf 7584194605) (lf 7584194605))) (node (node (lf 13758734477) (lf 119855693824090) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740197) (lf 954868681635692608) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 1022439175163199568) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 6789194542823244169252) (lf 17114783975) (lf 17114783975))) (node (node (lf 819738705199775878) (lf 112162668904506) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911276699) (lf 116556555026516) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245001371) (lf 8560226075896518934540) (lf 122610245001371) (lf 122610245001371)) (lf 3326223)) (node (node (lf 88255274414894044227608580) (lf 7084360466799689891884) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 106115624304824) (lf 1022425976594284558) (lf 106115624304824) (lf 106115624304824)) (node (lf 134705812644037) (lf 936830091722489876) (lf 134705812644037) (lf 134705812644037)) (lf 3293511))) (node (node (node (lf 1171591) (lf 13691314252) (lf 1171591) (lf 1171591)) (node (lf 25841409253391) (lf 98964368982068) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 1044959919260631078) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735087) (lf 7231916395095520575514) (lf 8523735087) (lf 8523735087))) (node (node (lf 2214731789) (lf 11543101484) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 1144019866925006912) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704738771141) (lf 8117206980551277395980) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056411) (lf 8560118003799113007142) (lf 2056411) (lf 2056411))) (node (node (lf 10268893333) (lf 12885884992) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311917) (lf 1144034160576168026) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510733455565) (lf 7674521152677973508110) (lf 121510733455565) (lf 121510733455565)) (lf 3244321)) (node (node (lf 88859811120682653817520134) (lf 918828890037256236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289283) (lf 1022425976996937748) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870068535266394278) (lf 6936768486617095995412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408215))) (node (node (node (lf 1384581) (lf 94566321848327) (lf 1384581) (lf 1384581)) (node (lf 91882494649641645356941328) (lf 8486529194683838267446) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 122609439694991) (lf 1022420481854636088) (lf 122609439694991) (lf 122609439694991)) (node (lf 2007219) (lf 828759092217905184) (lf 2007219) (lf 2007219))) (node (node (lf 3422724115) (lf 13690830894) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 1026932873548824652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151174) (lf 6493947545257412608012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523849849) (lf 8560172052492199690288) (lf 8523849849) (lf 8523849849))) (node (node (lf 14832328853) (lf 126458065109076) (lf 14832328853) (lf 14832328853)) (node (lf 69823216705591) (lf 1144040757646032998) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 7674593210272011567118) (lf 17114587355) (lf 17114587355)) (lf 3359023)) (node (node (lf 3825606697) (lf 864791188308672558) (lf 3825606697) (lf 3825606697)) (node (lf 1035945575395639430) (lf 1022438071759241238) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 128108608659625) (lf 7674728321559367811092) (lf 128108608659625) (lf 128108608659625)) (lf 3162463)))) (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (node (lf 12550758563) (lf 9371783757939645825076) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 124807320944672) (lf 13758980235) (lf 13758980235)) (node (lf 1958091) (lf 7305649325995941199894) (lf 1958091) (lf 1958091))) (node (node (lf 9887652990688889487364) (lf 105562176946240) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824099) (lf 1144016568390123578) (lf 12550824099) (lf 12550824099)) (node (lf 114912791199888) (lf 1022435875822960708) (lf 114912791199888) (lf 114912791199888)) (node (lf 7852433461) (lf 891820483057057824) (lf 7852433461) (lf 7852433461))) (node (node (lf 14295408787) (lf 12080611380) (lf 14295408787) (lf 14295408787)) (node (lf 833265998702641304) (lf 981901274516242516) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12691900403601361141784) (lf 8560081960708442816524) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3293449) (lf 7674737355146901635140) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 15436021862) (lf 11208532131) (lf 11208532131)) (node (lf 4362575929) (lf 1022439170599796748) (lf 4362575929) (lf 4362575929)) (node (lf 811075) (lf 6789077440436839301140) (lf 811075) (lf 811075)) (lf 3473723))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 103915728511117) (lf 981883682867068980) (lf 103915728511117) (lf 103915728511117)) (node (lf 112713566560397) (lf 1022435873675477028) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 7674692293861860409366) (lf 8389501005) (lf 8389501005))) (node (node (lf 9961448974183116652550) (lf 125351842578439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 101716973625493) (lf 963875881695756352) (lf 101716973625493) (lf 101716973625493)) (node (lf 51133264076869) (lf 1022439175700070488) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577781943) (lf 7674674287159932289060) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 125356808634426) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150619963546) (lf 981902374833176662) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224362949183415074970) (lf 666610812324053006) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277077)) (node (node (lf 125906229436579) (lf 9371765739143089799212) (lf 125906229436579) (lf 125906229436579)) (node (lf 4765294659) (lf 1022439170734014478) (lf 4765294659) (lf 4765294659)) (node (lf 9003074085041039229092) (lf 6125057704176870785044) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3457357))) (node (node (node (lf 139271) (lf 1089648) (lf 139271) (lf 139271)) (node (lf 1450033) (lf 7600923349557583544374) (lf 1450033) (lf 1450033)) (node (lf 52232238784527) (lf 1022420481317765168) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718415) (lf 8560226083593100328986) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 112161729380396) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 927853680941187148) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406084) (lf 6493920523659648335884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389369917) (lf 8117504232420335550502) (lf 8389369917) (lf 8389369917))) (node (node (lf 14563877013) (lf 116561923440716) (lf 14563877013) (lf 14563877013)) (node (lf 12953559227) (lf 1035953266943115364) (lf 12953559227) (lf 12953559227)) (node (lf 1810645) (lf 8559982882616152113166) (lf 1810645) (lf 1810645)) (lf 3195173)) (node (node (lf 1035920284480454790) (lf 981879284283686956) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 954875284410613892) (lf 1044959918052671508) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243941) (lf 7674638249566820237332) (lf 62129454243941) (lf 62129454243941)) (lf 3178841))) (node (node (node (lf 756688309946728580) (lf 126452897726510) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 105564995944616) (lf 1144014369366933558) (lf 105564995944616) (lf 105564995944616)) (node (lf 8781587041621250719886) (lf 1022431476971077688) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056419) (lf 891809487940616224) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 14630469678) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 112158508449868) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610110881943) (lf 846753699786391564) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523817025) (lf 8191291214212866113584) (lf 8523817025) (lf 8523817025))) (node (node (lf 12684796045) (lf 139652204838996) (lf 12684796045) (lf 12684796045)) (node (lf 140200686117051) (lf 124807724097604) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245099727) (lf 8117360104038119899150) (lf 122610245099727) (lf 122610245099727)) (lf 3211569)) (node (node (lf 11879653543) (lf 105561438289966) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 1022407285701640218) (lf 5436416071) (lf 5436416071)) (node (lf 15638249640) (lf 8560262109091584475156) (lf 15638249640) (lf 15638249640)) (lf 3375461)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 864790092823658548) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 124809065988128) (lf 14698504387) (lf 14698504387)) (node (lf 2056395) (lf 7305658333195195957270) (lf 2056395) (lf 2056395))) (node (node (lf 9887797121270329483268) (lf 963883579015348302) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 33538930286629) (lf 7822338327135587500096) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107619411) (lf 1022431477910601798) (lf 6107619411) (lf 6107619411)) (node (lf 134705476960436) (lf 972886377069330464) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638710399003) (lf 1026937270790029396) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374647448) (lf 8117396131735627300876) (lf 119311374647448) (lf 119311374647448)) (node (lf 3244301) (lf 8560226107782356140102) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 17046683760) (lf 12013854883) (lf 12013854883)) (node (lf 35737953509409) (lf 1022401787338113038) (lf 35737953509409) (lf 35737953509409)) (node (lf 1859779) (lf 8559964871516177481748) (lf 1859779) (lf 1859779)) (lf 3195205))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (node (lf 8707709976289488486564) (lf 1026919679140855860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 1022418281623388198) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906480301) (lf 8560172038198548529174) (lf 15906480301) (lf 15906480301))) (node (node (lf 927820697673220230) (lf 126452897874022) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 9002857885867424759956) (lf 1026926275673751616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400632900) (lf 1044959923018727518) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8120901689) (lf 7305793448880598712356) (lf 8120901689) (lf 8120901689))) (node (node (lf 3825410071) (lf 139650460008506) (lf 3825410071) (lf 3825410071)) (node (lf 35738222026805) (lf 117655798153302) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718605909) (lf 8191020979543525720078) (lf 68725718605909) (lf 68725718605909)) (lf 3211543)) (node (node (lf 8412490009117514285188) (lf 7527136367765052981292) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 124804502126612) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 7305649324896429572116) (lf 1892455) (lf 1892455)) (lf 3457359))) (node (node (node (lf 335897) (lf 1106040) (lf 335897) (lf 335897)) (node (lf 62125695688721) (lf 864791192066850870) (lf 62125695688721) (lf 62125695688721)) (node (lf 100949364644899552838074382) (lf 1022431476434206768) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7583965233) (lf 846766893925957664) (lf 7583965233) (lf 7583965233))) (node (node (lf 14026940559) (lf 119858310889516) (lf 14026940559) (lf 14026940559)) (node (lf 135802102669463) (lf 963882477960216652) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 8559955859918876213260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 115457101795695841518534718) (lf 7305739412282139934768) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12550627475) (lf 13691224140) (lf 12550627475) (lf 12550627475)) (node (lf 106115557138605) (lf 125352648048740) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232909938767) (lf 846754799298019342) (lf 52232909938767) (lf 52232909938767)) (lf 3162407)) (node (node (lf 1384489) (lf 1026915281362780204) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1022408384944848918) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 8560081965106489327636) (lf 62129454243881) (lf 62129454243881)) (lf 3359067))) (node (node (node (lf 1812062219) (lf 139647037456430) (lf 1812062219) (lf 1812062219)) (node (lf 864788446778294416) (lf 918836586618650682) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1712209) (lf 1022424880169648188) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 999895880608120864) (lf 1728691) (lf 1728691))) (node (node (lf 12013723795) (lf 1015854) (lf 12013723795) (lf 12013723795)) (node (lf 94300641405253634983526424) (lf 963883578277150798) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 122609976533143) (lf 990868890009731084) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389533761) (lf 7305757431078695960632) (lf 8389533761) (lf 8389533761))) (node (node (lf 103364428988556) (lf 14362312790) (lf 103364428988556) (lf 103364428988556)) (node (lf 1144019871287689398) (lf 1022401787203895308) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1144036915530088654) (lf 8560117990604973473806) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3424565)) (node (node (lf 12416524453) (lf 113257214492718) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 1022418280818081818) (lf 5973286981) (lf 5973286981)) (node (lf 893003) (lf 6789095455934860443670) (lf 893003) (lf 893003)) (lf 3408231))))) (node (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 139646433361966) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1044959918455324698) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 891795194289324054) (lf 614443) (lf 614443))) (node (node (lf 10403045515) (lf 100064618840118) (lf 10403045515) (lf 10403045515)) (node (lf 12282405043) (lf 981886981670387770) (lf 12282405043) (lf 12282405043)) (node (lf 62127843418129) (lf 1022438074309378108) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121131093) (lf 990893079265738784) (lf 8121131093) (lf 8121131093))) (node (node (lf 1220629) (lf 113261777895476) (lf 1220629) (lf 1220629)) (node (lf 101717107974297) (lf 1035941172315209806) (lf 101717107974297) (lf 101717107974297)) (node (lf 9076798002144061472918) (lf 7674593209172499939340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293443) (lf 8117504242315940200504) (lf 3293443) (lf 3293443))) (node (node (lf 1297071879269580816) (lf 14630748250) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 35738356228129) (lf 1022418279878557708) (lf 35738356228129) (lf 35738356228129)) (node (lf 14899970264) (lf 8117459183229922230286) (lf 14899970264) (lf 14899970264)) (lf 3473719))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 927840487606960180) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140421) (lf 1022408385884373028) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 7674638250666331865110) (lf 7584194661) (lf 7584194661))) (node (node (lf 11611021453) (lf 1035945571099918422) (lf 11611021453) (lf 11611021453)) (node (lf 93091568025198314593337364) (lf 927847084408291392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 972891875365814352) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 1044953867785797664) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256632912558071889926) (lf 12214796342) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 94905178115550791936065562) (lf 116556286525524) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 104576584816600607743361050) (lf 8560172032700990390284) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211535)) (node (node (lf 88255274378863047984037892) (lf 94566321864748) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115691421873) (lf 1022418280012775438) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678076773038304280612) (lf 792714901499150356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439))) (node (node (node (lf 188423) (lf 12214919222) (lf 188423) (lf 188423)) (node (lf 34637904994343) (lf 9371981916323250487348) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707800064226900869260) (lf 1022431475763118118) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584210991) (lf 936833390257373210) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 139647037456504) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930791) (lf 1035933475733815360) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510599237829) (lf 7305550241306580729868) (lf 121510599237829) (lf 121510599237829)) (node (lf 1007707) (lf 8117360117232259432486) (lf 1007707) (lf 1007707))) (node (node (lf 3825475609) (lf 119859653066816) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860077) (lf 1035947769384976474) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853205) (lf 6493929531958414721038) (lf 14832853205) (lf 14832853205)) (lf 3244315)) (node (node (lf 56628540203047) (lf 864785694777147436) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926090784102505085681668) (lf 1022418280415428628) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108608413863) (lf 7674593213570546450452) (lf 128108608413863) (lf 128108608413863)) (lf 3342673))) (node (node (node (lf 1253511) (lf 94567060062252) (lf 1253511) (lf 1253511)) (node (lf 91880723694654925561987088) (lf 954863184077553718) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609573945487) (lf 1044931877553332272) (lf 122609573945487) (lf 122609573945487)) (node (lf 2023669) (lf 828753594659684384) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 12214255662) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8486529206778466173004) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 7674521151578461880332) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443547838) (lf 7305793455477668479024) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 981886983751221386) (lf 13825441870) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1564735) (lf 1144040757645934694) (lf 1564735) (lf 1564735)) (node (lf 1576329145188302926) (lf 7674584203072756809742) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3375405)) (node (node (lf 3288670245) (lf 94566322470956) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1022425977131155478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642281) (lf 8560136008302017871892) (lf 66528037642281) (lf 66528037642281)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3457387) (lf 286731) (lf 286731)) (node (lf 11611234467) (lf 9371765743541136310324) (lf 11611234467) (lf 11611234467)) (node (lf 13893214411) (lf 124806381305888) (lf 13893214411) (lf 13893214411)) (node (lf 1941707) (lf 1044917583901622294) (lf 1941707) (lf 1941707))) (node (node (lf 13624369291) (lf 102263642095674) (lf 13624369291) (lf 13624369291)) (node (lf 12550856883) (lf 1035930176930496570) (lf 12550856883) (lf 12550856883)) (node (lf 14027448525) (lf 1044959920871243838) (lf 14027448525) (lf 14027448525)) (node (lf 8389566517) (lf 1044938474622779424) (lf 8389566517) (lf 8389566517))) (node (node (lf 10182981059645284720644) (lf 126455917625396) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 7084382990303170461848) (lf 963886876812034132) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 12691760790363645214744) (lf 7674638245168773726220) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211529) (lf 8191291220809935880252) (lf 3211529) (lf 3211529))) (node (node (lf 1297071879269580816) (lf 15301836900) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 4362592289) (lf 1022431474018287628) (lf 4362592289) (lf 4362592289)) (node (lf 1859683) (lf 8560289127390813863950) (lf 1859683) (lf 1859683)) (lf 3359035))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 9371900851529957670964) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947140) (lf 1022421580024102948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501029) (lf 7674674279463350894614) (lf 8389501029) (lf 8389501029))) (node (node (lf 7527046280383705464964) (lf 119855828041818) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996995733) (lf 954868682172563520) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 1044959922079203408) (lf 14698569875) (lf 14698569875)) (node (lf 17114783959) (lf 6936768495413189017636) (lf 17114783959) (lf 17114783959))) (node (node (lf 963853893275631750) (lf 113262180548666) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 1144030862041350228) (lf 105015911211163) (lf 105015911211163)) (node (lf 9224371956933029675210) (lf 8560262104693537964044) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3178773)) (node (node (lf 99517145063587) (lf 7527082324569524437036) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115624304816) (lf 1022431474152505358) (lf 106115624304816) (lf 106115624304816)) (node (lf 128108474179749) (lf 972858889278324756) (lf 128108474179749) (lf 128108474179749)) (lf 3342663))) (node (node (node (lf 1237127) (lf 14228185172) (lf 1237127) (lf 1237127)) (node (lf 34637770711055) (lf 1144013269855305780) (lf 34637770711055) (lf 34637770711055)) (node (lf 1695823) (lf 828759095103651888) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 7674638252865355120666) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473613) (lf 98967589650476) (lf 3288473613) (lf 3288473613)) (node (lf 93696104730989123407855654) (lf 105561438748736) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307415701) (lf 5534689831825006821388) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056379) (lf 7305766428382346068006) (lf 2056379) (lf 2056379))) (node (node (lf 12416393367) (lf 12885917760) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 119855089909850) (lf 68723570810925) (lf 68723570810925)) (node (lf 14832853205) (lf 8559964868217642598414) (lf 14832853205) (lf 14832853205)) (lf 3277089)) (node (node (lf 88859811120685952419553286) (lf 918828890305691692) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125907840311491) (lf 1022431474555158548) (lf 125907840311491) (lf 125907840311491)) (node (lf 8781695141208057757862) (lf 7010555462912068419604) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3424599))) (node (node (node (lf 1253521) (lf 94567060701228) (lf 1253521) (lf 1253521)) (node (lf 106114751766697) (lf 1026920778115612726) (lf 106114751766697) (lf 106114751766697)) (node (lf 122609439662223) (lf 855785090914435128) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023651) (lf 846773490995822624) (lf 2023651) (lf 2023651))) (node (node (lf 5570207763) (lf 13825065006) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1035940071998275660) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 7674539165976971395084) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523849841) (lf 7674737344151785357360) (lf 8523849841) (lf 8523849841))) (node (node (lf 12684845197) (lf 14227996756) (lf 12684845197) (lf 12684845197)) (node (lf 69823216705583) (lf 8322482288) (lf 69823216705583) (lf 69823216705583)) (node (lf 14967038159) (lf 8117315068041846112270) (lf 14967038159) (lf 14967038159)) (lf 3408175)) (node (node (lf 7046832169) (lf 1144016568389681198) (lf 7046832169) (lf 7046832169)) (node (lf 1035945575865442438) (lf 1022439171270885398) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638249700) (lf 7674737328758622568468) (lf 15638249700) (lf 15638249700)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550758539) (lf 7527136372163099492404) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 124807723647008) (lf 13893198019) (lf 13893198019)) (node (lf 1958059) (lf 7674584207470803320854) (lf 1958059) (lf 1958059))) (node (node (lf 9887797105876965343236) (lf 105562176979008) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550824083) (lf 102262903865402) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1022438074846249028) (lf 1728595) (lf 1728595)) (node (lf 16443547861) (lf 936856480001851424) (lf 16443547861) (lf 16443547861))) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (node (lf 864792845495894168) (lf 981901275053113428) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14564384981) (lf 7231952416195958210572) (lf 14564384981) (lf 14564384981)) (node (lf 3326217) (lf 8560181070686570725444) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 15436054630) (lf 11476967587) (lf 11476967587)) (node (lf 35738221944865) (lf 1044959917515800588) (lf 35738221944865) (lf 35738221944865)) (node (lf 811043) (lf 7305586274501646270484) (lf 811043) (lf 811043)) (lf 3522875))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 130304007577741) (lf 981883683135504436) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 1022438072698765348) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389500973) (lf 8560136009401529499670) (lf 8389500973) (lf 8389500973))) (node (node (lf 9961593089371192508422) (lf 125353386180708) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 981890279399964736) (lf 103915996881045) (lf 103915996881045)) (node (lf 51133264076821) (lf 1044959922616074328) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131097) (lf 8560118002699601379364) (lf 8121131097) (lf 8121131097))) (node (node (lf 1253401) (lf 12483166266) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 8486529212276024311894) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956382669815962) (lf 6493920524759159963662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293461)) (node (node (lf 99517413531813) (lf 7084387488397454164012) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 1044959917650018318) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 6493992585651732906004) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3359055))) (node (node (node (lf 204817) (lf 1106032) (lf 204817) (lf 204817)) (node (lf 35737416622125) (lf 7896071254737473241142) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232104501263) (lf 855780692867924016) (lf 52232104501263) (lf 52232104501263)) (node (lf 7584161873) (lf 747687700647411744) (lf 7584161873) (lf 7584161873))) (node (node (lf 5436219409) (lf 113261241024556) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 927853681478058060) (lf 105015777091735) (lf 105015777091735)) (node (lf 8117540287063797563540) (lf 7231790286609372577804) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 114852565098911132447113276) (lf 8560226090190170095654) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14564139161) (lf 119860458373196) (lf 14564139161) (lf 14564139161)) (node (lf 103916399665325) (lf 9371981942711529554020) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810637) (lf 738668406630514702) (lf 1810637) (lf 1810637)) (lf 3227941)) (node (node (lf 8486322021408760414342) (lf 9371927868729675431980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1026932878448541828) (lf 1022401787874983958) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500755045) (lf 7969786154746709934100) (lf 66527500755045) (lf 66527500755045)) (lf 3211609))) (node (node (node (lf 1138699) (lf 9060614190) (lf 1138699) (lf 1138699)) (node (lf 97318323159184) (lf 1144014369366966326) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125297806) (lf 1022435875017654328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056403) (lf 936845484885409824) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 15435874350) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 1144026463994773580) (lf 66524816023607) (lf 66524816023607)) (node (lf 119311441649815) (lf 891789696731185164) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523751489) (lf 8560226095687728234544) (lf 8523751489) (lf 8523751489))) (node (node (lf 14832279693) (lf 126458199326806) (lf 14832279693) (lf 14832279693)) (node (lf 140200686117047) (lf 1022395190134030348) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202699612375) (lf 8560081961807954444302) (lf 140202699612375) (lf 140202699612375)) (lf 3244337)) (node (node (lf 12416524455) (lf 1144019866924613678) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1022408385213284378) (lf 5973286983) (lf 5973286983)) (node (lf 15638233256) (lf 8560280123490093989908) (lf 15638233256) (lf 15638233256)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 9371810779537410097204) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 120952923586592) (lf 14698504331) (lf 14698504331)) (node (lf 2056363) (lf 7674593214670058078230) (lf 2056363) (lf 2056363))) (node (node (lf 9731940491) (lf 113258758373454) (lf 9731940491) (lf 9731940491)) (node (lf 33538930286613) (lf 8043699256020504772672) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430150867) (lf 1022435875957178438) (lf 14430150867) (lf 14430150867)) (node (lf 8523817079) (lf 1044943972181000224) (lf 8523817079) (lf 8523817079))) (node (node (lf 14295670933) (lf 119858981978166) (lf 14295670933) (lf 14295670933)) (node (lf 33539064487963) (lf 1026937271326900308) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 8560117989505461846028) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 8560262142076933308496) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 1015928) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362543153) (lf 124804099473422) (lf 4362543153) (lf 4362543153)) (node (lf 1859747) (lf 6493947549655459119124) (lf 1859747) (lf 1859747)) (lf 3227973))) (node (node (node (lf 1351813) (lf 3408255) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 1026919679409291316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793800333) (lf 1022420480646676518) (lf 121509793800333) (lf 121509793800333)) (node (lf 130307430383788) (lf 7674737329858134196246) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 113259362508934) (lf 1144040758115811430) (lf 113259362508934) (lf 113259362508934)) (node (lf 9002839869819446395028) (lf 1026926276210622528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632852) (lf 5460875833932270125068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66527500640313) (lf 8560172045895129923620) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972893719) (lf 112163071557696) (lf 5972893719) (lf 5972893719)) (node (lf 35738222026797) (lf 117656066588758) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718605901) (lf 8559955861018387841038) (lf 68725718605901) (lf 68725718605901)) (lf 3227927)) (node (node (lf 8412526037914533249156) (lf 7822284272944942678060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8338874188302428700867) (lf 1022407285298987028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 7674584206371291693076) (lf 57731273252903) (lf 57731273252903)) (lf 3178833))) (node (node (node (lf 598041) (lf 1015813) (lf 598041) (lf 598041)) (node (lf 62126769446957) (lf 9371810780636921724982) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858300615) (lf 972874283179769904) (lf 114912858300615) (lf 114912858300615)) (node (lf 111225344864161882050265136) (lf 936838887815544864) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 11879456909) (lf 126455380754476) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841255) (lf 963882478497087564) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834291348) (lf 675616912067182604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140204310257855) (lf 7674674293757002055728) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14698111123) (lf 116562057658446) (lf 14698111123) (lf 14698111123)) (node (lf 12953559221) (lf 1144039658134372452) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451415) (lf 936826793187606542) (lf 69825364451415) (lf 69825364451415)) (lf 3211559)) (node (node (lf 2751782949) (lf 1035922479812231212) (lf 2751782949) (lf 2751782949)) (node (lf 47834058006599) (lf 792716004433461270) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 7010591491709087449108) (lf 66528037642341) (lf 66528037642341)) (lf 3391835))) (node (node (node (lf 9597722763) (lf 927840488345157684) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 927843786141843514) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1022425979681292348) (lf 62127843434573) (lf 62127843434573)) (node (lf 9224480056518695862450) (lf 1044931877552914464) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161207443) (lf 17046683694) (lf 14161207443) (lf 14161207443)) (node (lf 94300641436780481776779288) (lf 981897975981359182) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 9076798002144061571270) (lf 1044912086343483404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121098305) (lf 7674692312553558081592) (lf 8121098305) (lf 8121098305))) (node (node (lf 120956615032972) (lf 125358956118106) (lf 120956615032972) (lf 120956615032972)) (node (lf 139650863194298) (lf 124803965255692) (lf 139650863194298) (lf 139650863194298)) (node (lf 14967087321) (lf 7674692289463813898254) (lf 14967087321) (lf 14967087321)) (lf 3473717)) (node (node (lf 15637749925) (lf 117655261069358) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 1022420479841370138) (lf 7047028805) (lf 7047028805)) (node (lf 892971) (lf 7674539171474529533974) (lf 892971) (lf 892971)) (lf 3424615))))) (node (node (node (node (node (lf 286727) (lf 3359083) (lf 286727) (lf 286727)) (node (lf 3154485291) (lf 8322482222) (lf 3154485291) (lf 3154485291)) (node (lf 5302231115) (lf 124805575901216) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 936831191234117654) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11476787339) (lf 1144014369970962486) (lf 11476787339) (lf 11476787339)) (node (lf 12550840499) (lf 1026922977138868282) (lf 12550840499) (lf 12550840499)) (node (lf 12396576851988690042896) (lf 1044959920737026108) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131061) (lf 1044936275599491104) (lf 8121131061) (lf 8121131061))) (node (node (lf 10182836929063844724740) (lf 116560312827956) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115288719529) (lf 113258020077646) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076798001593970114710) (lf 7969741114352389636108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3514795) (lf 8560226100085774745656) (lf 3514795) (lf 3514795))) (node (node (lf 158331889188880) (lf 126459138850916) (lf 158331889188880) (lf 158331889188880)) (node (lf 4362592313) (lf 1022420478901846028) (lf 4362592313) (lf 4362592313)) (node (lf 14899970256) (lf 8117504219226196017166) (lf 14899970256) (lf 14899970256)) (lf 3227961))) (node (node (node (lf 1597579) (lf 3408249) (lf 1597579) (lf 1597579)) (node (lf 97318390292645) (lf 8412670159695316156468) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1022413883442593828) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389533805) (lf 8117360108436166410262) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758505101) (lf 117656804786262) (lf 13758505101) (lf 13758505101)) (node (lf 93091568025196665124454420) (lf 927847084676726848) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1022435876628267088) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 1044956066809085984) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256777027746147745798) (lf 12214829110) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 94905178124557991190806554) (lf 116556554960980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 104576584825607806998102042) (lf 7969885229540465754124) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244303)) (node (node (lf 88255274414891845003001860) (lf 1144008871808188460) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115691389105) (lf 1022420479036063758) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132933) (lf 828743699054985236) (lf 130307766132933) (lf 130307766132933)) (lf 3211591))) (node (node (node (lf 319495) (lf 12483354682) (lf 319495) (lf 319495)) (node (lf 26941189316623) (lf 98964100481076) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132620) (lf 1022435873809694758) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 1044919782924877850) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288473615) (lf 139646903238780) (lf 3288473615) (lf 3288473615)) (node (lf 34638441930775) (lf 9371981922920320254016) (lf 34638441930775) (lf 34638441930775)) (node (lf 134705007239381) (lf 7674485122781442850828) (lf 134705007239381) (lf 134705007239381)) (node (lf 1007675) (lf 8560081975002093977638) (lf 1007675) (lf 1007675))) (node (node (lf 5972959257) (lf 126456722931776) (lf 5972959257) (lf 5972959257)) (node (lf 35738221977645) (lf 119854821408858) (lf 35738221977645) (lf 35738221977645)) (node (lf 14832853197) (lf 6789077437138304417806) (lf 14832853197) (lf 14832853197)) (lf 3178785)) (node (node (lf 88858040197222780681601030) (lf 9371810775139363586092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 97926681079912863791333380) (lf 1022420479438716948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 8560036929110215540756) (lf 131407143297191) (lf 131407143297191)) (lf 3424597))) (node (node (node (lf 1384583) (lf 837764092583575559) (lf 1384583) (lf 1384583)) (node (lf 91882494582086001678942224) (lf 9371900852629469298742) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 131405666967695) (lf 1044959919931719728) (lf 131405666967695) (lf 131405666967695)) (node (lf 2007267) (lf 936839987327189024) (lf 2007267) (lf 2007267))) (node (node (lf 1543675923) (lf 12482723886) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 1026932872743518284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 7969669056758351577100) (lf 47834326425623) (lf 47834326425623)) (node (lf 1148555359906676926) (lf 7674728336952530599984) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10403094669) (lf 117661971955796) (lf 10403094669) (lf 10403094669)) (node (lf 35738356211759) (lf 126452159676518) (lf 35738356211759) (lf 35738356211759)) (node (lf 14967070935) (lf 8560027918612425900046) (lf 14967070935) (lf 14967070935)) (lf 3391789)) (node (node (lf 3825541157) (lf 1144008871808794668) (lf 3825541157) (lf 3825541157)) (node (lf 963883583311200390) (lf 1022431474689376278) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 108807751456828358694338600) (lf 7674701299961603538964) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3195229)))) (node (node (node (node (lf 548875) (lf 3506539) (lf 548875) (lf 548875)) (node (lf 12550774955) (lf 7084387492795500675124) (lf 12550774955) (lf 12550774955)) (node (lf 13758980291) (lf 124806918242336) (lf 13758980291) (lf 13758980291)) (node (lf 1941675) (lf 6789140491931134230550) (lf 1941675) (lf 1941675))) (node (node (lf 7453250302387237781643) (lf 1144016568994218042) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388643) (lf 1035930177198932026) (lf 12282388643) (lf 12282388643)) (node (lf 14027448465) (lf 1022425980218163268) (lf 14027448465) (lf 14027448465)) (node (lf 7852564565) (lf 936853181466918944) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268876947) (lf 12080513076) (lf 10268876947) (lf 10268876947)) (node (lf 864792845495992488) (lf 8412697198885266473044) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103972048106303450790821912) (lf 8117360102938608271372) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227913) (lf 8560226102284798001212) (lf 3227913) (lf 3227913))) (node (node (lf 1335331) (lf 139653278580836) (lf 1335331) (lf 1335331)) (node (lf 35738222010417) (lf 1022435872064864268) (lf 35738222010417) (lf 35738222010417)) (node (lf 827491) (lf 675621310113693716) (lf 827491) (lf 827491)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3375485) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 963869284625989684) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1022424878559035428) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315693645) (lf 8117396137233185439766) (lf 7315693645) (lf 7315693645))) (node (node (lf 1171471) (lf 1035953267547095140) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 954868682440998976) (lf 99517816152213) (lf 99517816152213)) (node (lf 8043744303020015894674) (lf 990910671921840216) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114783927) (lf 7674638258362913259556) (lf 17114783927) (lf 17114783927))) (node (node (lf 7896026202252887867526) (lf 117660227125306) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 1144030862041382996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675162) (lf 8560280119092047478796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195157)) (node (node (lf 99517413499043) (lf 810742499248603180) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115624272048) (lf 1022435872199081998) (lf 106115624272048) (lf 106115624272048)) (node (lf 134705543946405) (lf 990873288056242196) (lf 134705543946405) (lf 134705543946405)) (lf 3375437))) (node (node (node (lf 1368199) (lf 14630838362) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169894) (lf 1144013269855338548) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784583) (lf 1022418282294476848) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718439) (lf 8560081968405024210970) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 100067101294636) (lf 5435957261) (lf 5435957261)) (node (lf 93696104730989123407855638) (lf 1144019866925072448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 666609712812425228) (lf 134704738771093) (lf 134704738771093)) (node (lf 8389501021) (lf 7674701309857208188966) (lf 8389501021) (lf 8389501021))) (node (node (lf 14563877015) (lf 139650862661696) (lf 14563877015) (lf 14563877015)) (node (lf 106115557187765) (lf 1035953266137808996) (lf 106115557187765) (lf 106115557187765)) (node (lf 14832853197) (lf 6493947546356924235790) (lf 14832853197) (lf 14832853197)) (lf 3293473)) (node (node (lf 127005875298467) (lf 954857687324721196) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182403) (lf 1022435872601735188) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 7231916391796985692180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473751))) (node (node (node (lf 1384593) (lf 98965106622510) (lf 1384593) (lf 1384593)) (node (lf 106114751766673) (lf 100063880544310) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092566125297862) (lf 1022421581366280248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023635) (lf 855780690384781344) (lf 2023635) (lf 2023635))) (node (node (lf 1812127763) (lf 14227767342) (lf 1812127763) (lf 1812127763)) (node (lf 35737953558581) (lf 1035940072535146572) (lf 35737953558581) (lf 35737953558581)) (node (lf 103367511432038389123694614) (lf 792710503452639244) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523849793) (lf 8560181059691454447664) (lf 8523849793) (lf 8523849793))) (node (node (lf 14832328845) (lf 14228062292) (lf 14832328845) (lf 14832328845)) (node (lf 69823216672815) (lf 139646433460336) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587351) (lf 7231916388498450808846) (lf 17114587351) (lf 17114587351)) (lf 3440943)) (node (node (lf 7046897705) (lf 105560632983598) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489704943750) (lf 1044959918186889238) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108541542568) (lf 8560181044298291658772) (lf 128108541542568) (lf 128108541542568)) (lf 3342687)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 837764100167843978) (lf 7822284277342989189172) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14698537163) (lf 124807857881120) (lf 14698537163) (lf 14698537163)) (node (lf 1859787) (lf 8117306065240637866006) (lf 1859787) (lf 1859787))) (node (node (lf 81000834017446539126980612) (lf 927853682484691020) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6863008549520194945170) (lf 1144016568390189114) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839167571) (lf 1022439174357893188) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1044942872669356064) (lf 16443547829) (lf 16443547829))) (node (node (lf 12147957909) (lf 105565330604086) (lf 12147957909) (lf 12147957909)) (node (lf 864792845361676440) (lf 981901275321548884) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 119311441764505) (lf 7674674273965792755724) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 983152) (lf 12013838499) (lf 12013838499)) (node (lf 4362575921) (lf 1022398488803180558) (lf 4362575921) (lf 4362575921)) (node (lf 1876195) (lf 7674521155976508391444) (lf 1876195) (lf 1876195)) (lf 3350935))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 103915460010125) (lf 8486529193584326639668) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 1044959919126413348) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 7674701301061115166742) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961593105863934074886) (lf 125353386246244) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 6936804533563976614036) (lf 981890280205271104) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 1022439175968505948) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121032793) (lf 7674692301558441803812) (lf 8121032793) (lf 8121032793))) (node (node (lf 1677910037) (lf 12483231802) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 1026938370838528086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810525) (lf 7674512145478718750734) (lf 1810525) (lf 1810525)) (lf 3326229)) (node (node (lf 125906229502117) (lf 837764097012875308) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 1022399588717477908) (lf 13624713411) (lf 13624713411)) (node (lf 9003056068993060733092) (lf 6789140490831622602772) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408207))) (node (node (node (lf 335889) (lf 983045) (lf 335889) (lf 335889)) (node (lf 62125695688749) (lf 8043645207327418089526) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644900102929465414) (lf 1022424879364341808) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584161841) (lf 792723697592205344) (lf 7584161841) (lf 7584161841))) (node (node (lf 9731956877) (lf 116559775957036) (lf 9731956877) (lf 9731956877)) (node (lf 135802505339063) (lf 954875278705459276) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002018649834406036) (lf 7674512144379207122956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2089087) (lf 6936804530807277813808) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 13691125836) (lf 1269787) (lf 1269787)) (node (lf 12685107381) (lf 125352647983204) (lf 12685107381) (lf 12685107381)) (node (lf 14832804045) (lf 792711602964267022) (lf 14832804045) (lf 14832804045)) (lf 3260709)) (node (node (lf 1035927981128999046) (lf 1026915280557473836) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276495052932) (lf 124804636344342) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642343) (lf 8117360107336654782484) (lf 66528037642343) (lf 66528037642343)) (lf 3227993))) (node (node (node (lf 1006739467) (lf 9060679726) (lf 1006739467) (lf 1006739467)) (node (lf 105564995944592) (lf 864793391090106426) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125265038) (lf 1022438074040942648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1859795) (lf 972874282441244704) (lf 1859795) (lf 1859795))) (node (node (lf 14161191059) (lf 917550) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023605) (lf 112158508515404) (lf 66524816023605) (lf 66524816023605)) (node (lf 135804250415255) (lf 936825693675978764) (lf 135804250415255) (lf 135804250415255)) (node (lf 8389599345) (lf 8560280138883256778800) (lf 8389599345) (lf 8389599345))) (node (node (lf 14832607381) (lf 14362214486) (lf 14832607381) (lf 14832607381)) (node (lf 140200551866551) (lf 1022398488668962828) (lf 140200551866551) (lf 140200551866551)) (node (lf 140202699612367) (lf 7674674275065304383502) (lf 140202699612367) (lf 140202699612367)) (lf 3260721)) (node (node (lf 15637749927) (lf 112158239719470) (lf 15637749927) (lf 15637749927)) (node (lf 7047028807) (lf 792718203456716826) (lf 7047028807) (lf 7047028807)) (node (lf 893027) (lf 8560289130689348747284) (lf 893027) (lf 893027)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (node (lf 33538393350157) (lf 918833288083767348) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 124809334456352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1663147) (lf 6789194535126662774806) (lf 1663147) (lf 1663147))) (node (node (lf 11610988683) (lf 963886877550231636) (lf 11610988683) (lf 11610988683)) (node (lf 31339638464533) (lf 918839884616663104) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698586323) (lf 1022438074980466758) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 990906273405468704) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230218758660702340) (lf 125356540198966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064422427) (lf 1035944470044786772) (lf 33539064422427) (lf 33539064422427)) (node (lf 52233044189211) (lf 7674692288364302270476) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293453) (lf 8560280156475442823248) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 17046683768) (lf 1351717) (lf 1351717)) (node (lf 4362543137) (lf 1022407284896333838) (lf 4362543137) (lf 4362543137)) (node (lf 1876069) (lf 7674539170375017906196) (lf 1876069) (lf 1876069)) (lf 3260741))) (node (node (node (lf 1613957) (lf 3309953) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 1035926877858742324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1022421580158320678) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 8560181045397803286550) (lf 1957999) (lf 1957999))) (node (node (lf 113259295359110) (lf 1144040758250029158) (lf 113259295359110) (lf 113259295359110)) (node (lf 9002857884217955877012) (lf 9371972915721065496640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237843) (lf 639588115048153100) (lf 121510599237843) (lf 121510599237843)) (node (lf 113643491687329514818043960) (lf 8117459195324550135844) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214797333) (lf 113262583201856) (lf 2214797333) (lf 2214797333)) (node (lf 68723839311931) (lf 1026940569324912730) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556749) (lf 675618011578810382) (lf 68725718556749) (lf 68725718556749)) (lf 3277079)) (node (node (lf 8412526040113556504708) (lf 7896071249239915102252) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1022408384810631188) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798918) (lf 8560027921910960783380) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211601))) (node (node (node (lf 598057) (lf 1089660) (lf 598057) (lf 598057)) (node (lf 62125695672337) (lf 918834387595395126) (lf 62125695672337) (lf 62125695672337)) (node (lf 122609573945547) (lf 1022435874480783408) (lf 122609573945547) (lf 122609573945547)) (node (lf 958563) (lf 972867685371379744) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 11543642156) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 8412697194487219961932) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761367) (lf 6051207673089068548108) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 8560118009296671146032) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12550627467) (lf 125358150811726) (lf 12550627467) (lf 12550627467)) (node (lf 12953559213) (lf 1144039658134405220) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 972855590743441422) (lf 69825364451407) (lf 69825364451407)) (lf 3227943)) (node (node (lf 3288670247) (lf 9371981911925203976236) (lf 3288670247) (lf 3288670247)) (node (lf 56630687948871) (lf 1022413882503069718) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 7674674278363839266836) (lf 62129454227529) (lf 62129454227529)) (lf 3440987))) (node (node (node (lf 10403029131) (lf 98965107179572) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 954865383100809274) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434569) (lf 1022431477239513148) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 846777889042399264) (lf 2007157) (lf 2007157))) (node (node (lf 12013756563) (lf 100067638165556) (lf 12013756563) (lf 12013756563)) (node (lf 94300641436780481642561560) (lf 981897976518230094) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8191327264458147414166) (lf 7231862344203410636812) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1729451534465302592) (lf 8560136028093227171896) (lf 1729451534465302592) (lf 1729451534465302592))) (node (node (lf 120958896783508) (lf 126458467762266) (lf 120958896783508) (lf 120958896783508)) (node (lf 139650863194294) (lf 1022407284762116108) (lf 139650863194294) (lf 139650863194294)) (node (lf 14967087313) (lf 7674701296663068655630) (lf 14967087313) (lf 14967087313)) (lf 3522869)) (node (node (lf 12416589993) (lf 119854284357678) (lf 12416589993) (lf 12416589993)) (node (lf 5973352521) (lf 1022424877887946778) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 738672804677025814) (lf 909355) (lf 909355)) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p25945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x75e02781d6837700f40dd45318d9614c2297c6cb0a5d0cde36683368a6b1b2c29a452d8d9614b2299c6cb0a6506762ce819c877b166c1de40bf809602fa2e7c5990b9d04b6026812c825f01340974133809a04ca098c04d026102f602580bc8173012c05c40bb809602ea056c0390159047e01d811e8257013409545b38b2e16ca2dbc5970b6d17362cc85cc8b9716642e545c98b3217220dcc03d0371070601e81c0837b00f40de41bf807a06fa1eac03f07a90f4e01f83d287af00fc1eb43d9807e0f62197c6cd065d0cc6366833086671b3419943358d9a0cd22dac5970b6916e62cb85b8950b1b045424feb807a3faa7d5c6cb1f553e560278f949eaf00fc7ab49e18d922782380c701002927862b886e08113113424440878172021c0448620934b27844d289f304ae27124d2c25904ba26924f0cac9140609544f04ff587d6166c1dd867c9fe719f40818ff18c323fc27e6c1431f993fc630b808f1f1d39b67f88e7f073a39b27f8c39f07423b5a22fc45f0ad6107a7f7c18302fe01fc056445d88ba0ee41f44fed811202ea542c6c50d8e2a127e1c6310342088a20cc02708323f0a7f5c067003e06f27f4c04d009e0baa3c6c5910c921a9c0e285c08e131c243c64fe79f0e093a7f2c40b1e4d3f8e2be817c9e53082c79442fd83de0bf23ddc8170f7514a601d80390032005c0c1817b0a5205927f0c2970cf91fe6363820b06d20c823bec7f9102e1df23b4c7f710521da27efc7710f251dae41d876a9fbb07746254fcb9f9601827edc0611f96026a3fec7fd10521ee27ecc8170ff11c8e0218722816b010c05a472390561c8c05a470f904a1c3c0304fd78f8a061c3cb87509fab0d7415d4fb980c23ee40d14fd3829a01ca7e8c7d30e7320ac39c49b58ffe1f8240dc8311036198a4d5ca0f136a0d0c4d54a0f868a0d34507455f830e157c39e4fcf81a206327e6c037096e3f340848f498faa1cbe416872e8e331c647a4826a936326c41a189b89f9b0fec2894fcb9f761c327e4c4e908aa226a7e3c0e7024d3f160a7812a9ed33da438c4fc387d611e23c1c8290f052076414881d0cc51f5e41287d696671d1c2b0c82b0e45157e412874a8abb15742af8b328abb15742b08b009f831ffc3c94fbf80c21c3c4128fbd8e96061a7bfc6a509d63dfc2df47bf8f7e3eee41687189f731d4c386471180c21c443ec4755904a1d527dbc0db00e52bee0aa80728abf157c57d432386461e5429344dd85d60b8c07c814d0259135626a866909b93ed614a8293081d1e563ca87990fc93ece36486ab0c9e1b8a7cfcf9f0dc51f3641487cc9013190c23e86071012115a7d8c0e100e53ebe3cc87948fff205c3ff4f7b8c0e3dec3c94fad9e6a20ba3dac83b0f693e062c88f809f57185c33b85329f530f7c2df4fa7879600ba792c1ff062d104e2068440842b1b3410a83351e4a0a4c14a84129f4b1d34256c71100c10856366861f042608542564fa38e961e1e41287869f4307f42f94809901220c43db478b8fda1e2a276c49b09d91c2638487649f3f19c4197480d901a181a7cec3d108813e6631d8f989f37083c1ac8f99815608fa3edc83b0fb5141607c813284ef1284251802e84e709dc037827289ff141433784fe8b8716442e14f8d881a3e327cbc6ad0dc13e562cc859d03a5201e38488070c0d3e4e303824f101220c43b647e383e609c2383c7070fc53e4605582408fbb20c43ee4413883a106c017440f8826103c0174f8f8b36167401747b3902e1eca7c6c63b1ea13e2e24c85390a413e262cb86391ea13e1e3b78f8590521ff27c1c20704ae093a188c3110c0d3e061ef85c29eff1ffc40b87ce9efb181c3f08f7b902e20327bcc20b05060c9a7bbc49709d5291e2e98a46885f148421787db10761eba7bac7db107620ba3b8c8170ee13dce05f80bd004601b4096478981e2047a0e8c04f03a10bf617e80610f121c4640887109ee30ed41f442c1807a07c40c981bc856f0adc33582c09edf013c0f981d09edb04fc074810703123dae3978f69905a1d2207bc0cb030903d607b80f50cf93d9e143832e9ecb0a141724f638ce219ec27e4f619ec239ac0f78e7c9ec307ac0f68e869ebf00ec0a880728b8f16642e386209ebb064c0dd4f5b83fa17c27acc051077210341f34f578b2e166c1ea4f559ea2188436581649ea707cc0f8823a9d273a4c1f983f11d293a4e74c83f91d253c8e7918e9d07e23a5a791c3f707fa3a4a234c46907da0fac23083b5088111a62348f229ea31b3410786209e9f05547a54e559caa39a40ee8e609cab078c0f48e549e9b077c0f68e689e97013c0fa80729b53059c0b68da89e9320b43b94f4780a201ca7a2c6570cb63a8a7a1c3a9046609ea7a0c5990d921aac33e4753905a1d4a79fc1f1009e064c0ea4f3d81ba037c73a4f3b83fe080c7634f39809e07cc0eb47a590561e9279bc5fd0daa20bc384878d10320c8430186628bfb17dc2fe86630642207441487909e5b127c2a285698d9615a47964f3590761e32799c287057d16c62cb85b09e6304740bf4f2f879a00ba2b9c6cb094a15cc796c4170a593cae2cb83d10b7120f641e878f90621e3a794c28106410c464188808861f0c44038830e9e4f1b1424c853b0a413c96299867b066912b629984ab095a00ba791c3b907dd3c86036807104f5268e10582091345) (q (ReplayFast.packedGroup 6 0x1c7e02e805900be068c3ac87350e3e42de083800b012542d602e8059001a00440499079021142ce0748108a163118427d83e6a15f1cec856c72f0211056628f8158a157017402f81a7021a42a63ac8734a14f0b240c881ca8e8b01dc3a250a59f761c92361c1070d86049a851c28b005d1d1605a90a30e4905660778159024e1cf43a250a39f760252850c07d01ae02ea84fc6790cda0b9a84ec1f90379426e34c811d05760afc84cc1fb03750a8e13f82ef0545425e01f80729423286c4e2834114f126be508833d135d42561a3833b136d424e03e80aca1231554814482585062092847c0c7018a39d2846c07b0169422e06980c91aad36e60198037006a36e2844cc9d188e16f465a50878eb21c2a842c2d50261420e16a814d062942063cb8742935706440d149a9845e06ea1a5cbd3054230da19fc9ab06960cfc1a489a88d871cbc39d464b8c961b0a83fc77b054941f60f484ac86670dcc1a98332a0f70a341bb906f20e10cce19883330ce2185437150798e3a1cca83bc06d04f1025e067848b0f7e025a83ac0f902590b3e13f82cea0e7083c1ac832ea0e31abc1bb86e2a0df185419b506d8d3219f2835c28d06e20cba834c1a10d221692833c605064d41961a983aaa07b0c04142903c903f0d0c40f503586a240d2831c28f03a54186065809aa0b30ddc14686af20b21b8a4e4c6331391148e24c8522a0bf06dc15f505d823a40f222dc40b0c9a116a820c6e50dce19c4820505b8d2e16c2300c6010a41416630a833702e20cba82bc07d005d2d8635386a316c141561b9834f0dce18547b350538c663dd2828c14b0255413e0db85b2939318d44e446b18d62172a826c5910d4e207241dc64d1075412e205840915a541267d28184a08f187c11f477f829e04c2331c77f0cc541160fa81d6a087199433586e320831854197503f8d32047426b503d8d320aea81dc2870575403e1ac900ea07306dc81bc6390b7140c61b99030a06b083c1975033850e19f2818c20f205940be1078f669f5310447d4502d869e3d9a815c6ab0c9e1b82814c63b0156111a349c6931039409e7ec85a2a04b0f6c2755023832e06e2810c16306a6085280fc3b507cd3e9e08e82891f4e136a80ec64f0d56173c2e481f70be9406e1f3802d03a1406608c8182a02f07dc0e84061878a1e8c03050158e0e202a809c0850171404610185eea01f083c19a500d840617ca805c6650cde40262a984d6a00f13ac3e687dea00b021405f4f738c5e3dca7bacf750da9400e1a9832ea003009c05c4fff8d2a16c27fec55107a2127428a869509a53e7631b8f9c9ff7021405d432388120824191454b8a96127c2964ff98c6e1a541e885b09fd3036c05e4fdb8ca63e5a7e3c49b0a7a10242904fa98a8e14b24f0c65313c13e7e30986e0838307e40e04f9189323e2e20585209f0709bc13680729eff00ac095426b8e161de413544a989fe13f4254812a9ef3159c252852c9ee70f0c2d14f3784160c9a794c2010be5283e32986e08f731ee43e684ea907f036405e483b840e1fda238c61308e120c61da83ea905b0c443fd482b8afa1b82401c409100520a60188fda86471b1c1914809880e2022217c6c5085d20963608f36810f012c0434419803610622fec5911efd13767f484dc8bf317e42fe48238d4a3ea2410c6c91f3d11a6028846886970d2c507481f8d8e3ca240cc0451f8d205e3228f82902301347b9480d8c763e42402c3691ef1200e3628f8a8feb03747a145a38b1e168a083c033020d16fe2c885be835300d40d441a5806a06920d3c035034d068e01a81a2878f00dc1e343c5806e0f121e4c0370791025e0188096813300c404c40938062024a04ac0310129026e018809a825301140944127808a049a092c045024902ce02180b2816f010c05b41c9808e07220e5c0470395071e02381c6821b00cc08641ab806a06aa0e6c0470399042e019810a821300cc08443e380920f8a1f2c04907c90f8602483e08b8316442e0476790621d9a3f8c8310fe91c4e41d8712802b204400a479f90221e7a3b0c8110ec11d5e40887568e3b204438e477790221dda394c8110e511f0e40887c28f5320443d4479d904a200a3ccc8250f391d7e412875e8e7b209439e4731904a1cc23bfc7990efd1f463f887d08f931fc43e447f7902e20323bdc8290ef51f1e41487c68fdf20a43fb47978f2e1fba3f4c7970fd11e8e3cb87a28f8b1e5c3e247ad8f2e1eb23f6c7ed10091de63f687788ec71fb43b147598fda1d62407c7ed107d1f9e41687e68f3720b43cd470190561c023f5c82b0fd51d6e415875a8cc7208c331480b9042198a38ac81f0cc51c4e40c86628c0f203c303470d9016181a030c71500c11c2e38980608e0b1c3403047038e16018200ac70300291b6e382801486431b1c19043278d8e0c9a192c6c706491b5636086d48d871b0c36d45278d8a149a290c6c50a41148e36285228a4b1b1429245a58b1e169222ec05108b93fb60258fec9f8b01347e24f9b8c763e6a7cbc6c91f2d3fde0f881d08f1300ec3c44f7180a23dc2282c04d0a093d9e3668f669ebb07c47ae4f3b83ea3cea0e9c04f03a5075602781d483b3013c0ec43eb80a20faa1f7c05107dd0fa602883e887cf01441f343ed80a20fb2372c6c90dc91b8e36486e28dcf1b2437346e18d921b82374c6c90dd1) (ReplayFast.packedGroup 6 0x30c04a51e58c6e16ca8f1c191038d478601b83f90959466e03d919aa3bb00c4069813923b9477e7b480948a271af428951dd808a3efa8edc5bd03994766274914aa3af01e48e242438c7217d211cc2390c1e090a8eac74307c9474e25c90ae8f3f1e7c28651d182aa0c4a88fd11f030d473e3a3818ca39b06e489181bca397055428d50d9a1b20612287c50f215a1f528e4c72f2375471e1da83d2a38b033c2138094a38701e404a50af827e46e22afc1390abe049a590c137215e2c828e0c6af0dc546fe03b91bd818602d28ddc749031946e60739184a36f03c409651af9f761e6c8d751b5893e14ba8d9c6530dcd46c637c8948a35f10ac1e2800f0129007602490c88033006400e8072a35b065c14b4017802e006c03951ab87e6113c24350b79f7642da86fd0df021946a6009800b08561e8c04a51a7885602523aac0452091170e1db83d4887b206c3fd85c2834b10f426283d280bf017c10e90b5034a1d543ab871b0e66024c0058108a1670ed441883e70ca2172a041c13f2165020604080830c4146962799198a34700cc0c687490e961cbc8d0c70f000a04228cfc6d30a85467612680b2a23707c488d519b88a202d286ac03321a90f8e1d985bd07c546660a790749fb7127428345798af23f6a8cbc0e90972432a8cac4e5024d464e074829f020d171603885c50be546460a784f302591c2e02383f70b7a1c2c3b181caa31f00b41eb4fed806a04f4022840320f93d2609c80ef0abe049227cc1091e92143207ec4f901fa04b2235c46b1fd93f1607c8fc4a31b07740c881a6a31711b47fd518980da146a8c3c0d1209146160c38f6b0211460e03d80b2a30313945f74f539ea6074a8bfd17f18a60e6c635517f87220e54627517d810a3e3a8bac61922e945ee026804f213d45e607c812aa2cb45946148c6b05422f128bbc0c5175945d61208b37047d45ce32c8c18a2e32eec0a18c1a9633175c58c4a238b7a288a8b1c1371643039c0924ab98bae2ae2578c59922c62c841e18af122df174c57751638bba175457683c3163d28e62cb8599146e28ec2eb8a38a2c3458464c83f919593f768b18fdd186d26ae15089aaa2db051c09f8bcea2d7035c8b4c07d0171459e01e803904812cee0658b3980f2024a59bc5970b3a4272523c5970b322cec59c8b369483291c5205165a2ca2f1c14d8bbca2cb0a7414f8c2aa2c707a40f18c24a2c310041fe8c909f7306447dc515f8196034c5c650b78e5e42da13cc0d904f10ace1598bfaa2bb011c0218ba0a2b701f405d42678cb2099a8acd15718ce077c625515783da078c61c51558e7e049a8a9c0e91f990c963fb879306490c5e037806d062d45461238bb49643165c2cc8b25163b2c742e98b209fa3049c7e8850c9433174c5614a17818612b250aca1714320f0c50a4f699ed2061a86cd0d90e8d44ae2cb859920212fee2cb859d22552fce5fd8bf3053e2ee28a7c46307d145362d08c14a29704e4093514982aa0c5a8a3c049008a2f928a2c66d0cee16642cd85030a0211841f45143a2861adc35c8c74a28731e435d8cb4a283165c2ce81fd037944fe60a84b7183544f623290a0a277165c2cd84c507ad44e62cc859b09e20faa133c24704cd44de7dd8092886b10d41ea513585922f5a0b0c03b02c144ce61b8bd3053e31e2898cc790736319a897ccad0cb6319a896c15500e607fc0fd823ca25707ec0de5129981e301c14f8bba99433284607839d181932861cf83a1189d2fb66508cb309ca2fb2893c1f303a50586079807f1f1d05760b0815d005d413e34b904e8e231c4428651258582446c891c6390b6144861da83d68f3f1e7c3ec511f8e921cbc083511d83ea07523c4c14b0f11446e0c981b884270a4c109832ea02f173c80b85c8a23316e40fe85b0a22f18dc1e685b8a22b18ec120454f81c20eb210ac1630a9e0852889c4110a8e14c2888c49b0a4d443e26c843d09ad41b624e906ca0a73f1c29e90528547068415148238b22208a886c65508ad442e1b986e2870739d474783831d05428e106821121453cae34a8f2aa213159c7d45107851603d415f510581c209c2146c28d065d440e2b7902aa2031fdc38a46638ae240aa151c2a304fe198a87fcfd90fc143f62b586e0a1f71eec22b50f98d921abc87bc2850cf943d610483208827123420950f38ce20ae2878c2b509a943be1458111057543b624f854d207d43ae1e884daa09f18e482750e9849a071a873c29f0345112e07e80fb0cf9110e225860d08853f5e0698fd7090d439614982130669438e08390e185f2437e3c58734a1970fc41d9810921960f120e4c5bd03914376012802d07aa02b434a81b121b718e42d94fbd81a63ef286cc7390249435e2d3843707a9435685687048f5b0e640c647438f5a1d0a3bcc3b3078911de082829f096e136415e8a2688e311c423b42678e161de413347a3878a1e8c390507780e241da869c1250022071a2a5c4110a954346332866f09ad433e3048613088d43367dd8098a1971e8c39b4b398ba62ce2391c07b0e4543261fb870ea18f1abc37242e9886210ec31042e185d219c417050c5840617d217dc19100aa015c3b1878b0eb2072c17d85d5034d430e26084cb0cf942fe09b80e7021242fc05a50c18ffe1c52849c0d7212542fe3988726a17b03fc33e50bb81ce042285cc1970379))) (q (q (ReplayFast.packedGroup 6 0x1f6e03682748bd741fc41942cd8bd601ca153c5d50c620a9a0c5c1c50f221e0c1664015802a062a300c833105e20743ed860083171d340c4c18900aa062a958c44b026531b61d48c6c9f8707142e0477d8c4a095c83487698ed23f0a153c1a120d21df415352af9e6a1fca956c28506020b8a955c353051949f6205927ca4e3164493852a986ba0c041d552a582fe060c03f8164864b16441924f5d8cce165c7ae82b8a307031c8c15081832e19f27cfc613254914c684085628a5f14bc298866f1f3d4a9e29681710a694a9625285750a6947ce8f9861325394a2e01e803b057d085e10b86209f27164432481c51f2513fe363878f251502de2b080b6894f140427f84a707d14a8e0458164a54315dc507529f86ae0a3294ec5751f2d4a2e945881a9ea30d84143820f1ea220340d78fb493bb275c2ea89dca4cb4994224529b8c9e1722933c49924cd4a6635684fca43f126490f44bd892e12f294bc411088d4a560a68f24a5270f5c22452918c2e19f2947d2030cf94a3634586c1092e445a945c6030cc20c82944c12103860baa943c55b1fc90f1e2d083c6a50b00e401d817c8a4714ec291528388021c3a940c55b1f2149fe3af81caa4fb19343fb527b809e01442e747618c3e08f20e3c1c70ec21cfa412c6a31049149624c8524a4f3071440b47bf8f7e121a2e0c6410bae1a7c2e052778c7216d21dbc64f0d560eda599c0b51666061a93ac1391fad477e03c80cb23bd447e074813f223d49ce7b58186a22f164488b4fe1805600b47f047c988fa47ea25dc4bb0f92202a938c647100d49be01683cd21e549b61c7839b1d19345e68b84251a2949ae03885f4a4cf499c92451178d4a20727c3c24f1f0e17021dbd039076e445c10691c7202d44562aa80ab22ce445236dc7590db549a62e8904e8b97193c35585ca897b142c25e52518ca64942933c6c70fbe1f9440e8faf0c060c9a924c53924913ef63878fbc876f445c1db516786c2045c92a45258816149288ac63b0c2a433c88a9167036a4892932c60d0c3e0902928c40d24a10ede2cb863920720edc9305263807a00e411c526187a640e2575c6290c4a2baa92fc48d081a111a92ec02b02c9496e0808164a0bf1a5c82f521f8b22487a92cc0dd0159495e0ff827096db03e48f64a0796da096450352558aaa02ac0c1502f86aa40ba929c06f00da0c52928c48d08e916c634b85b0a49f2db45ab85d516c549362ee8b66887f265449381c511f510ce219843f0c41492e2c886a7243f071490f52498932102429243b7876e1882923c6090c261102922c1ff06293cbe0c180dd1fdd16c631b85b11e5e16ca91dc3b707a5095612a923b13c50bde17b8a4d05de29ca921c153023d47c61a391f0a48307d40e9523f829e04b291ecd7508aa3bba12ac25d04aa2812506c5d716a90236046807f088d0bde17b82f5141948ee12c89a6a47344642f985b0a46f249c1b388faa46b18ac11252338c7208b479485b29e5f06cc79750f38b7244640dc478584160a0c0e28771859a093c3b887848b4b199487944ab8c5a1a242d241cf839e067220dc4ab083614b2918c02d0776489a917c287201d489624880729fcf07147f39224864b082c32486c706490a368388615051944262529108a13b18ec88a909d047d48962e9878ca1eb0a041a090f49633177458c443d8b2210f28d1c13f23451d5609c87548c37186c912479f87f61e7a287c1430a1d1c2e0f1870aa30b04fc8c250e38282438a7fac0511fe920263148808885f1024217511786c2445a90ac4032429483e061920e8abf03bc2af51db83c6476a8d7c0cb235d48b609c81869edb00cc7b652278c9e489a1e2c403078948460a09210a32705048c9519b8192466a1f1c3fd07c5465609e9194935707744d5522b827e04223a2c0c30e8907260f181c8a1cf079c873522988ca3fa28dbc14b236d45d630591749047191c41149a983f226a2847c0c9211d422e06a908aa10b053484249c98c4e272240cc1371031201636388048feb07fc3fa50398d2e40e27fbc1931fed3d7601e8f5ca44f1aac80b5225820202340b2428d86ee0a32901c28b24053ed62078fb502b60cd227cc14309f1445e34b81b7101a445c108820d005e0a2c08882be8d671acc2e74afb83fe2bea911c1f90371488610085f4a43f206c3c082cca3cb0f4c8f283d6a43b1a542db521b808a04f4387505b8372416c0dd521981b611947fd521783fe0e9c83b8314a42b07bc289c1490e1d0f160a48512801300dc3cc870f00120f12909c0d9202542d630a861f08f11c7e85a871ea4230a7c086520f88561d128c1c2472305483680e85eca4170e840c645ad8b5a07f42fa52098c12185411d405f80ba016402f5207807e037c21c8073004300841ea50bd81be42f2045c08d01161882902c0e1040209d2901c289005d480610e871ea3ff038413a503381c2124a216c633081214f4216479f8f3e0f12302c6cd206517fe30285ff0f761ffc22b86550b7d3d468078f5123fb057c0ad8f8ea3f7101c21651f98b36166433b866d07d213f28fbc64504a147d62cd859707ad47ce25285750a593d961808f64a3e3068475651ef87be17542fe4b2181ce2c8285dc137217547b60a682d5025542f621c80ac8203040485e51eb8852479e03b91e6a3d317b4795c6371e55476e12691daa3cf) (ReplayFast.packedGroup 6 0x20b43c64909838a2b1a456c357023a1a6481d48ab8aa640fa430c49b0ab63e2a42ecf2b07a243c2412c3bf020a136a405cfcb16751f1e2ad90528e2b4bc4568468f9ed604320dbc361023a40e40db905f079e428a317c0e721a9102620487f68bf7271c0d08a1c8bef19e47ae43c787fa0f1a2bac63724dd13fe3478f72897b189c57541cf851e073a252c63120d111de1768476876f19ac7d341b78c720d8408e9039036e090482f83cf013e480a18fc7f91f823f0a0c5c28303161fe2166c1550629048e1058f7b0ff1005616684b1097a00542b5854923e613fa00ac0150dee0b3434282830a42255c31988f706d2082c4178343068a237c10c831f0d461a1416680150dee129425e89570a421b2425882830d8e0b0c2ba826d0bee22b44558b311462125c0918b3f076e27fa2fbc4bd002a1bdc16684b10d460a0c36382c30932048c487898924c240e4827802d238e489c2f94575859a005437b89570a422604252835f002a0ec493186f70d460a0c36382c30932048c42a890f13120c2418592ce863f00543518685059a1bdc25e89570c66148414186c70d5a15e42b78f970dca40ac31f836513021264825926713221644880831f1049148629d853f15c112f690f8014894b180c00ac9f3002a0b3425884a5097a15242b584ffa5ca161c118866f00da283c24944bd802a2612252c985094a15d494e84bb8a9210be309852c82471a142c784bb078618bc813401593e627bc1c084990a3a0b3434286a305061b1c4ad899910ba218429c84090c524bcc4bd850b0e2a15642b8852112ca1f843ef847d0c861eec3e6881d085e11642768077024600542be857f19490c9e24c853b0c021b542fb85fb103a1f7c79342cd864e1bdc96d82cd050612f44c0856b221240ac4bb899111ee4a341b48791103d12f619386f7059a0d0c34284990a764b7c4124327897a4b6c193898512f615ac24b87c6897b27bc24c851d25b61b2416682f30d0a1a8c14186c706320b0c97c897b0a1626643e3857112ca102c32184bd11f616643278fb306d2082c40588e3068218ac12b910109fe31a490b8c50901715541af80ab0c7649540c080f325451f1e96d87158d0a40ac25e45298d564a6a293c35f13d113fe27f8c6d104e1afc32b8c4d07463152208c36911f90c9e8848984859b0b3497d8913059b0c9c208853709620b3429d86f7156a149c8b3856b1301149e8848980859b0c9c208835d0a6e1a1425886a3063227cc97c897b22ce142c2ac85710ad614a44c2849706ba0a0c363831910c6259420587c7103a202c38a87df0fa2149c275815707be06044ca80ab0142238c1668209131a23ec318927c8f8f218c364858f0b2216344c689950c6e193c35587c70142022c0c047c78d2e496c16644bd8d460a0c36392dc882314dc18c82c313de1be429d92ef128a10442b592eb0a590b360c0817f014e045c08882cc864f12f437b8327121d12f648983279212137c258855525b60c9c301835d22ce15c42b586f713021bdc2aa84970d0a1a8c14186c712c24a1c3ef87c7103a12f46418105068a495446f46038dee46c2193d2db0aaa242426f84b113de0e048b385710ad6261424b86850d460a0c363896525021f7c3f287c7222e20747d784bd132a180c60e8fb31eda0d941934b49956e1bf45a449ef93321bf44a6490993de242497b92fb8dee243a97bd2f725f3442497952f7a5a2293a4f7c9ef12f64bd637b897695631be437b8ab0967b2acc37e8b3c93df1a1488489ef25b61ab42b786e10dca0d9497986f725ea12644c052f586ba20941a28855222a237a979c56f20561a1435182830d8e261424c92dca5b727cc90fc6f7156b4b444cd49f3a5a226824f7d1090d0a1a8c14186c725de1ab42b786e520560d9490f82f50d7227cc37b8ab515824b6c4f749f385061b1c55b89f3158a4b6e24c92b4a43f1a1435182830d8e4b6c37c86f7156a2b0490f89eea5b71a1435182830d8e266437e8ab713e62b1424c92daa5df4b4497786f925e31bdc56552efa5a24bb656886fd16dd3ea62b58fa8a5d719bc974c3790dc9459e1ae858704624aec248807122ce09d41d852e7891a161a972c56b0a923ea429685870462105c93452e383320762970c1f907614096355902b2536156481252df86d223da934c06d092527fe14186c713fe2d0459f89d3146249a495a4f638d921ab433e85071ec6053c225812aa5bb26644ca88fb25b7175c95a47f985061fe2361c0e70d854b661058320a0cf1e3c3ee9066a2471a5489152d78e6242ea4e6c629139916c62a98f30859b0b342d84fd1827a3f4236dc0350db6463296ac3d509b5419e8338526a5a7184c22452d18dd61c22967c073062602940db8238a59b047495252c58aa64b12965c3bf09b54b262a9849d0a2a40fa963cf7109b14b1628a8584a5871bc459352c18bae208a636c3a518d9409e38a86b7204d4af695f83b0a57708c40aa85848acf159c2a492bd257529263788a48a57f01bc03683128e131bc44cc42318a361612113c22704621882112c70904494af60708586a57744242b385490ae64ae62498586a56f3dbc1d852b58b2243043c652b38ffe1e3225dc58f078612ea83fc3db08ad0b3e17982ce9f3f3e7c94e4fad841620ba419c283064d00562c98595002a3072417c3211f5a1b5225ec6850979)) (q (ReplayFast.packedGroup 6 0xd2c7d18fa796be06844f44fa3990e1864305823b0482232454c83a702c2323418d8c049f0319e43338fd4958b185c3058ac49ef728344cd4f7393361bdc4cf415d8b3a166c0ae4f6d81a21eba7b2cbc1096e315a7aec1a1186d3d4e0fb8f949ea303c40174a0d8b3228320aec15d1f55271e4fa8257138d3cc68988c2296bb05a408981731fe1283650685dd0ba62da2506c5970b3228345ae4c838c32182c2cc859d19050e3e8bf8c11181e0e3c6064f278b2e16741168eb983f206ea652cc2322e63032641cf53213d31b661a85a11929202e60a8b8917fe032c09f880a98ab002c9154c518b32165c2f64c4da286265a616c0f922f930760f983ae96e345446254b63853a0a7c75c477d840e1df25abcb4925da2dc25a4cb490df61bdc5674b49960a2b2a526ca4f0dee2932595c0cb111b04fc0c244bb8dd612ea445d2c3165517ae2f586d49113223444486f711152d1e32786ab24f52d160fa81d0968701340288506967b12342214b338dd6265a583c949160b1be44cb4b0180ee2cca57fc0f120a10cc6143833095fb26d433f4a698c9229a2571c1ff04e920be2b786e48d970a04346882e8cff1a9433f441d863a1b2c30b841d251d14d636592910a69062e353818a8d2712643494ac581421122560c35d1e612ac62cc85970be12a1e7d1818c95073ecc0e94a7d8b9e29b61dc83e694d30da43fc81c51fbe093a531c1fd037527de1e784da8d2f0684616467f8c8e3e02301c07f005d0c4632383df0b221c341888f850f6e443441144ed863a00f401d82bc869f0dd4863431d89da19fc332834f0c060c744f08b00863b180c1a7831d0cfe19949508697154e1bf458346978cca19fc9508603069e1a5c18e89f714fa0054531837514d917861ba8f64869f180c18e86970bc2142c24b867f069e19945348a83150e1564372837513dd2a0e558856b0dca40ac1ba8a8295632d243da8b4489db180c534831d09da27ba543c64723dd2a0e56286fd16c513b633f866513c21a5c2f08497063a1a84285834f06ea4ab47b287b50dca1b8c0e181210ab218fc27687cf0ffe2a0c8f7899495072c1c2e08b048c0729a433f866513c20c742f086a10d2e142c37c86f71506180c1ba8f650dca04842ac84ed0f961f7494389608c07180c18e4a838d2e178424b831d0a1619fc1a78665129227841ba87b50dca1b8c2ac856b0c7e2bf48f78b4094db15ac3724a698d2e0c7453486f90dee29b400a894913ee24d2536c31d14d21bdc4914a6994da249c4fb869715060c72497c5dd0baa2b022f0c5e10d2e19fc18e8ae3125e29a45438b3c925f2b8c2f086970cfe0c7448d8a87063a2b8c558491b925e005448d4ae38bc21a5c18e8ae30dee2bfc4918b25802a24d257fc67f063a2b8c2b786f70df241544a44ae38cfe0c742b78ae320aa27ba571c31d0d2e17844938a83802a24e253dc931002a2472534ca7b14d129be5378015152129ee00a8a828bc30c7453d86f914f619fc2f0837515c60c724ffc04713fd2b8e37b894894f719fc2f0837514db27bc18e45e18bc219fc18e86650dca15bc97a45e18cfe1994372856f12f50f061e085e10b451a6631d92648d2f1a5c18e869914a31bdc4b649f7950e19fa4e5c015068a26ca33fc31d13961bdc33f899a939719fc4d0498d888205e422248358c3e11023fbc5491ef11f8e06c87e28fdf1ae468a47b586ea3eca3d8c36d06de2942384c6eb129919fe18e867f0e111ebe0a2818d1f460be234bc69912e119fe375831c89df4a2427745258ba6264a18ec99d063a12ee3768996863b0c744cf866513c2258a18ec4bb133e19a418e8fa913050c764cb899d133e23e4205869912de14ec24c8643069e18b4360858f0cfe199437d894b0d2e1f8441a8f270a4a1b542ac86e5205641541ba8993126e24942e986a7063a4ad234bc7f71076082c4709031126d181e1ba92a88977267425d869912dd12ee303899f0d2e14fc25d8ae28d2f267c33289e10d2e181c1a7862d131a2bfc571864308fa101c1e191fb0f621ebc3f787b509fe17442e98b43205614a42ac907e931b12ec4cf46978c0e267c25d8b468c0f267c4cb853b09320d3c31686650c0e25641e186971006055c2ac86c10cfe199437d8a0f0dca40ac4a5896306ea264c19987c9124a24dc3d882832099181e31686c10b1e1f843838fd90f661bec216898d1542190c20589f70c0e081c10589cb206229ea4c6c9e115a91a5e92487e11fb21ecc216c3c309fe1954216434f8d2e262c1a786990d2e263437b8b1a926718ec499498f86ba0ec2499d1151ea10d3e1a7898d0d2e1bac4c7434f8d2e19941a78a6d0dc60dcc1ba893294db18541a78b250dbe40b44c68697255229b2592c6970cca0d3c4c690550dca0dd4536c6f714d90d3e592898d0d2e1bdc55d4331869e0cc2592c6f9131912ee33486650ad612ec87e4a8786e60d3c82149339266005448f4a6d950e00545364b1f8de22d5a4c6c69713192c7658d8b250baa2c7a58ccb1916392cc62eb85d316b515de1f5846e882f105c2bb852c95d7022c92d4ad1810a0592563c56d236d2a3e34a83d1088644649124a8b95162a3a546c49f0a8a14b2545ca8b0dee2a3250ec1f3033306640e849ff83ba3ee24f9c73d0ebe434a416c22d22350d1e01f804b01b22bea13dc0dd04f50a8e1a382a28f1b) (ReplayFast.packedGroup 6 0x752177c2ef181d0dee37b899a86b700ec2ce859b010a03cc017434b8b3216740fb81d485ef02cc17ac561239d0a9615289c685df44d460442a58b320dc42ce81d9054a0bbc1bd8c3f069631bc4fa82f513d10bbe30c867906b60dfc19a8f2709560bdc0e285990b2e2d5433c8619066a0d2c1ab900f148a277c17781a118510bde25586790c320dfc19a85990b3a0dc40ec834b18760d5c17b44ab854a0dc430c867906fe0d6c19a8f270b3216740ec8597157e24246128357201e17ea1bfc2a50b3216741b881d9095624241bf8c3e895716642ce837103b20d2c2558c3b187e0ca461e8391181112ae1b8859910f6071445e91fc86b70a941ad859906e227d41a58ca086b716642ce837103b230e41ad85990b3a0dc40ec834b073a30ea1adc715054b0d2c152835b06a60ec21adc2a506e21664255887b038a22f41ad83a513a112ae2cc859d06e207641a58c3b187e168c1d288c511862742152c2a50b3216741b881d9069612ac61d84ed152e168e35c9053189513b61b885990b3a07641a584ab1876223c54b86b905e6312c2768a1286b716642cb8b550c3219e42ce902d206a29144ef81bf0d2d0a967bd83710b321fc40e289e9002a272c152862d074a0d6c2d18b6a8c5b414c64645a3869616641a1868886b7414c64342a586960ec42cc83710fe227a400a89cb0b2e07145aa8f7b05060ce496c87930f223ebc7ec877b10720a944ef906906ba2912152c3390b32165c5aa86830cee199c1ad8b6b148a18b436a82f3054a168c29b88248fe33dec2cc859d06e207642cb85ed18951a26522811d1f0112ae54581c513d90d2e1b8834b02aa12ac0ff8313140a31447bd834b16ae12ac1d38c8d0cf2186419781ff06e222fc625866702aa4a2c3449051057e30dc64383710cf2165c2ce909b137208845ca817502ce32e460286d306362a62344c3710b3209bc43d8072895728146288f7b190e182c1a5850916ae0bb41b886190b2e166463389a7061226cc11d819f13c62d645b789970d1212ac3f8882714e22d8435f49e38c16186411d82b3047e0c240aa866d0cee165c333912f0b0616049038f5109b62d0c95d49b38b2e16740dd8c370436279c4f149a798a23dec6338a05190e0dc445f8c4b0c1618642cc8bfb186e08ec10d89df136607144d347858d4e19241b48784940b0dc445f8b5707460ea46288f7b1896319c6468245138f281450586f714110d2e5ab8371117e31442cc8f7b1896271c1a583a90746319c64689e9048a1bdc50549e996d229cc0e28a0893cf279c37b89e8869731443338f7b190e271c1a586770c32165c2cd855309a6135c81f8cb90566293436983d5186e20347d349c798a23dec1b888bf189616645b28a71038a28121a5c34b1ef6271c1a98b56938f31441b888bf18962d5c30c86790c161664643832f066a21ec1d38c67138e2fec95f8c370476404c10d8b71134d271e33c8667251627421a5cc511ef60d2c8fa8c98869731447bd8cb506960acc5e984b713632cbc59486f716590d2e6288f7b196a2d5c1b888bf0c32182c7ee8acb190e0d2c4d882411f461b4c81349b198a23dec1b888bf1fba2b2c6438c3716ae165c4e3830913612b2e6288f7b196a0fec01b8371117e312c0238b5707020ea46338f731845271e6288f7b186e0dc465a8c87069626e410d822118ce2e548ff904a937326e44f4425584aa271c565507fa0fe305a851c44d1ee1427e1fb83f5196910d62cb859b086941fe60485bd18453f061fe8403192528b65ae8788917f16642ce911c910f0fa4647487b910e22fc0e2887a8697321c33c8667057e0d2c5e984b714593d960ff910498bf44fc5dd4b23896e2f4a549ca71132e2a4c567c0151651149e2938c2294cf0e5c1cc8c0c8e2b1c5456749f5921227d252ecf6518bd274630c86791f81272e59181c514cd24264848a5c9373279c4dc89cb13a141a625292af21e9414e1008ab0a0a3165c2ce8eb8949f2e242148c90936326c47d38a4e936326c41a683451425412e0ba858aa04f05d465c4fdf970e31ec2138c7e9fab314c1d08c109f872df4606821d180d3eae1cc8faa80d707cc7ca406980d601a41384fc1a3fa0cd27dcc1e703d6309a7d5c39f18d53ea65ce8ba507222e9a7b9c147230d3d4601e86190c1608fc0da8c8381be01ca5afc43907a913d62cc859b09ea0faa506c4cd23e9231e2a883d48efb16642ce9127213d149e8a68c0686e3266c5068fa918a231e464182991ee62d5c33686790b2e0dc417182c1186e3e9c14d835f190d0dc67b9859716be320c5ab899b06e2282c54c88c706721df429348c79ee6231c7d48c5118f2320c14c917b0cda19e42cb859d0b36321c14e829b06822f4c61b89e9058245d4173809f1ea1320e2cb85990bda320a276c67909da18642cb860b0b3a199c1ae82b921de298c7c7809f047d320e6418f7316ae0d745274c839f5245ec7b98b570cf2199c4638a4f05760ae47d581b51f72320c137814b00e53ee67b98619118e3ea48bd866d0cf2182c2cc859d18ce08fc0e98a0b05ce2dc4078807d1f1d3eae3338fa90cf20ae47b9899b0b2e16744f481bb03f2319c12b8a0a9f533dcc5ab8301149e266c5ab8a0d0b32165c2f683011ee63ea41af8bfb186e165c7d34fa98b32165c5ab85ed133628341808bfb186e3dcc30c906b190e)))) (q (q (ReplayFast.packedGroup 6 0x3ae60a806918e2050408280eb01a2032c0628c5717122ea438a803902da012c90c8c2d22ca325c5f188870d8503ae0348c71073e03aa076c5970b32076c0f785ef193103ae0348c71028206340348c71028204145b9858d0b2e16643a5874d0f0e1ddc0448c2f0e2a315c0f580eb05320bfc35c8f5b193103ae0348c71020a1c5462b81eb028200cc2cb85990b3a166c8a081bf0582326410c8c41003a0994647824707d2118c5d440898e961e1c3a487530e5e050401981e7053e484408382ff05f2001400880ed01d61a8c342870f0346069c38986310fe60f02034c06918ae305409f808904e21d2c0ec869684e30e047e74269889a0f820ecc06918ae07b460a80d1027e0c6c019873d0e1e1fc418641cd83da0072044c1cd1f7602240348c57182a0344138826903b109c606f80db17122ea43448077012509a660a8c57074209a45c4816f02da325463d912b0da6326432b8ac884d30344344836e80d307640e6872f0b2e16740348b89007201fc4d4816d185e31ec1508c15027e041c07280e71f1e01345f140698e7607347dd8069175201dc0498219011203840ff9051185e08841388c7a80d31cec13481d9039a1cbc025846d010a30bc60a813f216e041c10c822101ca31ec7c783a900d109a6134873b81963052134c08901c207640e68fbb04d20dbe049807720262ea2134c29917f630bc1508c7b0752022410c8f6483b330545ff81d9171202240e68fbb027e2cec13482190d1231ec62b81ff01c209c61d4827083b32ffc074831b039a1cbc60a813f020e0a645fd8c2f06de07640f48697a25632621b7c0890b32166c02c912b19321fc41fb830d191e1cfc1f48729089a118c8468ba88637011c41c88bf188109a607481cd0e5e041c14c82a117f630ba0eccbff01d207343978c15027e041c14c8bfb185e0a8463d81d90fea315a0ecc033182a04fc06883a120910226019831b1882011c1b5836f18ae077c60a813f04d2091c5d4916b01120c6c620836f18ae077c02381d900662e24344880a81130dbc62b831b188200cc023836b03be305409f8c9103b209a41238ba90cb61c3c3e08089200909a6648865b03b21c3c3ba83a104d11a262cb859d0432087484c8c2e86df30541b78ba90d2e2e2403b81cd063631041b5804703b23eec019813f0d1230bc0ee8fbe8d2f07fc06e8f430b3a165c4d48c2f063631040e687530e5e31ec15089ab04321cec03f86968e77185c3059259088205bc34bcbff182a03a434b436f839a0dac397804b08da30bc60a813f06de00e403e8f8f01ca1cec63d82a1020d1cee30b860b046605e4220909286df00cc18d8c41039a1d4c1b5846d185e07740ec8047182a3eec5c4836f18f60ea42ea821910164184392ca4f0db305c464a45d581b2495a236c04b03fe07347dd85970b3a00f45fd81bb13520a6410c8b89216e2ce409b8bff185a2f8a1b7c221135507360e6831b83ea3e520e6c73b0066310402381cd17c604dc412830d0e0a0c6c1b5c5fb19210c6e0e68be30e76039c33686790ce61664333831b192645147fa9195191d0c6e0e68be30e7620644438581192d0c365f185990b3644ac64c83f7191e0fac26f881883b3165c2cc830c839b0734644831b03b2315a18dc31b01a2305218dcc4103be310402380330b2e166423688c2861b40448b041d9874e0daa0e6c14d0636310430c867906ca07340ec82451752315c06c85d50db20a941b7836d061a0ea41978914861b07fc1b29257061a40bc3d846d98cda184437145d5870249120e6cc410ee6073462b81df0baa324406a838b0cb609a22eacc41039a315c3088365063619b42cb85990dc60a9436c8c97117a1d74392859b216248a46478ba90392031c00685d4839b0d943368611039a1b8c15241cd86ca31043ae87490c3219e42cc859b0db2325c1b583a9182a31ec197813f104a223c89590b1039a3262447cc9101a61eb21b5c1ff029a0c6c18a41cd991e16f40e6836b151517ee0698c14863731043368611111e0b5464485fb063611b609f8c1486370b5464482c30eba00cc2cb859d11fa20944a78c990fe221ec4d98191185e00f45fd81fb03760ac48178c7b06362ea406380c312110c6e02685990b3630b45ff831b151616f4647846d09f60fba4d9d0e903962ea42de80bd08da323a4a7c8fd05aa32240a6804d05861d74101894f185e06448748ba9134f005c05c494f840600f40394909971226a462b482580ae07740ef8c2f18ae3c9c41248fd8b2e166447e81e3117923f606080470b2e1664461c7050fe222f68088c98911f0b0c39d916317c5221e26f85990b3613a41f58c8e90f7011c0f187049073011c0228c4105b22f8a412c74918f61eb460a46e98dd20bfa3f8cfc107ee1dee27a8c8e8e2b19e43338f2705762cda374d0530d72326234bc13f020d1a26828821901251a0e03b85990b3646f4316c44d08aa221a2fdcc970dd21b6415241d98b32167412681d88bab16642ce919d03b3076462045a3818a03445d144ed807628b2255c4bb163e2d6a208c5990b2e17b44cb8b6713ca2cc47ae437f8baa174c4cb43718cae265a1b3cbdf01e22f02152c2a506e20d9c208893a86cf0d9c15283650c3219e4801436791fa0dc41528367129d0dc61b8837e854b0dc4152837f94ea0dc453986f714e107562cc859d03e6) (q (ReplayFast.packedGroup 6 0x3dc402880af0c22185c33b8667183211d489c84fb18362f5c1ff84d1221e05841b58bf089a3108425886170c162df422391e709a21c6c96b8bba8ac71664270c48d1ee10e3e002838f09c114ce33b86672011144e09b862e89f30fd428944e18b2e166c60c82f907aa2df42108744896b0b6445f40f187ee1d7c02186770cce142490a84d7181e0acc60381e924362f5c0788aff23da0b0c16c8c1323b630221c7c005071e307c244c5970b36231c1eb446d996213945f543c1868a1b521c7c3db07e600141c78bf1078203245be807708521efc04a43c18a6e185c30880af08f611cc0648043007e165c2cd816701d62eec5eb813701ce0f0444e858b23ea0f542588519014e43540ed8072878305b43698c10871f165c2cd838f08420f521c7c3f30192121c3de856123350dbe25d82a486d703242cc8f71089a0dac24340078cee19b42818c9f000e32c21b5c7230f790d6e25d855c85f3165c2cd8b5e84e332dc64f84e917d5069e5f681a709c2138c5f241a7993a13a45f440eb809a03e40d340699846306c17c8c18800f32e45f586b709ca291a002cc1504e2325c0348bff01d62ea40028bc9018a05a40b38c7b1712001c03b8683069742940494271800a2f240348bff02ce0d2a034c0eb175201a4308861704e2160489c8c151922323c23980c507e6466c228872b0ac21f143a3848903121bec37e8b0884e309c433b861702ae14cc0758ba9192a19b430885990b36325c28f8c150dc20a9431680c50c22185c846872b0ac21e5c3a385630312137c377801108f215721a5cb8901d62ea40348271192a160489c8c91149e323c087c4510e8903ae1388c95000a2f24025835b17fe043c0758be3182a04e41a58b89149e477a1a5c10f009600145e4835b0c1609c430b84410cee14cc64a803b0b3a166c03e802f02260c32075c10f1922012c0028bc900d209c464a803b01e203ac7c78c9700ea01f45c48a4f019e025439087c523561dea087c2710cee185c025800517920d6c2998bff00d2325433686110b021b8464b82a50a3e2614375898280d300145e4803b0b3a166c6498c15028e0d2c5ff836f02e631ec1c78be301de01a41b5812701a2031439c8c5717521d1c025807d031200bc1c08391021e04447928c70871f0d2c0028bc906de09c433b86170a66199c2698c95007601340788f8f01420c321b7c34b04e2199c33b84d30c2e182c2248533061a32521b5c34b17fe305464980690abd0d2e6498c15028e00145e4808902d2059c5d48c7b17120314003807701263eec3a487ac863713942af430d861a0c6c4b8853d12d10c6e29c853f13090c364ad89550a76254a034c4df09ca01a217cc6b70caa265a138c005179205ac0bb817517fe31ec60a8b89000e2cec7dd874907320622133c66d0cee0134028850284cb012c82b41a38736461a094c99312f20f7c4b140ed81e23e3a075c0f123210226025835a80d3323c008c5990b360faa003c2190442087c617905118ad0016002806918e204140f581e718ae1c54617400581d601a46388141000a2f8c073801117120224083836b000d02260348c710b2e167414c829f053a30bc63d8237037d00460028be301ce01140758c9100d231c40a081050066165c2ce80cf000e041c14c829f185e1c548a081bf18ae32648b082190cb20e74135400781ce0114648806918e2050401985990b361cb43998739095a45841f98c8f07d6137c09482c305920d2c620400581d632440348c71028200cc02680ed000e1ccc2fd80051752010c3828fbb0ea60224617829f2326041c5ff80e50022068c0d38b8923ce088452786d918f5069e2ce859b0072180a044c0eb192217ec01980ed00d231c40a080051752010c3828fbb000e1ccc02681050cf216742cd8667007a022414c82bb020e0394074802f17fe01fc5c4872523cd022603481050e2a315c0218c71028200cc2cb859d058245040df8c4119320864133400581d632442fd80070e6603b4026806918e2050401985970b3a022462b8005185e00f46168bff01d2041c14c829d058245040df8c7b1882326410c823710f62e247dd81d8800b001c399808918ae03ac64885fb01da01340348c71028200cc14f9193020e2ffc0028011185a1c1401c8753171208740d1408980d231c40828715185e464c9098bfe800f03ac1b5803301d63244076806918e205042568049191e001c00280030eae1c743e181050b32166c1f483eb09ea113426f8c9309f2122425a8c950112069c8738093185e2e2438a8179071d069e1c080431752011c620821904ba1f8c62b4089808e3104002806918e205045b9858d0b2e069c1608c2f0112063460a41a7820a19e42cc866705320af487182c31e7d03b61ff83f30ef6324a075c069020a19e433380ed057a1c5462b8c71073a30540758bff01d201a463880ed0532041433c8667057a0504083872f0e921c547e78c5681db03ac5ff80e900d231c40a081a7020e1cbc3a48c1501da315c1cd8fce81db30540348c71073e01a40758bff01d231c40a081a7020e1cd43c580ed0dd1076603c80cd0125069e0758bff00d231c40768141020a00cc33686770cf219cc2cb85990b3a166c333829f053a30bc63d803d0e2a45047f581bf058208dc62b8c99043231045c480cd008e2ce438d870f003a1fc4647914f1fe5) (ReplayFast.packedGroup 6 0x1cbc3a482f90d06034c31781888d07001402d91f5096217a4034813f0b3a165c4d48a0d22ca043439787491f560632317cc73072231fa2f4c00500b628342ce8597135213e406e82f900d200fc5e68bc701a617a4026814f09ea2bec0398bcb178a076c02483f3028a0e4482445e980d2001402d8a0d05f22f340698bc70b3a165c4d48bbd176e17a43be9165178a07540f38391177e0b243d745e980d204e4002805b141a0be45e680dd1eae108401f834715f601445e583f30bd117ee2cb859d22b226a47ee44fd8d0a12d48a3448981d2435202dc05b09120012276c1ed03ca07ac61b82b318f10bf61cd818c85c7165c2cc85dd0bae22c2076c04d01d90b663a48ca10319016e628805a81330e6c824405b80d2001433686770b32199c2c582f923ea135c04c84ed00b6032c27e8b7480b7001401f858b05f219dc33391f509ae0464089809902560b0c276859b0b3a013401780750b2e0f5421080690b320b8c02d81470d062ebc5c782b305b2157404a8c33188e422438d819124fd0b8e002803f0b160be433b866723ea135c08c8113013204ac276859b0b3a013401780750b2e0f54210903f09620bf41718089176a2ebc5ba91b70806025426f85fb0a190b8e2cd8005007e01342cb83d5084219dc33391f509ae0be403485991fe2036c2ae80730db2076c2cb82e3058218bc7df80491802477c5c542e38cda19e417182b30c5e1a147df42fd800a47d408981190256013400291f502260be401f866d0cee166416182d505be0bf47f884fd8aba46dc91484fc85fb02240b48bb5175e2dd45d28fa922ba100c01886bd05f913b6002858b23ea19dc33384d70226166c2ce803f0132013401780750b2e0f542108119207e12c417c80690c16166405784ed1fe245d48bc81bf236e137c30186970db2497c7b846978c5e0314021869723ce1c6c38b870f0ac2051c3418b6d05b2322c8ce8c468d2f18bc5ca8b8f16fe051c3744099800a162c8fa86770cce135c81f85970b360f5417c803f0c32167404c80af0d2e06fc7f58b5d21391a5e03480c50b3200148a288310db21b0c8a391f509620be43178697172a2e3c5bc8b8b16fe1394374c1e90e211a5e00282f90c5e01a406285970b360f5421091e70e36180c38740998b3200142c59145106247d433b866709ae044c08c903f09620be403485970b3a026404481690d2e45d40df409980d2001417c91f5096219dc33384d70b32451441886d9013200fc2cb86e90d2e3fac7f846e980d2032c0188599000a45144189147007e012c06d807303b61ba204ccb75171e2de45c5808909ca02645bd46eb81a2032c5c146e98d863efa36cd09f193a100c65146c3828e04e45f446978c5e451c5da8baf173e2dd45cc8bab0806051c0f480cb0d13139438846858092011c621446d88da327a341c1470c63051463a462f806a00c45bf460383b63e547ee45ef81a645da2f4cb9717962f3427dc4511fad13e60198035177910d665a9181194510462cb841116b50f165f783f717c90dc62cc8a3909f60dfc2ee8a3e81e30b1c590409981de3f42034c0f1000a19dc2cb859b0cce2e740258069086a0be406d91f507aa2df4258842109f2308c04c85ef04320dc460d84d701120acc5f88c0f00f217a41e245fb8e3a1f621b8c5ef184600fc30c860b141a44b460787150d720dc460645ef9846165c2ce81bb20a207ec6068c0f0343195c2f7409980d213e461182f9086a19e43338c070342283404c8fc3068e303c89482bd0d7213ea04cca0d1776165c2cd83d5084247d42588b7d007e17ec399871d0eae026c04c80cd001a30348738347181d17ee5dd804b21762f5c616817c834301a427c8c230b2e166c1ea842123ea12c417c8b7d086a036c025803f0cee16643338c1b09ae1adc0448bf1091a01e47b88997207e046432b84fb00e630340f981ff20fe303c5a883c5034217a686687d489f30be45be80310b2e166c1ea842123ea12c421a8c1f01b6012c33b85990cce414c60680cd0bd217ec60d84d701122fc459c871b0e421fa48cf85411822147c61084651ee2305c0248603180e079427c8c0f0c5b080c7af4603856a45022fdc2f920a617a45be8c0d019a165c2cd83d5084247d42588a0d22562eec607814101361c6c398810d0532450489445e98b2e167410c8a631f8501a66288c19009600fc30b860b0b3a166c61180690caa283489d91f517763d5c22384b101ae01f401780e50bd230341a38c0f0bdf1ae44cb45e98842306461184010c2e165c2cc80d503da122c3e087310f3a042c08490bb026a05045eb8073181e13d40fa81fb20fe301c5a785e9034242444ee458d8caa44ba2aec4631ee113ee2cc8a4114710e3e2cb8599095612ec2ae8cb319761adc1bf8b6681e30014078838e89a332b42288ca287ff0b2459040f18b3211347b88c1708a2115460c8c210b2e166c1ea842105f22df48f3871b0e6247d425884350cee199c0788bbb09ae05f485d91a517ad03c617c8b7d018600c48fa8435007e165c2ce8a0d023a306c1fa80f117ae486c0ed81bd180e2ac40f48c2281e3047408981190ebe2df40618031015e165c2ce804d16ba3fc48ba9179037e03c41618c071846414c7a98c0d1812079412391e2871f00142cb85990b360e3c60b8f7107aa12342cb859b07aa108489085991062))) (q (q (ReplayFast.packedGroup 6 0x25201fc05d000a016c89d8f570c2e182c223834718a200fc0e48cad18ce0dac0f58c78839300fc02e82fb039207bc0f68c4e85f700fc002859908020fdc17e8c9b0e96014417d8f70839300fc02e8347000a02648fa84b100d232848d1403f8c1631441a3800500b644ec7ab8617088e07241e2803f06d70dbc02483f306d50f1602e85990b3a076c0e9915886d701a404c813f000a47d425884890a2630140758bee807f07241e283f30092016c0aa860b00ba31441a3800522763d5c30b844700d2026409f842123ea12c401f80a71e9617ec244851306d62fe40758bde878b072402d81550c1601746288347000a44ec7ab8617088e01a404c813f084247d4258803f0b320dbc0538f4b22ae0dac28a883118b10dbe04c800500b647d42588069194613d4279436b8066100432c848b0f821cc48d041c980b60554305805d18a2001489d8f570c2e111c8fa803f0b32316c65681ed014e3d2c622804706d60fdc0e48c9a86d701a4002805b22760d1c3058f570c2e111c04c813f23ea12c42448513180603ac5f342fd868e01a404c813f00ba316c17e8c72868f017403480d301a2316a17dc7310c16001402d913b1eae185c2238069013204fc8fa84b1007e184489c847500fa3e3c07281088133001402d91f50b3202640e4c51510610266002805b141a3d5c210806900ba2f040688bcb01322f341f981c909161f143a88189000a016c506806900ba0e845e041c980ba001402d8a0d0cb62f0204cc06900ba001402d8a0d178203447ab84210b2e167417c8b7701322f4c8958bc5028a0e6c0c687491f76026c10c821d14c62ef204cc00500b628347ab8099178a12440e4409987ee0174002805b141a2f040f682f916ee00c4034804901a2051404c41c987ee0174002805b141a2f040f682f916ee01a489d804901a23d5c210803f02aa07245cb804b1f6e07ec5de821d105205f409c8c2d176d0726002805b141a055401f8f4b177e16f45bb805d17823d5c210859923ce091c38d88730ebe01cc0e481fb03222ef202ec00500b644ec5068f57007e185c305805d088e038482982fb17a60f145e5834703de078c5e28f4f177d0d1e03482fb000a016c5068347178a051402e8b77019600c4305913b1eae185c223905317a60384210801d0e36479c8e18b9720262ee21a3c06900ba001402d8a0d05f62ddc06580310c1644ec7ab8617088e414c5e980e1084200fc1a38afb172e0134020805123ce2edc5e5871b0272432217dc00500b6283402e905300d219e433382fb019603145ca8b75068e1c5415e8b8516fe0a7c1b842fb800a47d4258836b05f63d5c21087210fd2150c305800500b644ec7ab861700ba111c33686110b021b841b743c5800a016c305913b1eae185c02e8563088d0dae305800500b644ec7ab861700ba111c2cc84f9090e0dac2708b8a86d713e4243836b00d204fc002805b0c1644ec7ab861700ba111c829842123ea12c401f81dd23ce025403a80030016435485783c5009a13d47c780f918010f162cc83c50aba2e6227cc0051eae0174829842123ea12c4034803f172a07748f38c05176a012c61684f3a15e2fba243c04900d204fc019860b000a016c89d8f570c2e017422380e1084247d4258803f07ee0dac289870521aa1cbc005810d012a0a645bc8b37009a2dfc57d921117090dae305800500b644ec7ab861700ba111c070803f03de078c1b58b851e9e2e021b5c0051eae414c210806920c20864828806b1fb90bee002805b227628347ab805d20a610848fa84b100d22f445c88cb905f604fc0658c9f00920fdc1b5809520c2002c10c806b21aa41447ee436b800a016c89d8a0d00ba01a45c880cb17a204fc7b442fb800a016c89d805d1722182c7ab8617088e10842cc8f710aba11343a28bb083bb032c0419079238501762f4816d01ba16742cb89a9000a0be402d913b141a3d5c21091f5096201a401f86770cf2017406985ef19522f346188c03009601f4035834701063e3c6228c730e6a1cdc081829f0fd2053c2a080730a3e08046558cad09e60bec161813080bb17a40b6800505f2016c5068f57084201a427d8bcd177207745cb84f90e5615843e28747030e0174243836b08a22f2a27cc00500b628342cc919b211a428c5e541dd8b3a165c4d4800500b6283427d8bbd05f22f342f4816d09f201a401f86770cf2012c03e806b068e3e3c5df8bc50206011c0ee814509ea2f2c1f98fbc89f700148fa84b100d200fc27d804b00fa3e3c072918489f717a40b680dd0b3a165c4d4800505f2016c8fa84b100d200fc27d8afb0dd218bc36c8bd50b3a165c4d4800500b6283406e803f15f617a40b68bf305f2300c33c8667057a184430b8599029e13d40398473040207cc5fa8c01180a114451146d981d24612317c069027e001402d91f509622e945cd8bad173e2e640f384f5175601241f9848889f701a409f800523ea12c402680510db242bc0028f57084201a45f28b9907e613ea2f4c0dd0b3a165c4d4800505f2016c5068069007e184430b86790cce0afc2f4862f068e2bec2f7804d00a211cc36c86e917ca2e645ec8be108a20a8443e46e980d200148fa84b1215d1b6603485ef000a47d425890af17cd1a5e1f984ac8d070fdc256462f800a016c8fa84b10bd201a409f859d0b2e26a45069165021a) (ReplayFast.packedGroup 6 0x26201cc03d0076030401c8c19019245a45ce4039807600f401c859d0b2e01a44d4816717e205cc6088175183e00141df90530a4e02245ce807b00aa1b4c2cb85990b3a2d4c893907e80ab00ec02a80110132118426f8159184102262ce8597135200141df90530a4e19e40b3861902e60cd4608859900d600fc092907f02222a2c51b834316a501a601e8039007605cc0ba8c0d018e2e7401f811100d20acc8a08c0f0342308a034c60b000a0efc30c823b2126104c8504039807a00ec02a8059000a0efc33b8667007205b40b78bbb183e136c07384b902121cb43d28069181a031c06a8b9d1832049490c8c17184242841d984e904d101a601d8c11177600f400283bf0cf2165c2ce86671352301c15f8088807301a401e8039007601540608005077e19dc33c85970b3a040c01f8bbb173a039c0638c0d1352414c0b08c070a4e3024075817918220a8408390a9231903ae060803d0072058401d8bbb000a0efc33b85970cce307c26d84b911422c8457d82ee80d301a401d8055000a306c5dd8b9d096e039c064810918321cb48a280110e72465460b40898542289c829852680d300f406086770cf200fc8098102807f00e42ce859b04c900f601e80cd0186033c01d8005077e185c305859900d2022401f80110b0616045eb8c0d182e307c610905300d613a4215907f08922b62044cc190cda19dc2c08b9d024a141a034c66d0cee01a428185010ada0262034c03d019a00ec008806901d6306c0448bd681d700141df866d0c22185c3058449091a15fc2a38c0d0dc2414c1c782a48113033401d805500b200142cb8599181a305c829806b0766139483f83e515b22cd43d283c30fa61432034c03d007f033c01d8c18807b2df401dc059000a032c062803f00d2457c5ba905300d62e545c0812517160ecc2de803b16f200f45bd80ef01120f943a1914a811304945c584e909ca2e4c2c08b8e807b00140928b8b0766022490c8b77172613a48ea88188077032c034803f22be414c5ca80c516ea01ac5c08125171616f401e804b185a00ea01ec0050b2e166401e81c9115d00ee03480cb007e03145ba806b1702457c8298b95024a2e2c2de804b000a165c2cc81c70076052c7db81f901d507262d08b7e838f032c034803f018a2dd40358b8122be414c5ca8125171616f400285970b3205ec79380eb96fe16844c3406981d601a42f740eb8b3a00fc2cc9127018a01a40e38baf01d62eac002803f20a62ed42ce859713522e7c2d08599174216f45a890530d6e2ed20e3c0c500d203ac5d58005007e414c5da859d0b2e26a45cf85a1007203042cc81c7173205845d085bd11622bec3be8ba5059229aa0e3c1c7000a031403480eb17560ecc01f9053176a16742cb89a9173e168401c80c1009a053c57d8073174a07cc5d085bd03921e841e38421092507260c8805900ae1d8c3ac87ed0396463417985e6838f01a407586110c2e11e42c0803900d2167401f8597135203145cf80eb038e01342268bab000a414c5da85a100b203041df86770cf2199c5d781c9174207cc25a8073174a052c23b8b96839300141d985a107c61e9c3a9879b231a0f2414c84b1096e1e245cb41c7889a03145d580c5173200141d9803f20a62ed42d080590182165c2cc81c7175e451427283e1166a228c3d385bd0f362e841e481d503e612dc3be807302a22e5a0e3c0c5173200142d0803f00ae03042cb859902c22e841f185bd0f5622c43b18afb214e2e920b0c04f03aa2bec3be40eb800a00fc82980c500d22ed42ce859713522e7c2d080c100a2004404c846102c20304062803f00d200148298bb50b3a165c4d48b9f0b42004404c846101d60efc33b866709ea071c0ba84d8838f2ebc5da8005038e12dc0ba8b96838f165c2cc8b19163503ae5d98051000a0efc33b85970cce2ec42b9816101d613d45cd8baf09a6147c2598b0e82c300e433686770b2e2e642808afb0efa2e940ea8ba10592247a092c463013316642cd83e880d301f406080b880bb071c092403f81a2034c33b86790b461bac62d804b00fa00e47c7803f02420174630816f02ea040a02ec0d10b461bac0698c5b007e012c01c807d1f1e039402a800500ba12e45e0816117f201a4226846508c6318c62c851f09d214c409340698dd6168c060915a80bb1bac2d1804b0a6e00e403e8f8f000a0efc33b866700ba044c26d405d8a6e03442d186eb01a6316c01f8121000a0efc33686770c1642842b4841308ca118c4b4895318c63164283853d09d22c3201fc04b007201f47c78005077e19b433b86790cce0d9c5ef810501d644f45fc853518c600fc041872f0e92062402e84db18c2147c4b4405d82f2299c629403f809600e403e8f8f06ce041400283bf097229742c18c60800b01a404c813f006601740028f57084247d4258803f05f21bac0e482d905f61d243a5805b170607345c542fb80d2001401f82f900ba1bac04c813f030d0b6601f80050ac63d5a0e4c069000a00fc17c805d0dd6026409f81c905f60b64034800500ba1bac04c813f1eae10848fa84b10e5e016c0868b8505320a7c8a08b7e85f707240348005007e0be402e86eb013204fc7ab842123ea12c45ca8f3100b646ea0e4c069000a00fc17c805d0dd6026409f8f57084247d4258912b172a319c02d87492415016e7dd872f18aa)) (q (ReplayFast.packedGroup 6 0x47414c8d9b1b6203443d782c305af0b5c3bf903e838f047414c84b1038e3a1c6f08eff01a204fc1ca85b1a39204320e3c11d053212c49368909038e04ec0f585b1118e42ec164872f1cd21d247e745b183d6371c6d882c91ed9071e2d8811d129e071a4a9c6f71349253e14c926d129e0504258810d0e5e1d2482e82850cf605bc81f8fc51f9e38321dac0510769253e82e82850e2604746cd92c902650ed608e818302fe19ec08e831d02de01fc26d83b50ebd242608e905d050a2422499c65b1a5524267fb82b691fb196c6f848c78282438408648c39b62072c70648af915e1c6a222c60b0c2e111245fc22f24b1077e45f88c303da077c76548c3917e3b0c0f18ede917f07840f781eb1d8d22f60f181ef1cc922c673481e11d0d22be0f7928291430a6414f8d65045e488a02ec24700b90f8622a83e08e4f0e7c1d08dc8802704e409b8da480173f3425b800b00261c9a049c4550125227625c81ca87970f2c017488fa4f22a2a445c5ed1ee248e2443c0c51af921f61de802e90f7126c80388608f270374571422b8b2e18e431041a980961e4a049c0c307c1003600487330e3a1d5c0d581a900ae00340494195845606540dc44738c2e1844239487381ce452a26cc3e7203e128426c450f89ca039c287485f8a963cb4249485992460bcc4cb47db80e21f6a3e5c3df10361f2c7bb45ff8bfe0c42429c02510a512267128e3d1c72365c068804907e21222429c023052d20e602781f700e5003e0a2800e9067095c112482f832e06fa416c2091065209632286430c8227e240cc48f00e5202e0f78145150e0bfa110c221101316843ea47fd8ffa196c32b8e528ffb393432a8e4e8fe700dc01a803119fd1fc62e990688fdb13141ec47e3805600b414b47d986ee431a3eac9db13ae1bdc4ec47d38cfa134c1df80048f9343ec3f047c583760c2497047c386be05ea3dfc1fd04060af23ded27b11751ee63dc8aa90a7a2a6a3dcc53b0a7e2a723d8c21d16751eb606580ea8f5707fc0fd8238816702cc15c828903a11ea601880cd09591e7e0a3879e8f4716441ef88088e4f471421387a281670a1415c405d83be27cc39380b30016003402e42fb87020bec5ab464b86da192a3d3c0810159102636284088f4b0b2407546bd806200dc6928d150d7a348a3d0c0df0925107620d841c8f3b184c54647978d82126480a8fe48c8f15ac2a543e38d4a0f7c323855b0816126c3dc845681db0f8c076479387c63eda3bdc3e313a105761f1815c883b0f8c20e477787c62a3a3bac3e3126506de1f181b68ee70f8c797476987c648923b1c3e31f691d7e1f192028ebb0f8c57d475987c6408210ac3e304290ede1f183b68ea30f8c7f7474587c63fca3a1c3e31fe11cfe1f18f82881f0f8c207427787c609da39ec3e31f1d1b361f18f4a8d130f8c7a3402f87c600ba039c3e300e519a609e868885f319a417c8ef1084e3ba217cc42b05f119a66878d0d084a342226bc21f043634021aac6772596001216bc6770cde19d433492b0835f0f8c1aa89d1205e0a1c366831d023a06bc45682ef09ae19f40fd82d705991cee32781d28e630f8c7d843278d820c9a34bc0490d2d1a4e362869280b7032c02d40eb81de03aa1f2c28107c91cae065922c8e5312ec44546cb86861b2a392c03513fd1b6e02386da8a27012428940558d5a01520a5c2090295163623d858c878318d41e047238c2629f20c5c3690315002609b80088e431ab441745e18d5e178238bc31d2075181618e86048e270c7487746f5863a43e215cc31d05710afe18e82be85770c7415d469b863a1a6a36dc1910db50a9e34382a68c031b1430046ef8c823f9a375c6c524f9186e30b861a8dd32bc400244b5863a441a15ac6290f91068e15a882c801f07ac0d1400981ce041a001c42700121c6c04a8003001e12d234bc0d30d2d1b66213854287c304dc07384e907c245520d7c3e3245e0d5418e811d02be3ccc0d7827681470f8c1e884a304ee103c051844889ff200c87f84fe8c5f0b141c289ea857b0c7415e45ef828e061a0ecc21f03b117a6274855e8a270fdc28945e7818a1b621f0c7290f5202d400783e087930ecc1f883c88b7f00c406187028b4713342b9c1530a3515b603785f28ac71a8432183df0bae16fc2aec7fd08ad151e170906305c9150e06591c28a830fe42008f148a6b00cc0188cce8a63021420c42498492091c76842459ae635b41228d80844718ac10382570445144e01a907c8a070c7414582be8a030f8c912902889f70f8c0268fd289f30b1c8b144f3863a0e9c15b82bb03f2065c0dd4225841208943fc44e187c63cbc1d644b5806e109c1fc8060894b182430a8240890f15c41f344779ac6091c73443e58d1a0f92232c343103e0d9c3c9865725650f961a18fac87c7214c42f86f710b10f1e1af8182878b194c2b886e686df0a7c72b436b8d5e0dd43714367841629a21a3ce8707423b7a17ec1c50cfd0bee37981c885f310a477342ef863a3cca16cc35320d509a629d868b0c663dd4401426588aa1d120e6c3530759072e022851283931bd44cb41c78aa6060a0d0ce59054239fa0b0c6650cde136a0acc5810885052e25283410ed104260188043142d03ae09c90d88133154c2c3817d250a320a044c6af13c101a635392b480ab0dd44174039807600e45eb403d88c2) (ReplayFast.packedGroup 6 0xf3c0e342db8aa604740008467063a136c2d682bf06ba0d8412a41c78ce20b6c03181c685b7425c00b927b241202b2040c11d060a19ec15e80010f7e0b6c2fa81b30b5217cc82e836106ba12fc33b86750f5e09dc2f4817d0b9202022f4c08b0b93193c12a44e38102022c0be44899f661b8c2f686092471119e18e87bf1e8217ca182c30506ba0d844d286f70df6270c12b89f0872f018c3af434b85f62d5c25d86f115990c6e0a69092860b000408e82b7023a0c742a982f58b5a136a16dc001023a154c81f84d50cf616b415e42638b4e18f2130c14121be0bfa12fc063013a43140d98276818f031c6ae42598396381c6fe813f0911071e04e875e8357047481f84d50cf616b415f414d851619ec05083b6828717cc5a38072816f18f43d340018002047425886571e8a0a6439a88fc816b37c43478d2a80bf07ec15f405999ca38543d88dfc80af0fd4694405380863522006c21d1011000600681c7072e0ac41b0835d023a0a6425885532592123c246800102aa1604366805300ae016402f80b508c6119c45485cd04c6033412f89c11386175c67e40b58e3e01d606380cd197d017e258873480b3113402c826108c6195c12e4057891e1604246844d06c20d7414c816d015a424c013807500ae1cd446386571c1a42fc6b140578bd20fac331825480a72124256817d004602b2000c00d091a123c9648553038e0e5c15482b1023a0c7414c84b1201640fc26a84a109460f542cf85b30c12183c0a680b502fa02dc00080330e6a017c02b805280bf050c08687330eae0bd40f681ab0396100c67c805f1cbd06ae66e8dff043a06aa000c0010a6a368c6c78dad199e36c40f4821d03560114201813d019a421a05bc04b010a118c13b85c9033a411418286cc80032244068844d112a118412e81ed05b601140008d39197a34ec201803109c61c42000c1ed11220344000818704b202dc3a342db912236646668d31030e100c01880431f4909760688cdb1b7e34f4432821d069646fa05ac1c7259200342478553207e128c0a683970562047426a848d09420f542cf900b089a0d8414c84b102da02b484990dd00ea097439a8143021a1cb439985610eae0b6c0f680b5018e097c0d58d54816b113405a8d5f1a7e3fb46aa42db9c8e358c063908c84bb0164247825d216607d4366830503a1097606886571b42366c6f9831b1bdd05360a684ac801b071c1cb82b106c20d7408e831d053212c42a992c904ba0b6c006858109b2124c06080df04c21cd438fc65705eb39847068cfd03ca087438f81ca801b0b6c12e92c90aa6071c1cb82b1023a0a64258903f09aa128480f849307aa030406f859f112a253c0a1810d0e660bd47308e0d19fa087400642f5828600cc0f686831d360bd470242db84ba4b242a981c7072e0d841ae89090b02124c92982db05aa1ea24a7c13f24e60432484c14d207e0df6251812c84bb4b242a981c7072e0ac41b0835d023a0c7414c84b109220df40be884904ba05542c086cd09b2098439a88a9118f098c12f89c50dee270a454c6571caa230c7308cfd1cd20644900473587421cd2130c26100b1136680f83e70776136a130c6571b36336c6f78dbf1bee13a410e83a1137d09760e392c90922154c08e837d02fa2124210831d072e0ac41b0835d053212c426c889504ba034413180cd04be33e466e8cf509ca26fa12ec65704ba39847068e9d1d4a0794454425d827e1cd4086825d04c21ccc38e90611a5a34a467488a987ea072a44ac657112919a60228668912b36c46cd8df319b637bc6df80d11122011401883f509ca07943884849829a0d1a1bec553072e047418e816d0872135426d85810cde071c0aa835706c20d7408e87a906fa4ba418180990f5f1ebc42447a98dca095612a84bb134917a602c80d10cae37dc6d08d9b0bd237ba256c4fb060604ba1cbc553072d016632b8db080a7016402984ac85eb100c0e5400191220bd4448800100ee1ea42018cd88f53010c82444ad8286043439984ad0f52031c65f4143828604dc70442f585ea02d2448c139028e3662432cd3d00ee336a42fcd63018e230a3d7c25d04b22192282c8910bae224a1dac01721790e5e0e3878702aa04740c180df02fe12c49648581068e14143d78657076a0e5c1d08e8c876b04740bf8347053212c439a8ea71d52383474686d3112a2acc03984e903f63a741da82be8f5f055414c838106121cd403986890cae3a9c7548e0d1d1a1ebc74e4505838e04740bf818301be1e1c0aa92c90b02217c282865711510d1e27d8303068d22a66fa8df71bca0e5c3698acd112a2adc55986f100e6156c5ab81fb154e278433882be8a0b055481e83090a0a01cc34486571bea37dc6cd8de51bde1ebe27486d311511e1e08e818302fe01fc81f84d50cf6128421c90bd20be0f52347c13f0d1e2caa341c0490d051cd609f810d1ed63f3a16bc11d05ae060a1a3c0f9025d0b5e08e831d20ba0adc0bf867b00fe40fc26d90bd0a3206d48279206838f195c12981c71d0e03441a384b1023a378409f82990b61071e1ce82d7027607ac0e3836106ba047414c84b10f0e36c485d87350f161eba3c3c29905ae04ec0f581c706c20d747e7874b0f0e1ebe4a982fe85af0e740f5829909621ebc0a088c7021a0b0c39787491f9e3834964855305ad1ebe964855303d6))))) (q (q (q (ReplayFast.packedGroup 6 0x185404340fd84ee136c08183ca81d3007c04e80710036047418e80e901fa4b242c0834b2056042c1be84da81fb01c418e811d06aa4b242c3834b0efe03f437a40e9890a007c0a6816d06ae027400d81ab0002047418e84b101d24b242c0834b2056042c26d867b0cde4ba418182e703e20af2085c06f217a10e42498653083103a60ed82990ffa0c8c1bc80e9076a042c3978749245a097a097d2c9025d121600f809d04e510de6ae86551ac51076242848112a105360378067023a053402f409d80de019c08e835d013a05360a6875084c30214025835701f246648d284f704c10ed673a8e7d1c0210040e542ab808600cc66e8e0d1c16380c8f58141115d06a66bb8d4b09f235fa04cd1eb0802011409d81ef1f95007e08e801f03060d5c1ae817d003606ac00084b12592146404c804b035201cc06080d906f20edc154c299129d09ee042804b06ae0c7408e8355020209860b2849f083a4a9a04cc519013209cc071801700e600642c382550ad605920e3cdab0caa36c2094c1450272364a04cc519063a0d5414c84b10b02441404082a9062a02641a586c920561bd43578ff50946127c260919902ca005c060894f1aae33bc73d8e731e46024c7004099863a0d546eb8cd31a6a2f0c1a5902b0dea1abc7fa84c109c6483c6e7408181020d2c81583b51aae33bc73e8f611cd61ae40a08261021a1bec3998b670bb20422040cddb19a636946e480cb0e4e1ae4405401f855609ec00d81ab063a047400084b12592146406b801f062a04a40b681cf0caa0d2c04484d90a5202642c080808133047428c80990a0a06ee37e885a825306ac00d82ab003e146418a8285063a04741aa81c700e6037c2c3834b253e1bd42b584a32549007e00d851901ae0aac13d81ab023a0004258812902da073c32a801f01031ff41bc8e750bce35c200fc12902da146408e831d0b02020406f809909b6005c056801f0cf63fe40dd82bc81af012c06b8072825304740bf807f02510c8e847908b1ae10aae0d5835d023a05fc03f81290702006c00082990962146419182ab038e01cc06080dd01be0f3a191c11d06ba006c28c831d057e140c177867b09b6020419185870ad64a9218dc04b06350c8e00d8519023a0c741ae82bf0cf6136c04081ab0702000414c84b1064616b403980c1079f0de41cb83b79cea195473e4397827e16c21bccddb0caa374a191c11d06ba05fc28182bf0cf601fc3b985ad076d0a2606483788253047418e82b720ba19ec14484db03763fe41e783970ea1006e08e903f0cf6006c17a809d00e201bc24e90d109aa06ac00082990962162c2c285b902fa486483a834b13c2407c2948129076a10da17ac1f903fe0af202fc11d00be417204ec35d0612417200dc2f5207e12742518495023a135487681ab00020a6425885850b1615643c3808106720d741ab817d220a02740ab9075203e0d2c29481650036005c3b480c102520c8c21bce771c0239f473984030d6e143a191c13f021a1cbc3a4818d0dfa1bec1c68b4d152a2bdc19189e48253376c6ea8dd10d6e04a217ac11d0a26060c1ae8357067205f4036903f093a128c33d867521a2135487681ab063a0d5400085850b160d2c4f0901f092605942948437004a022c39d86df09ba0bd2289c06d023a434426a851306ba16e62c58439092627841a545138f0e162a271cdd91a6a11546e843b5827e04347b5830486f304342898732860b061c16dc0cb018a3302132cdd919a634d41328dd085a737046e48dcd1b4a0ed4317425f9b2238042f38d44839f39f46ed8d750bce393a0e3c11d003e018c84d8ff90ea106de1bc86e2835706ac1b081cf218a40340db8b470b5906ae16d81ab0562047480685c9093a19bc0e38203063a097c862815509820c542dc8609069602247d984d905a6173a12fc357023a4034250820309aa162c86b85f510ba0c120d5c5c90946128433d8675038e0b6c101831d023a0d540d582bf0306431480681550b5206cc12f84e304aa01ca2e4c1c705b6080c18e811d06aa40fc0aa83150dea0d2a0e3c2db04060c7408e835506ba0c2c862900d038e19d433d84a109460afc2d481b30306138c12f80730b5b172446086f11191071e1ae900d218a0c2c101811d063a136c2d6811d057e0c7426d83d10ee6071a16dc31d023a0d540e7835d05b619d433d84a109461efc15e85f50be616a40d9834b09c72d1c32784e3005d0b6e08e831d09b616b415e828525920a2433881cf06ba0ce4456800106960b6c17ac2f508cf1bf437d899c85eb23a417a86f713dd0ed66e0824d1a690bd652d8a77134629a456142db93c21364913425585f62d5c3788892839f047418e905d056e19ec17a409d9032006c0b2408181be0ed2000c2db08ce13040008081218a40e425f8155201a080c129811d063a17a41ae82b1062a1ebc2dc80730c1e073c13b809d02fa02140718581205609522f4c2db08ce13040008081218a40e425f81550cf6080c08e82bf0306097c0a180730b9221b412b88788b9312ec37b88c488cf154c08e84d50002020486285a7035621741ab8361040617cc16d8305823a127c24e86770cde19d418e85850b160c1406f848f02fa15ec3278aea860b124c3288aeb0f4e05f216dc0010102080c12988ab218a40340aa82db05520aac2a981c79e56047418e84db0306) (q (ReplayFast.packedGroup 6 0x33422a0c02724b90b762e58f41052f066c16e82968a6b3a1c1648e688a4f149c7e187d48a4b001411c8b8318a6319c1108c26826f04dc735451f8e921cbc3a580332176007471e450f8a1e262c2eb898689e313c42e743f387e615021aac5df0bc617645a8414b91fe248448a88cf123e174c0a542cb8cce0d52162c2c51e0238dc1648ece858b0b2c71682c51c390b2e16382cb1d9101ee74a8d5d1c0e3a0c7228e8b1d46397474c8e6700f603bc14d85a107661b6a289c963125a257c48288d50bba052a287c5dd0a49141606e8503004a027c91187db03da16da281d259117e40da27cc02902c913de307883489d304e40a28e2c89bb1abc2a3410382061cf226dc59b1fc113062ee8a18895b36e409481870e921d343978697095a011485d91e11bd112b609481870e921cbc13d8d9483970fe40e544a18a3e1592160d11b22460b02242cdc51b7a365c8538dde821b42ec08644759cd6380473183ff1b4907d602281f488e31c8c31044638ca611d4238841507d510a606981870e961d3438786970a810b5e01b80d305ad0956022825487ab25941e7c6f912c50c8e0688322876b034c443428981a6031469b88a11aed06866d48e8b1d1a356c72d8e8901d2068414440c7818e0c8a13dc083129e37ec14f8df883530e6c1c48ddc832337246e5827b1b69061685d872d0e5e1ce43a4818501a603140d4410d83220432094c13f02510e166e683851b910bde7038b211b55080608092a4818f035406341ed8402050a07bc1ed03ca07ac1738eb480ef01dc07b82f70e92095c89b43919a4a1964690437d99c2389c710920f1a89097e022825f006e1c0c3828561028235cc8d78cc084bf01146848e4b1ade42342b085be826f33bc7388e011cfa39e409b8d57006204ec1fe825e868f0d1c77583f11ddd0d1e1fe83f71dc90b6e17382da8637230c1f98e9c8607167433e42f58eaa38d2178cebd1c7600d43aa42e783b644940ef42db83ce07bc75842d787f2412210dc21b0fa90aae42981648553011c414427b87220a6c19f8a1a84c3057c017425f8e1e01dc38d91a684ab01240238e1a83eb011c0218d42836f2cdc0fc9081239904de0228136836b013c0f980728323064470782a11c5506860d0829d053e396a064c0c91bc207a46db40c983ce07bc6df4099819236bc29a8d331b1e333c6d380991b61032606480d31a6506b60d6840108fe06bc14f8d1d160235ea0d7cd031602359a0d6c1ad035e46e471881e91c1d06be0f381ef05e22c8470c41ad8066072c0d6829f1c5e351c67191eb00863f2a0d6c1cb0066337c6a08e170852010c02d870480fb11ec04e81ad21761ccc38e81af00fa3a1467891eb1ab106be7538d6323d633f20d6c47b013a0aac69f4191853a0a7c708414d846609ca0a0d1bf211a33aa09bc0431a7d00062a9800081d3050409f81371c05035e45e88b0800704ec00140bb8182269c04e405f802e02b2010ccd70caa336a004cd9f0caa3682000c11d035600241b0904f000203a40c1400180020474004836100be05340d5904f063a060c05580a50926146440c80210cde27842d64001823a00241b0805f029a0e040d5904f00020a642588183014a02ec28c80d706460f3a0a6c1b506120ada05dc361023a02ac117808080bf06ac004904f06c204740c180ab014a03a405d84930a320b5c2c0805f10320c54044825480bf0d8408e81b500be007c90486710dc20d2a074c0ab023a40fc26a84a107a902ee08e800906c205fc0c180bb009606bc28c80d7036a140c5688f2d214102ee0048361023a060c05280ab0356413c00082990962146405d808100e608bc19181bb079d02ee08e800906c2019c0da805f003e06bc9048671050a06dc1a54081863a0afc15b867b02aa008626d802100e501f620081ef0395007e0fc81ff056d006e6b886551ae9004e68986551a1900260d58001023a0c7414c84b10036007c0ed807d030605f41ae808104c209cc05d921925920024074814d1b22376c6698dd1002600c4065801d0e961caa0a6c033027e043439687330e72053406590af1c521a0c711414d99c2344468584e910e503a623184d880134b241ae8001023a0c7414c8da51c0239ec1a5801301ce002481580e90e5a19bc39c84db106239cc2748126817706ac00f811d00fa060c1ae808102fa09cc00d826103b60004258812f01760de2097c12f0196034c686412f99de033c73a40e98d9209ea040c11d00fa060c1ae817d003e01c4037801b0356000414c84b101d2469409792c9068e0202097c0f900e2047417a8285025d03a608e807d03060d7400f81db003606ac0008299096203a40a680fd0b0202040fa81fb032236446e08db51bb636940228013030e00d43a4874b0ea61c3c2ef918c8323253c73e8e011cc6395c0e581910bbe42aa0a6c07d023a060c1ae827281fb0b6c6ab80c319dd03a608e807d03060d7400f81ab000203a4139837881d302740ed84b104e602ee15483b4813b027405d80cf019232fa05dccf70186357204ec0cb01a60314663407d803e01c40378067023a0c74074807d063603f404e90bd09b6128c24e8277095a06b415e409d803e03a403e809d00de161c1a585710175042e76e83851dc103f608e801f01d20c6c849807d029a05b40378067063a0d5407e81ad057a07d40ce860f0c3a) (ReplayFast.packedGroup 6 0x9e004857d0ae215ac2c0802700be462405e405f8b0200242b585710afa009c08e805f062e02f202fc009023a13342c085710ad615f401390a10ffa46dc19c805f039d009e3fe83b7236e054c19c80c106461334267811d02e6073c071802700be0c3c36681fb0586172c2db8f4907da143c1ea8d4d1c7e1144721405f80260edc2e991df07420be2013c153037601ca009c0130cae24ca004c57d010600243c391890d1e09d2004c5190ae2020c258858102fa1a3c06e87f524b2424c02f81ed036a009c011814d03b607e42e583eb247e0e041d280e9030e06243a387490eb61cbc00485bf058a37146f88de71a6e476c6f6400983121d24397874d083a09ec1c280090caa37843d28d9a830f0ffc20e8655063504be37b895a81071604041856b0ae246240be80c10f523ecc233872d06ea0d7c3aa80ac81830c342bb4083859612c42c080c10cca1aac36e85710a321cd404185e7003642840be40838962020a060c2cb096215c40be90a106f203043bf87350f6a061a060c37906be0ccc1c0857102fa428428c82cb09621b2400d85e70dbe0e8c1ba8217241a167c13185cf244e20e47fb819b0182430c09781890e8e1d242b0872f0f3609ec0e5865b0791072e6ce82491a6a466c6e8412f8396196c09742638be615b47d081db03ee1e9c0d482630646062425687490e5e1e6c13d83c99bd60f246f645e79f6640341d743798ae215ac00082d38672119c0e7c943127e240c4a2894b129a24f434387c683530ffc32d8474830f1a542f6801a810705f4850801b201a15b441c8fa101d20b840418323030e1d24397827b05a606a432d82c5122d020e2f4865b07fd006e3fe83b70106195c1bc85e70035020e1db83230ffa073c1d0808311f91ee61bc865711f914e63dc8aaf154614e455b458d8cb60be22bbc5770cb616323dfc7bf1aa117c62cc85970be20e7a12cc25704b120a66b886571b111efe03b8cec8eab009c01283e7244d163632a8ef68aef3bc432b8f1e84f742ec13d43ff9c0e36ac74183ff1ccd096647388ed11d623c447a86c70412101c18841cb818e3a4c6d581cb04b1092679e8d711ba6179c7264245849209143df8ee2873f44bc2c6865718b50e361c6839f1db10ede7a283b6897f15dc26384bf098a111433e457785961d5205cc087017218340138576881b10347ce449f893e105a150c4b908e90646150819080bb39047828ed31b0e04ec02e438980fe02b21c1d1f50881042e1c1838902151cee7958f9d22361c8a26cc3750e750ee680f83d12039085e16584d907ce1a54013802d077218f410b44418c16185c220480b8c16185c2244809881e0f2c38147bf849a3b1227bc5290736407c27b472d8e5a252a081c6790cee040a396c6f712990a8639682a1053a3aaa02ec2c900b9014e02280528f6310a437a8fbe80cb019428d41e78f5e07940f38eda8f5f384c75d8dbb23a63afa12ac1df04aa1c3a1c8c03700620e423d4c5f30f0f01c428d4773a0ee146a20dc41b0a811cee294901b0b950b6e0c9873a83d33c8c41440f785b603dc75581e91dbd1cd60a787348ec318e491c424984920912049cef31ba635c46868eed012638920dec02503791d7e305861904811d5e11482350c411cd6364812d0efe1abc22545dd8c1a411a13bc2770e6904a62ee85d715c903a609480e880b3016470345c7858a171c49240618b62018473a4755a186110a2e3c5d712410e6e36485cb0a5229b42e3438987360e2478047539af22c0468d40f19d22383474380f11b611d46552847d15411cf62878ef48e6b1a544fb802e802f006400b81648e571cac78847338d2a436a19dc33f06762a244db91f114f10cee19f833b06822712396cead1dae0a7c6e5472b9e0e0b1c721472794b2295c52a83e314a50b76261811305b91c7e30687608e3b0eec26d471b9bc63c2c7878e331e1a35f468f83f701251c46468834311c51c0e017827707791bd61fe83f71e251b6e8e686950379177e91e8ef8810722347b5808285370a6c2ef8de3053e3ada34bcf071d820a7c6f8468f82fa08cc0bf461d8c3a36aa1c2cdc31b6600d434b41a983520e121b7cda506de39aa341cea11aba115474c429b8bbe0a7414d8dbc8ceb374c76e829f1d5d1946313862b139918be598924d16a51876741829f1cb918565128a43146a0f8c51745df9d66377c1508efc8087012402380431ad108b659b81f9045a408c33e44f9804a13e228fc51f1c8516e6019803700623352181d1cd21720c0a2d8c5b90b6111ae1aa83f3072f3c6c1f88f1683973a0c0f38e5c810b1b24060809d010a105c7fd4085818200e404e867d0202012c042918b15a20a4c235887c828b04e40a28e3080a7012402940e981d2363c09d8da6825f39ac72b8e011ce236940f381ca80c3177c7498e991d2a3a7c67b8e831c0e0ecc21581eb02760182001c12f1cd6395c6778e011ce23a4c0f38002830b06141cb8e2d053e38522dfc5bf030a38b22f4ce6b1cde38040788da48bbf01240228e3c816b37c405a8f07053e3b02260c4c115722af204ccd2b1e3e10ac78b407d80fa02622e9c5d309d10b6e07b82da8ba704e40a28e1f0cb238c21c8c3911a1117262cc85ed194916fe85d92111c2916e6068812e8b6304bc06a80cd19ed16b62a0841e8acb1cbc02d90bb19d1151e01980350062))) (q (q (ReplayFast.packedGroup 6 0x15ac86780030306469437186af0192055428d84b10002474418781ff07020d4c02d40c98006469401080c1088615c480f8529219e1b8c332856b01d2014c0c1809d0a1e03ac00481a306ba0d7c1d78353062e07042a086970a8e479423f8fbf096206b406440c18042108400191a51ff218dc3c3856b0ae216042be84f70306433c221844708d2014c28d813502aa030436e83290c3613e418e85af03a6151c04e80eb00120c5c1c083a50352062400981df0e9241247dd847f23ce20a2060c6e30cca03041d78008818348cc3ed40218006098c2b584f90ae215041f3857d03061604004835f01c600843c3918902121b7436f8375074a405c3d480c0821315f42b5824904ea0302071c571200900862be82cb0a3212c40c1800906be0d7400182630ad613e42b8854107ce16048d285590d92008490682490d2a1b7436f8375074a2bac80b85a7016b194403082f904b201f647086f711c5008604e838109f2016c1d283a9244603a403e818d0e9a03ac030847d016a06140108d371bda03241fb810880fb01f413d405b813a0edc00980e3002e076c3dc813f234606343a4872f00b642ec241851e84f73a3c1db82f71c0e0ea41638e8284ef3a9c32a8e9e84c715f40048353030509267d98f290bcd06762f9920d0f523e8403381f7033a09da0f3c3b520920fcc37a8f0e8397077c0cc41bd801e0eda0a2c14501a603146c3414580a60662085c005038e307c44e8bd681ff001482482d707e2326a07ac10115d605940008639037902de0b683aa80bb48c4257403581fe0004155401b858a042c393400f873239b2001c0030ae216042be800f02a6006c36e86df006a065428d83b9168e110c02e8173014e18b4050c3b1001100d60a9851b099a110c05586c90882133c261867d0002029c050817301ea46dc0a9803505ba01ee8858008806b3fe44178443214212c421083ed0a1e11ac0e58253036a09d403381db03fe2024149828f029601ec0a28009070202dc01b80351d7902de0298429016e41220e5c0830aee0edc004812f070201cc0c481db0e920bc43f38037233e0bd205bc0c5016d06662148fbf0f620e5a03dc07b0caa14d4706401b801e15f42c0800302a6066400d851a834710dc74e84511d45006e266844302e602ac00d41998ae61334004844302e60eb20cac7a90be607f48f4401b84e61e4c1d5400f8afa16042b8856b000610843648fe3012242840048381014202ac0bf835d014e0ccc19c81cb0dba1b7c1ba83a507461dfc04180e9025e03ac18b810300361e1c0d187a90bea146c31b81950352098c2e2819900a609246dc81e70cea003c13d83f10f5e3c0c14f8dec84f738e47898e5107ba157a007c00f2092079475941e79b72014c32d847f2092079c2288d731a9e34d48cb8d6e84c7173c3918322832b06547fb847083530dbc32d861c83470e0436b81a304c61bdc4ca88fb12720c7c493401b81d2020c2588519003620e40a181fd035207d40ed8f2b031217b43a387490b760ee43ad872f1b7209ec824847f0909072e0048fe30006029c2be817f06ba02ac2b890a10b020c9c1d48fb307da428409780eb062e072c3c3827483973ecc1c084b10a320b2c0e581b51e5201cc26583d10086076c0fc87350a1e03a434b847f09020c6c8d19049006a36fa193cfb3075e40348e584b100350c8e80f898c862f244437b891285a7236c485893112fa1fc44bf4263803615dc1db81890e9e203c37f86270a76236c49888f310662472124d1f5086508b648988cd068a240210bc68b064d07b62058310839f190432288f481a3199c33c86770e8901d60688074837706ec0bf41cba48e058437141bb82fa02ac1b140c78c124b4a041c323018d000e00180830afa15cc0bf41ab845e49da0d1c4d91f6502de6a58d77059235aa041c57d00120ccc001817f030215c485081130986133c26681530b02000436480eb00c211f409781870dba1b7c1ba84db07ce020c0c383750702000405b83b1257e403436683130ffa0edc41481fb031248743a3850f0e7a15848c18ed4816f1b2406e805d0e7e14142878cad016d061e1d683ab029b03743ae412f90b61bdc43140839e820a5c2e7405f80be020a05dc6fd15ed020e3a886f71545017606e81ec8013119c39640038012054c28d800300121b2426684cf0986047402e92211e523ecc35583a5045a40dc139405d801204740b985710986133c266800302a6160402e8381074a0ea4199835f1f6646dc12980830a1e144c030847d1ca63a8c6958e430e561eb2041cfb30d92487411681a303f21abc05d808300c203ac23e8e531d46390c3958f4881d7259404cc6f712c5020e32a85c680bb002408e85710ad60b4a02cc4c10df618ba013c47d0131000e00481530b021b242b8857d236e009c1c080830a36179c62884b1099a133c26186dd06e60e8c1ba80f50cfa05cc000835f052e1f8c2d88853235a0f9c05f800303121d247dd806105f2163402e805909d21efc075812f1a2e0b24682412f80f2469c03b8d8280c304bc4ac40038fe601842c6800311a6095c475408382a6146c2668173076e1ff41c085b101063eec3a481888107004c03c8577234e150c17c858d0cae3c5a013c00902e616040048153004e146c266857d0ae215ac19c81ab039e017c17c86fd0df6281a02fc6fd12b1) (ReplayFast.packedGroup 6 0x24e001902b0012004c02f80770ca61064507866f0b06105c8d983730d5e19c43328381096205844188479216a18342e1809d0be63e8480681f7033a08f4049409d8962017c1c085b31e7e05f40c1816506be0e8c049c0e500fa03cc23a8189230a1d1c6ec8d911ba21ce48ec4077800640ac0098a0f0cda194c364846300ee462405c40778aa6161a009c00300120e0481583ed002620fc8198053013a01dc2a985490f0e46243d4827504320d7c3e180eb00c211f4341871b03121d240498373074e150407483d30b72066407a8d2b1be23c1c14e90b681eb17942ed8992812700248e583aa80ef004c81980b48027000c81583ed00120e0407a91890f5202f402f92b90b060edc00987b9027e03ac030847d012601dc41440f5800640ac07a856d0aa64ae207ac55300020024258800320560fb40be818306be161c249806f01c60dd41d181d7003b077c80280eb00fa00742ef80f384ae039e47d86f711f10076074805f0cae11d418284e30e9600cc8c2801d01ce388a071d0c723a20eba06dc47d0535034e81985868193032480083ea8193283c33686530d9211bc306808681273bd404983f71dd9028605086e48183036c24940b58006161a050c6e70ce241ba042c58303050206364814f0101009e02f80268103112c096407591122114431884110a21194421405f80ea03f2010c02107ee39ca01ace791ce20a846d240279e4600847a6865710be3a5c75384b91b61008673d8e731aae36941f08e00803711546c3400f92a223b4482892d12ca18a41f240038006003c0b3801b0006003c0b581530a3613340ac401b8006003c0b3800f02a6146c2b88003200a15ac00784cd0b02000c0b5801b0b32165c89c920d004d006e00784cd0b02000c0b591a50a12008435586af0dba00d42f98f29201a07dc2f3801b0b1a017a01ac0210d561b74338800f099e13342c0800302d6028401a85b7004d00d608e802722463ffc307832f09f2488c0604021801e130c26784cd0b02000c0b580f30ab21b2433e811d0102008424486df0656150401a829707ce483435990371e5202d2010c4c3023a1b24267867d099a3e840cb802103fa3ecc32785a921e60cac07a40818006003c26186c9099e19f40b484cd010a16dc06480d30c7a1b7c04040d3801e000c26784cd0b6e05ac2c08fb3004f143c030802701d5032600184a50dc60cac01a837500110216001800f099e05ac26184cd0b024694364867d010a0abc1608197036e1b6c0fa85cb076e0e440ed81fb07da174c0cc40a1800605a400740818cfa0cac5754021855e07f485c400f8042003c2b890a0801f000c010816f0006008404087872312472c0b6800f015609d4050400f801e02043d486ab0c9e3ecc3c385f50ae215ac8c48003004201fc3648389019208a4115841f0e4616b401683771edd032604091cb000600840b680a08103000c0078021059602040ca8fb30d5603240b6856b01c64a92064c6c90056040434a8487241902061658003001e008403f86c901024964794822924423ecc32786ab04561a54295861b0a060cac86140818596000c007802100fe0204056816d00de15b42b58fb30d5604240044081801e000c010816d014a14640a182030141003e001802102de0084001856b0ae21604007808101921e1c8c4827501fe034c29484f707ce18dc2a083bb0d360cac7a040d3800615ac0648787001e16041c18021010246240b68275234a03fc36e81090dbe15c41f680d282131b241b9837507624a948e8831d0201034e0b683830d92034c0aa9149062a0c74146820081a70edc3dc813f006605b407f8577010606f40c687490e961cbc06984b902124a9427c80e5020e1c4c0dc81910cb60a6a084c6c906ee0cb40eb843304aa0fcc37a8f1681a72abc37b8aac8193020400784210b0215c42b58003004246943648509096214641658ff9019205b406e81b5000207d42e581c107da1e4c07481090dba09d40ed810b04e60e041b9837509f200d4861846b1b72051482481e701a60a243698614821703a40e38277034204348cf87e90e6d042605b80088193000c010856b0b0203fc0b680c881ff00240b683ac8103003c0558020801f000c010807f010205b40079259015a4624000800906ea4af2007c003004215ac040816d0dbe1b742c0857100fe469436481090f0e003c45f8229046a06141cd83d90d360fb42358db900a61dcc1c0837306ea0e9c27c8aeb03a203a401c85fb01fe042a007c6c90be20edc2bb800f063a0404952837706e60b3438b400f80b614e48a4800e830b08a4115923b035504263648003004215ac2b880810dbe05b4165858100fe032411482350c4216b4071c3730011032625883b701061ee409f800907020dcc0c692a50e920394856408180060084040816d00ca061c004408180060084040816d09c20022040c5190ad6000c010807f019205b40048187016e0eb40338063117e08a400b808105b24742064c733046e08bc060c3ad0011016e1ba91d10761008600180e30042000c2aa805b032a3ecc0c183290b020654355864f0b321b2422180c1241a15c480f40c1888618dc2d5929715d5016e01085550b02000c01080c10d92060c22183bf000a15ac02d86dd065215041eb84cb000212fc30d8101055642441ba836280b700842218571203e)) (q (ReplayFast.packedGroup 6 0x12f428786cd00c2039c019825b08ee06243a385610fd6010c84680351b15010e6a982471c9100d684684a11b1900ce79d8ef718ca19746ba8eeb0496204c2118806804f003c0098003004e044c08e84c9093e46cc1b28a0f0d5e40ac0048373006a06041d2835f006619442e8858708f601f40e7831701ce095c32e881510261e3c3b590f5102e2a2c0e289148067003c0098003004e00248d984c92056127c0898373006a06041d18339070204742668a0f0d5e19b432991b702a61b240198587091e12c41b2844d00fa04bc40c81db01ce095c1038043015e021c8fb863d0eda48743b3819f0445010e02f837d026e04e412f81890e8e15840a08d6f07fa35d201ac6530a620592019c35f04720ec40fd91d0804f13242668b3c803f0cfc508401ba2de2ba200bc0170df61bdc550401781762a8a009c00f02a6146c001902b00263ca4129800f0a12132400b801b0a963fe40b3800902e6047405583330f260eac2c3836506ea11ec542850f004e0b4c075807d02960c5c103840b0c563e4c5459069130d006e001800f002613240694017801e132426680032056004c794825302a61b24284811d0226034c2c3854b1ff2202c063847b0dc21b9c3578365002e00241d2837303021a640b281570116188c412850f0cba009c049805b0295005e0fc8feb0e61004e00781530a36000c81583ed001e142426480172142059c8da801f032a02ac7fc801b08f6004a00bc00f09921334001902b07da054c2848009003e0654063854b1ff2110c373847b1fd212441b9803302d2005c1d887ab002500ce0c0835f0025007e0018009001e132426784cd20560fb4284801b08f60304249801f00de0474071836506ea0dcc8e883b1067205a41af91b50066067c2db801381d6143c00985de80672a14328806101d601f40138317080e081c11187651e6a49c487a8a8a803f15b495c401b801e000c26485868033006c78c40138126095c013400f8006003c0098a0f0cca19b439a40138032000c00780530026007c1ba877e803f154c3b94013800640ac0098019001e053c029812d0046007c01581a52142160c1f680830f720edc019813f0efe421416f80430395007e0ca856d006a02b200cc00f029e004c0018019016a10e428d816105961b940409199063a007a029d0c70efd007e3bf87d906ea06ea00cc00f002602d43d080890efd003e00f8555003e004c001902b001e160c029400f8026007c2c18003003240ac0bc80dd02de14dc2a9800900ca1e1c3d4833304ea08bc03f81ab0a1e02141b283a7056e003c030847d0d2e0c5a042c6e5218e0eac33882bf23a101fe117858302f214dc06e87ed0eba061c8278365001e018406d831680ef424c20c80ac803f000c00f92e7003e000c507866f082e19b433886650ca6004c00c80dd20561b24794807700fe05b41c488bf046a08a486d82bf0c42143c20a92d525760c347848df516c60c5a03bc0190006007c8d9817f074a002200fc01300320374129800320561424042819500ee055c0b6858708f610c405588250fb609cc3c98275046202dc00f8a8d1ff20d941b983750296009c049850f00b618ac32e4077810a000c00c8013016a10e4055817f04e608cc1d287db0dca0584118405b902a204c3c7876b105a223a01ac077098a1ea200cc013000640ac00c8583006a014e8b58462806b00642c1801302f205bc001902b2142020c2a987870f520edc3dc87fd223e0a64004805b07590066001803525ce00d40018a0f0cde105c33286532366004c00e902b00120dcc8b58419015a0d7c0bf83b1254a106c0aa900d2576006496a81fb0e6500d60018013205614241f690a1010a065405580b508f610c4004803502da0eb41d88373257600045468ff90126009c28782570bbe144a01ac0032056142400983ed010a065405a847b087200240e78381087602ac85080530122444c0bf809306720d740138257040e0d1c91a80eb0eca138c2ef876b0066143c07a8ff90b6a1e1c11892bb2236038c09a803506ca41240588250804f009c476409391b2237446a83e311b502160018013003a124c05a40778f523e842f684c7206d007606f85868027000c3648013003a053c3bf923f0d5e03ec37086110e6a146c30890c3098e031a010c37306a2410200ec0130aaa000c004902b0026065421080770f0e462411892bb0b0e021409a848d07da00741e38274803b40ac1c083af07620dcc1ba81d703be05f41af80eb003a01f401085df04ae239c47c801511c9008602f80530cae099401980212092178c2ec899280ef000c0098077010b161c2468fe880ef004c001902b032a3fe425880090702108403b8183074a0ea428780f103121d247dd856519b62194065809480ef004c001902b032a3fe42a580090a12143c2c3925108f60fb4075818306be177c03e8257004f23cc47a83e311e1004e001800900260d3c3bf40138006002400991b3004e0e9403b921302f501de00180132366002401383a5205602142314027802601dc2c1848f004e404c0be402780ee000c0098a0f0cde160c20b902b001246cc1b986af0cca194c22683810832017c04987870f5208c495d81d7026a0ec40ef81f502fa263c1af841b09f205941f583d3037203942dc80270b6e06348248749068e0d54397825d020e06bc186829f0ea5) (ReplayFast.packedGroup 6 0x1d2c33c86190c1608fc62881ab057e03540cc8005077e19b42cc859b0b120e7c2ac807f0ade27841f7860309fa014a03fc997054a12ec34e80b903ad007e30c860b047e19e42cb859d00fe0aec0df801f010d01fe30c860b047e44ac0d5809d03cd01662a985550a9219b4308807f1e4e01641d2835d06be0ea43718589054a1564628914301ca12ec208405980fe05c405285530aaa152479386790b2e16642c4855901a20af4628914301ca265c02c913281a316242ac83390cda18440ff81010dc6420c13c80d080ff05c405285530aaa165c2ce80dd06ba0d7c0df8005077e19b430885970b32076c2f683a3073e149c371807f02960a941e184aa81bb02942a9855501b901fe002819d195a2f4c5ca807f180906762cb85991632078206ec005077e18642cb860b0b32076c2f681b7073e08f44cb807d0a4e1be41d08a5d164d02962a985550a9205e40ba816f0ef6165c2ce85890ab2067405289a901ba19e415f85890ab2078c8b280e58b2e16642f680e483c719b43088c51074e1b8c06d81eb0549037633c85970b3a26a415f80dd033a166404f826d020617b427d916501cb450c1b880e48397001401b803b209102963bd81db014a19e42cc85970bda076c0d582bf073e067e2cc85970bda036c0e58988814b1864305809f014a08ec08181fb09f506760cc877b033619e42cb859d03c626a415f819f1e42007c7928c81033a1aec635419f8cf2165c2ce89a9057e00142cc8219013e040c94a9165142a0794893819e83c71dec002866d0c22165c2cc81db0bda0e7c03e81f103f606ac04f81032106078a0f8c09d1fa907ae2cb81cb0955079e0788005077e165c2cc8fdf0396321c0098ae683cb0e4c1cc8c0e833f304401d819e83c71b8c08041e18b2e166458e41dd8cda278441f40d98de61c22047c6170c3203b404780d9158e02f20edc5970b3217b41cf8c4c834f069c0d441d7800a165c5158a21078628f2043c679057645d40788005077e314c5e38c2b170e3f7c0438c6a83a712cc33441af835e00120e5c0051856168464341c7838e07bc0f18c3a838f31e40f08c4a8383001463f8b870db22ff20c8c6190c1608ec00283bf0b2e32146308cb9186a31b410d400d8cf2165c15c81910a4a1e2400684d70cb201d2056c0050b2e02b20decad70a422bca0ddc427172906e60358684832b1d7c0028597032906de00283bf0cda19dc33985970cce07ec1588302801b00142cb8b871856003464340cd807630340668b7c835f12cc25c8bce835b2c8c65a41ab800a0efc305859d03f6416a06ac03b1832035460641a9800a165c44c889f0786228a0b4c1690009043e00283bf1fbe31fc5c38ba7021e31f20d2c6190cf20cd43c4801f027a06820d1c005006e1c148248fbb18322fc48eb8b7c803f007c19f9095135d068600283bf18223f7c5c391df17f9067e61587251879027633c82bf0c32165c305823b067e007c4d7809d06760e540cb419d800a32045e3915317f906460c88fb903ca30a209ec6c3027905260a486311835066e00283f907f6329a0ccd16d22e10346336867301a22134431884f04d2212a0cbc005077e317a0cacc0718222df41108c22829305240a38c0e83233ee4627413d983604f45eb4189808e01145ed41878b7a2292033c0671561061604780ec82cf248c96f893481ef03dc172409981322582045c08b06ea0c1c357816682ff2164487416987e20fec64e416795060baa0acc8f71322062c49a4155956a265a0a7c6891fb5052e57984bb15e904065ab84bb0201050e4cb8a930976050a00cc019089e114c6c241458d7a215a029c5b90e1e0fcc0a280531e3905161fa83fb1e25050e5378b26828312749639298827f1abc17082e503362a0a07ec67b092a0f7c35287cd1f0a03f2097c5d1025d02e65488a03050202e209bca49149504be7fc810a825b2bcc3788af682530f7c2ff410d8c6a20ea085c62f249d0426126845a820f071457e410185f60d2c56440a38c76028a07fc49b0d42156c1ef8f8b10f61f843ff86b7104503f6277867e8087010c15e40fb88163df443040f7a4820baa073c66d01cd02e6325883d017103d6308801108f103ce5a292b681e300141df844481d3130455d892f132d039e33386790cee1f4a048c09111f1038e06681eb01c5039651d8a33145213fc50f40e3843e1c640ec40db845a1c441a0834d1271034e06580c51995030606580c5199102ee33784d281730db479b40b78c7617747cc8449042208341e540b5863a43da058cd1919ce0b2468340af92ce246c4bc40ad937a1f541e189ba813b273c19e8a80812b267c49d8929002a25ca049d2d1159d024647788e5002a239a045c3751f66137460e82e0810f0a7c10e89ac810b001421584251719020e38f823d04221c0a040c00507fa0fc4651407f884e077203ecaab15760f0c54f4077a5b20c8410488ca80eb00141df9161184632b45ca91dd17dd017e1d284f280b70d843ba405388021bd2021c1f105b500d634685ea8067187c3b1402786520eba00ec2e701ed006e34a90ea802704a400d400f8c4a18ac3ea4003800615cc0074003801e000c00991b30ca6283c35784c9093e009c0b9801d02ce047426683650cca11340a9902b0dae00241c0837322d6073c542807508c611ec246807300ee09b43b083b10bda)))) (q (q (q (ReplayFast.packedGroup 6 0x32e46248c9f08da061a009c007001600141df8441001a013401c806700a2013c0208037002e00640098085084a17ec60c8be702721ec200cc04b00a211cc0058005077e11040338cad176a10942688896802f001c025805108e60134005866d0cee012465b827100322d0c44d400d801619cc073801c800f314401d8007001a002c00283bf0c1616642cd801708260fa400b8005077e002c30584130c2219b42c086e1054a166400f8515007a00fe25d812e807b184433686e1054a185c33b800b0a5a0d6c65d401f8c2219b437082a5001600141df86770e5212e400f81530a36141c56280ec803f165c2cc804717a5005e308866d0b021b8415286170cee002c00285970b36199c00b851525aa007c215803d0f4203d4089803e807b165c2cc80471729005e0028597002d00ee3088007001a19b42c086e100a60a92006c007001600141df85990b3611040358c5100760fac27a803d07d2145402c800d184501660058005077e1104226800d000a0efc8b08cad17de109493a403b98a201ac0058005077e110401d8c2318321094009c5990b2e004c573837f15d900ee005858700763144035800b000a0efc22080070cee165c2cc859b0cce021c258851525aa01d402c8085084a05cc656807d18fd016600283bf22c2002c22085090cda166400f82a513c2000c569805915c22bb41f18ada810f3144003806b001600141df844100ea00346568425037a007c152807f8ade000a02cc0050b2e1664212805915ce2bb43e0837f0f321de4651407580160572035c00b000e161c024c00b183e314465c800519520fe401d80370cda184433c85970b32167489c8053193e042c32a82a50092265c2b786e30d721be463b80e9210a022c1d183a717d603cc0c88c61027245645fd87c5043209aa02cc425091500f600586170cee16642cd8f790ad20fba006c5970b32042c0ce86e90a7e14ec56f40078016057400585850b1600f423d85590ce6039c002866d0b2e16642f68059054a15bc4f0800d236e001c03580750966320465a807d8da6042a03ac5990b2e17b40ce807d12e101ae0058005077e185c305817308920c32006c5990b2e17b40b486730016039c0028199001a00ec03581af033a25c46518bd300ea432c8cb91a9180a2e540b6807d8da6321a03ac0050b32108c29e8af916162c445898563162901ae2cc85970bda19cc00580e7000a32c465c8bd1096e067202cc5990b2e17b4339800b01ce001402987290966011c65a40538b32165c2f6800b008e32e200ec04d00a2019c13381a9086a165c00e80108017002c028804d0cda19dc2aa855300a62d0c03281a680a7154c2aa800b00ce014402685970afa099c00881a9086a007617186e9116d0046133806700a201342cb8599114e22d445c837f086900362998197033a308a005c0590702002c006805320a61844336857f0dc20a942c186170c3216642ce854902ea05ac00e8149224e071c0358075002204940c2914480eb05a40dc81ca80d7165c2cc80471845007682986110cda1b84152815103fe206400e405980161844336857f0dc20402029c00b001a1844336857f0dc20a942c18005006e0efc30c85970c1616642f68175019a05dc11f810107020ec415985250a4e07ac25d84ed021632d45ca83fb028e087c4359048803b47e41c7400d8016160c308866d0afe1b8415284bb0b32165c2f68533000a1ca408581ac8017003400e800a808f12ec085401f897604b200ec61101e219b441582a5000a165c2a98016801b05d400581790cda184441582a50cf2165c2ce800d13520afc00e9165097604da00ec00b029a003600581790cda184441586790b2e16642f6839f02020ec42a9816f0ef600340d582bf0b32165c2f681ab033d00363bd810107620eb42cc85970bda0e7c04f810305aa050a005c5530aaa066c00285970b320294005817702d6003400e8c5100a6007c60c8b7d032a2fc4611842720a201e40098219012d007e628801e803b0034005816b02ee02942a9819b000a314400e8149008e086403581c700b230645be8c09019e109c1544059814a002c0bb816b001a314400e801f8076007a023c67920a20ae40d2401f8292066c2c4808f0efa06840ea81e5038e06240d1401d85660544792875f022217543a1400d801605dc3bd816b014a154c2aa8597003e0e04628807d001a2df46088bf10b9230340718c0e801b052430c860b047e03540cd818d0e923eec0e0800d0bee077c0d18047170230e40ec8bf4801b05243058619047e03540cd8005077e165c2cc859d0cce1e240df801d00ea01640d1810b06e200341a1886680fb31442cb82b30a4a13b41c080d5075a0e7c02c82d515fd01660cd8597027a01d40d186e91165007e0058177014a154c2aa8c51003e0acc0ed401f8c16186411f8005077e165c2cc85250a4e079c1ca80ad01d2087c5ca400b814a154c2aa85490cf201643bd817b02ae007c005805305761c548b285890ab20392029c0050cda18442cb83a70dc60a9400bc4bb09561ca41e1812c801715542a980a500b21dec0bd8157003e414c0cd80050cda16642cd8589020215bc4f081dd07de043c00b83991832306c5be8bbb18461adc0054017800a165c2cc807d01d2005c0dd8cac803f076c305801f18a20e0430c823f01aa06640d58195031a) (ReplayFast.packedGroup 6 0x25aa02fc6c71332238c47d8965130a2654104862b08163e4a007c0b3011e02541d383a506ea0dcc1b280c9001e017c04080b92056094c3ed813107da019403b80db00060d9c47b4081801e025403285190e7d017e007902b01920dd4364831d016a1ab424e80811f2e022c14586091ee2222c7ff805f04de09b4068812b029d034618e85170236050202fc11d00bd02d6007902b0166023c04a825300ca000c28c88f71322266439f8367068a237a03bc2830d8e25d44c988dd121a1aa4179868721ea0d047158c691df61e44273881c801f1b7436f80c9011e02cc1418095074e0e941ba83730d92094c1b280d10ade003c47b897712c2082c32686a900ee05fc3c287711322070c2e585cf24420f9c34a871c80ef43f42a980b4801f0a0c00182530e7e00742c5847b01c2481424981b50b963fe40e7800f0a1e197440a878f00ee000406d40d1874a1f6c06480950a3200742c5926902324952064c3750166023c1d383a50192025405040c984a623dc4f086710d5626443c2905d02fd02e62b7851500c902d638992cc81670dd405989230dee2492035c63b00d60902059c375124d02862bc85710006019204bd02b0c9e13c2047c09706e60282032c01d0b090016327902b0d9248840029227005a00940d8820d00ca0904055845e800b193c81586c908c240cc2b7803d1eb2407c002808f0d3102b62b7803d0006162a050c9370dee24d2025c1f30095025e1b98938812b0dcc423837506ca025404b888511061bdc4404097968e094c4318343068a025c105809f117621fc43489971e521bbc82788b6813f218c37b8854812f21dc437801510e2000443a409584a6025c04a8840812f0dd44224095968e0d9c42840598d820432028c6a500a1014e363812280871784357837506d64ab41428301236e010a028c3df0b221b1c24d840b103610f488087b7021217e2025cff70165006600c804b070e0e2c735404b80323a041ce8e6e8083274c00189d48077014c4b440218a6e008401d80890a9200742be80032056010201dc03b007b008400f834f004f15f400e4021803a00842a980270a9215f481591890b0614dc028846300961be44c1892512de25e404f803c8097250402c8944804f0404010c01d0afa012c2a991890f0e007c05090550042474413a8026809700742a9804b01720252025c0030096248a028c0c90179002e1ef800a807b00f40288993020e3e42026c27f0692085a023cf930cae025a00ec549003a261400e8549008d00fe37b8b14803b007c01f8999009a15242aa8009011201541a787b5003901364cc85490aa615540268009014a0d4c1b98fb320820f1400ec559003900fe01f809d80122c1a04cc6f9155501664a3809d127e250c33f89b5250d00fe00f85490a6e00fc02c808900aa1ed402040598aaa248c026804b8aa6265c025804f964a25b2025c5490a6e0dcc7d983c5008100fe00f85490aaa14dc0259059011201541a787b50ab21bdc01e803f041624da025c01f0aaa012c026c56f0d5a15e4815858924d212a41f48f7f094d012e00f85530aaa14dc0258059015a1a2c02680af0122013c7d9902b06ca156440187e10fca1c1c37b80eb1fb21ecc7d78837126e10b415a881f0782262c1df891120722382027c099009e156c105803e809b189c2b889e1236616241b2804d0122013c1f28911002a23fa02cc5530dee25ba026c67106ba01642d2898f016a0aea025c6270d8a154c2aa853706a60dcc1998fb320820f141d683ab0426055c0b5815b02be1564017804d0a461f843ef86f701a2297c56a8add15de102c02540d18f6612640ff837320863ecc31386c501aa4afc1f68275041e40d4410827d0cf6184c1de83bf056a034458140d58f66209410982871ece40bc15f82050c1e3ae420492390b220efc15a8b0281a31a2c946904d14c1033e0ad8260819b1a8c16740b98dda055205ac11703f2206201cc039132d02b64958919002a2562050c3730141029649c899d12e20054493409f92c6156c4bc409d928e245c0e288e8807700ec5a44027804e0ec204bc59104161e32002c0050ead024e00280b4811f0014113408b800a3d8a043c0051f1902160028604810300148364075800a12d2035c00505d1019e0028f5480cb00143104063800a19f202cc30906162062029ca7b130501461e7893e809f1bdc49b404d94a225ba025c6a9025100de01b89968093180436a404793021bdc4c1401d930a26544cc801d12f625944ce840b0ac500f601e88ec808326044cb897712c203fc4c8403f8d821bdc03080eb12f21e8c4c9401d803a266201ec8f911ea23cc07f88f0807703640e4894a806f4b445a5401f806e007a01cca65012629fa01bc4bb13321bc44ce401f933e0dec4d0401d92ca11f44ad400d8aa2003200cc3a10719005e206873a80271a2c3cb40118aaa1402006c6370eed002e2ad887a800f12cc3cf40058cda184433b8599000e004c002858116861b8403282a5001600fc0098007000a184403180510c2e012c2c084790925002e30880510c2e012c23c86770cda2d0c033804d17de2ed46518fc91975001600b86730016039c0338051009e013400283bf0cda18440068011101617ec00c819d05c612cc84487bc8033020401c8005006e32d45f781d31945005e133806700a2013c026800b0b32)) (q (ReplayFast.packedGroup 6 0xae2c786a90d220a8a014cf2b0aea0252005c09d13310026352800a8003000400f804709be000c004804b13050026000802b0012007c47c80470c4e1b040148925069e4aac3da80890ab224dc4c98963041607b2014c0010056002400f88f90c8a011c26f80030c4e0b0c354807112c6102c2ad809113261aac3278fb30052442c1b28005126e0a0c1058031013611ec03087e10fbe1eec375878308b22f7412382d080c300ac004801f0c4e000402384df000623e403889630122264c355864f221624dc2ad840b1f6600c400282c30052126c3228fe51f8e3e2c4b780610da6003c02988e104ae2f72048c55b0816191426f809108f600f2018c121008e00ac004801f000201c44b1855b0816126c47c864509be000c31386c105060da4105831113263ecc00e809b000a11ec03f8157014a3f947e38f8b12de0184369800f00a6238412b822500623172052c20b0ab6102c3f087e50f761bac7d78457064213943698cae80ff20143ca911080e301fc00f40658ad60d3a025c56b00c9011e00088f9003e000402389630af225e2023c009003e00040388375124a00ac00f804b00e20294056910306ca191431386c1000224dc4c1804713250296000897880e3007c000872112f1012e004801f000201444bc402b933a000637886f700022682014c131026601c4015802903a2023a000c04b0ade0002025c6f700960c6405980a5014e0192000c6f712f6012c18c80b3014a029c49382830d461b1c2ac80270ad615c44c289650816126c32180b5132a3ecc057836511f602ac3c087b7104e02dc0008316816f102c351868705e6033435f84e508ae11ec04d40ab89361bdc4938283063202943c790670ff2055c19c80010302026c06d80ab0f4102d632185910bae0f7c96085fd0ff61ad440d40b380961b1c00486f7069e1ed402a8607011215ac4ca897b062e25944c285910d3e4b04343828109364302025c0090dee012c49c92ab124d012e00486f701661a8c49c897b06e60f147d98965132a16441ef92c10ff620043ee87d1016a15642b589850d8a102c025849b22221ad440d815704fe0cc418b40b580121bdc059800300c902ce028893881631bec04f40478816082c02340af8c861a8481585590ba21adc32a8529204a0f6c87d87ce815b1fdc309929d003d029e28a8002814727ec50080a188160f7c2ad87c92221004618e8010813f1cb44a4409b803a162a04bc0210b0d025688d808e81230f7c2ae82fc811f0f9c2e7408b852200a407c80f6810f19bc07e40838d8a03ea03cc729136101162a883d11f3a18dc88c80728063302c5fb8bdd019617bc3a38045006216542c9807881031464033407980f203bc3804063814e019a02dc2810a16125c2c886a50f9500f601e858a800f016c003403f962e00fc58940518ade1ab4031400f80a2003a013c051004d0196028806480270144009400780a2001a03fc051014100f6028803c803b014400e402180a2008203ec051010501de02880a2801b0144006405b80a2016a039c0510ed101ae028840e805f0144017406780a201ca031c3730dc9017e1ef8ecc80af15240194051813e216a025c55b093613aa01dc345031500ce2b5852e805b082c028400f86be02ac92a81190226003a00ac665017500461568062800f0054012820f06b24394019863b0022019c0438f9b2426084c40681930362063c0168215015610842aa803b24aa1e2408f8151231e490c221926b000e0f9c358845c800f04d40fa8359043217340a2907707020dcc032857b09be012c02f8007031a1d2c3eb806b00ae34bc90a8d1a80d702c46968d270e16341a02bc06b0806015a035c5110a1a12cc3f78d24800f034c06280c1198633141d9800680bf33ec67e807d19e5012e02580cb018635846ad807d1ac5012e04d8fbb0e92063406b81e8807715541ac820f101a3e6c0fc80ab24aa04643b48443099a162a008c359041e203400a81b1005a3e6c0fc80ab0c76184c008855520324a4a00ac3590156083c00a909c80670a540ad900e802b0d640198f89015615540638181079a033a009c54d0eb1003e2ab873f016d001600780b3011e0e9c1d2837506e60d9400280130af200ea009c0910702094c035801300ee1aac00a81c3012e00ee00189990116265a00ac6ab20560244326820b0506094c01d86a3002a1dc44b682f30006241c0258096807701fc4cb40138c9a082c14185910d4e07143c2805f049e07bc3b7876d0f063e143c782d105fa201409d80ef015e049c0ab8f9f0e8200ec3c58013002a1a4c17f401392da17044b74005811e003c1b983750122082c0598283012a094c1b28005010201da002c37506ca0dcc1d28095011e02cc0078013000a0294815808b015a265a045c01514a101ae4b1801512b90016136825300d6022c03b85cb04860014052408b8122082c14180818c920714127876f1f0a01942b8856f015e029417e928d12b901ae3648f391fee2874327806b0cc640ca02fc649038a3e1a009c00f00be004c3c3918904e9004e059805f06e60dd400780af0d52023c04a8065003a15642b8856b0b1600ec90280e101220a0c12987db036a172c05280770b220d9c1a288d50026235a02fc579001e02cc047837506e6094c1b285670ade40ac02f809100ee0d9c1a288d7002a238203bc993002a) (ReplayFast.packedGroup 5 0x470430480010e420f140b28007001211ec04680108013055c31f802312c1001e0108029218e15ac7d98721078a13e40ab8007004e470431f801d0002002404d847b004a09149208019075e027a012c0a313f9008e4c880a112ed0026284899112c200244bb4021878a1c847d980010052470486386af0ad6009c003907b003a18fc3648021130223dc12281c3132225dc4b08afd10c100862ac86cf130224d436088f7132225844bb820b0b22102c010870d121e021c0494011805a2602003c0290d5e431c013856b2382182400e80011f661c841e286c90dae42847f48811200a02fc05e83ed000e433c012802300de01b407b813f0cd609f433d828505da40340be8181002204142d183390db601f491c8997139200ac0168b41008228c41538b3e805b14f44ab402b806a243a008c17d0302004408f40299f66000400e800300aa248c1d783ad05da0ce40ac401d8002000c1e28fb30e42007449191c1218e18fc2ac856b126a23dc4cc8981132225844bb8021121e181c02a402186861a34140802c803b00040018fb30e420f144cc8021003a094c4cc86c10586059c49a88f7130226444b0820b06ce102c3688f92803b15ac37286e70cde10ba003c01d008d000e027802f13c200c436480510006193c81590712216156404f803d1302248c0038357010a48c40478ff700ea0bbc08e805c800f25dc354849b12c21b0448783490d1a01343e3896d12ae001c01488df0056262201ec02f0006193c03d400380a2013c01789e100ae000c02c800706b20a340588373009600f4818826d075649a4189405980a2000c02780b100b6013a02bc051009e00bc4f0803112ee23dc4c8898112c2015c284805900aa016e1b98353009600f41d5854f15c5016601789e112c200c44c0805112ee156c47b804f000e0d644ab828d1f8e041c491405788160f7c35285910936156c00484eb0a7a1f3c4ab8059000e237a028c05100a9013e0008998805f00bc1b98054805f00bc19986af005e1aac338833725c60f1402b86ad013e013c37c923707da017a017c0011332018402d83c50d561ab4337867120e6057c0ad809f06a6012c1978213004207fc30f802f04ea1e4c070818307da026c2d183bc80c31ab435783c50d56016c0008057160a0fb4822807080b7018402d4071a46e017e4ca843f00be2592030c001132e1be44cc405ba0ca027a02bc6ad000225da01bc001006d0156000800a809f00044cb4049893619342ad80830cbe1984024404393321b044b68935009e248c04480550f6a0d3c021896112ee26442ac805b121d012e1b981cc808f3fa42c5403182c6015a014c6950051))) (q (q (ReplayFast.packedGroup 4 0x2ccc4cd40059302009c002800900260402004c02f003500160aa805513320064013802b0ad62a3420285450066055c00b801b0d56191c0048005067224d44ab899111ee0a0c3198324800b26642ee800511be24d44c888f705da00ea015c6470ad63cb43d08096804f26644cb8681002e0b0c001802700721be40218aaa804f009c4cc899700060262013c003004601e200cc0ad000600fc00c80211695006636b80ad006d005e4c08019002e248c0138100801b00344c440278d5e006e2b5879d21f90066001896c802f248c0328154800b0ec400283aa8007015400b8003003d005e4cc868b0962265c021801e802b12ec4cc400d801a00542ab8f2b036201dc00d4015801a00ac7fe8f2b1ff207f41e8855102c2135428c8fa100e6005a006cf2b002a06c47fc81fd07a21a542a8807709a6054c00c800c802b00ac7fe85511e563fe40fe83d10be600b400a8153004d00b62a88f2b1ff207f400b811900e500ae2ab8f2b03663fe40fe83d10c6e00ac00d84d5094601ac7ce844901be0202015cf2b03661a5408a811b00d60112002c005003d00a6010801e804f018c006402580022582011c373000d00862b792c4803b00bc4f040198152019a004c005000f00044cc8029218e15ac0008003130200a43578fb30042022c86380270ad6) (ReplayFast.packedGroup 2 0xc4cc896d11be002449a801511ee266c1058021000e25dc1b283750ab6248c03f81570aa6003c4ab8011158218cc365890e801326640118008801723dc001896d0016007c4cb801312ee1a84103864d133218d4002840b0a3a001c0118375126a248c1a280530092163c00680108027000c014896c8013)) (q (ReplayFast.packedGroup 1 0x24002800313321b044b68025003e001c010801d0112198c1b28977126a248c4c8899709360a0c34088f724961ae4034400980aa002c002840b0a3a) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25945 : (runProg 6 (evenMask 217) (s25945,get4 s25945 0) p25945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4109 := (m.poolC true [14, 59] [1] 0 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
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
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 51] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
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
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h15 h64 h78 h79 h80 h87 h100 h112 h120 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25945 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3791,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1015 68),(R (R Z5303 u87 87) u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1837 4),Z6266,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R Z7190 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4356 u120 120),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),(R Z5549 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2040,Z6550,Z2040,Z2040⟩,⟨(R u57 Z2947 57),(R Z7435 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4938 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1421,(R Z5730 u126 126),Z1421,Z1421⟩,⟨Z2238,Z6800,Z2238,Z2238⟩,⟨Z3317,Z7699,Z3317,Z3317⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R Z5032 u15 15) u79 79) u120 120),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u112 Z2485 112),Z7005,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,(R Z5361 u126 126),Z1093,Z1093⟩,⟨Z1924,(R Z6338 u80 80),Z1924,Z1924⟩,⟨(R u117 Z2752 117),Z7230,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4568,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1305,(R Z5595 u124 124),Z1305,Z1305⟩,⟨(R u121 Z2117 121),Z6642,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3002 57),(R Z7476 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z493,(R (R Z4961 u15 15) u79 79),Z493,Z493⟩,⟨Z1469,(R Z5780 u124 124),Z1469,Z1469⟩,⟨Z2316,Z6857,Z2316,Z2316⟩,Z3380⟩,⟨⟨Z882,(R (R (R Z5056 u15 15) u79 79) u126 126),Z882,Z882⟩,⟨(R u64 Z1626 64),Z6050,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2576,Z7066,Z2576,Z2576⟩,Z3639⟩⟩,⟨⟨⟨Z88,(R (R (R Z4056 u15 15) u79 79) u87 87),Z88,Z88⟩,⟨Z1127,(R Z5409 u124 124),Z1127,Z1127⟩,⟨Z1971,Z6418,Z1971,Z1971⟩,⟨(R u53 Z2807 53),Z7279,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R (R Z4724 u124 124) u126 126),Z334,Z334⟩,⟨Z1340,(R Z5643 u120 120),Z1340,Z1340⟩,⟨Z2164,Z6719,Z2164,Z2164⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7555,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4981 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1505,(R Z5828 u120 120),Z1505,Z1505⟩,⟨(R (R Z2370 u14 14) u48 48),Z6903,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3428⟩,⟨⟨Z916,Z5122,Z916,Z916⟩,⟨Z1726,Z6122,Z1726,Z1726⟩,⟨Z2635,Z7095,Z2635,Z2635⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4115 u15 15) u79 79) u126 126),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1200,Z5455,Z1200,Z1200⟩,⟨Z2008,Z6478,Z2008,Z2008⟩,⟨(R u57 Z2927 57),(R Z7409 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4918 u15 15) u79 79) u124 124),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1388,(R Z5683 u120 120),Z1388,Z1388⟩,⟨Z2194,Z6752,Z2194,Z2194⟩,⟨(R Z3258 u128 128),Z7654,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1543 78),(R (R Z5863 u120 120) u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2418,(R Z6942 u80 80),Z2418,Z2418⟩,Z3503⟩,⟨⟨(R u4 Z978 4),(R (R Z5188 u120 120) u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1787,Z6194,Z1787,Z1787⟩,⟨Z2680,Z7126,Z2680,Z2680⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3803,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1032 53),(R (R Z5311 u87 87) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1879 53),(R Z6298 u80 80),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2737 117),(R Z7197 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4408 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 Z1270 121),(R Z5575 u126 126),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2055 u48 48),Z6570,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z2951 57),(R Z7446 u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4943 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1431,(R (R Z5750 u124 124) u126 126),Z1431,Z1431⟩,⟨Z2242,Z6821,Z2242,Z2242⟩,⟨Z3341,Z7728,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z5043 u15 15) u79 79) u120 120),(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1614,Z5998,Z1614,Z1614⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),Z7025,(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,(R Z5379 u124 124),Z1105,Z1105⟩,⟨Z1939,Z6358,Z1939,Z1939⟩,⟨(R u53 Z2756 53),Z7236,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z270,(R Z4616 u126 126),Z270,Z270⟩,⟨Z1315,Z5609,Z1315,Z1315⟩,⟨(R u121 Z2125 121),Z6658,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3015 57),(R Z7486 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z517,(R (R Z4965 u15 15) u79 79),Z517,Z517⟩,⟨Z1476,(R Z5785 u120 120),Z1476,Z1476⟩,⟨Z2325,Z6867,Z2325,Z2325⟩,Z3386⟩,⟨⟨Z889,Z5074,Z889,Z889⟩,⟨Z1643,Z6070,Z1643,Z1643⟩,⟨Z2599,(R Z7072 u80 80),Z2599,Z2599⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4072 u15 15) u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1137,(R (R Z5413 u120 120) u126 126),Z1137,Z1137⟩,⟨Z1975,Z6434,Z1975,Z1975⟩,⟨(R u53 Z2819 53),Z7330,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4732 u126 126),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,(R (R Z5648 u120 120) u126 126),Z1349,Z1349⟩,⟨Z2175,Z6726,Z2175,Z2175⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7582,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4987 u15 15) u79 79) u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1513,(R (R Z5833 u120 120) u126 126),Z1513,Z1513⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6910,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3470⟩,⟨⟨Z940,(R Z5134 u120 120),Z940,Z940⟩,⟨Z1736,Z6138,Z1736,Z1736⟩,⟨Z2660,Z7107,Z2660,Z2660⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4180 u124 124),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1207,(R Z5479 u126 126),Z1207,Z1207⟩,⟨Z2014,Z6493,Z2014,Z2014⟩,⟨(R u121 Z2933 121),(R Z7421 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4924 u15 15) u79 79) u87 87),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,(R Z5695 u124 124),Z1392,Z1392⟩,⟨Z2207,Z6762,Z2207,Z2207⟩,⟨Z3263,Z7663,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z5013 u15 15) u79 79),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1564,(R Z5867 u124 124),Z1564,Z1564⟩,⟨(R u112 Z2429 112),Z6964,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3530⟩,⟨⟨(R u4 Z986 4),(R Z5192 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1814 u100 100),Z6214,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2691,Z7145,Z2691,Z2691⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1059 117),(R Z5338 u126 126),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1905 117),(R Z6310 u80 80),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z7205,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z228,Z4452,Z228,Z228⟩,⟨(R u121 Z1277 121),(R (R Z5582 u120 120) u126 126),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2071 112),Z6606,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z2955 57),(R Z7459 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4949 u15 15) u79 79) u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1443 u124 124),Z5763,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R Z2267 u48 48),Z6826,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3355,Z7785,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1618,Z6014,Z1618,Z1618⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7041,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1115,(R Z5393 u120 120),Z1115,Z1115⟩,⟨Z1954,Z6378,Z1954,Z1954⟩,⟨(R u53 Z2760 53),Z7246,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z291,Z4676,Z291,Z291⟩,⟨Z1325,(R Z5621 u120 120),Z1325,Z1325⟩,⟨Z2136,Z6674,Z2136,Z2136⟩,⟨(R u121 Z3039 121),Z7510,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4971 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1496,(R Z5792 u120 120),Z1496,Z1496⟩,⟨Z2345,Z6884,Z2345,Z2345⟩,Z3415⟩,⟨⟨Z897,Z5087,Z897,Z897⟩,⟨(R (R Z1658 u80 80) u128 128),Z6086,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2607,(R Z7080 u80 80),Z2607,Z2607⟩,Z3674⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4104 u15 15) u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1153,Z5418,Z1153,Z1153⟩,⟨Z1984,Z6453,Z1984,Z1984⟩,⟨(R u117 Z2844 117),Z7371,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4907 u15 15) u79 79),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1367,(R Z5652 u126 126),Z1367,Z1367⟩,⟨Z2180,Z6734,Z2180,Z2180⟩,⟨(R u64 Z3173 64),Z7601,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4991 u15 15) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1528,(R Z5854 u124 124),Z1528,Z1528⟩,⟨(R u112 Z2385 112),Z6926,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3475⟩,⟨⟨(R Z964 u87 87),Z5156,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1755,Z6154,Z1755,Z1755⟩,⟨Z2666,Z7111,Z2666,Z2666⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4216 u87 87),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1229 u87 87),(R Z5505 u120 120),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2025,Z6502,Z2025,Z2025⟩,⟨(R u121 Z2938 121),(R Z7426 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4928 u15 15) u79 79) u87 87),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1396,(R (R Z5702 u120 120) u124 124),Z1396,Z1396⟩,⟨Z2220,(R Z6782 u80 80),Z2220,Z2220⟩,⟨(R u64 Z3269 64),Z7674,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5019 u15 15) u79 79) u126 126),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1580,(R (R Z5872 u124 124) u126 126),Z1580,Z1580⟩,⟨(R u112 Z2435 112),Z6976,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3540⟩,⟨⟨(R u68 Z999 68),(R (R Z5244 u87 87) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z6234 u80 80),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R (R Z2716 u100 100) u124 124),Z7161,(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5346,Z1076,Z1076⟩,⟨(R u117 Z1913 117),(R Z6326 u80 80),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2748 117),Z7213,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4480,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1288,(R Z5586 u126 126),Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z6622,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2982 121),(R Z7468 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u78 Z479 78),(R (R Z4954 u15 15) u79 79),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1447,Z5774,Z1447,Z1447⟩,⟨(R u112 Z2281 112),Z6834,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3373,Z7819,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R (R Z5052 u15 15) u79 79) u120 120) u126 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u64 Z1622 64),Z6034,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7048,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1123,(R Z5404 u120 120),Z1123,Z1123⟩,⟨Z1963,Z6402,Z1963,Z1963⟩,⟨(R u117 Z2786 117),Z7266,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R Z4696 u120 120),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1336,Z5638,Z1336,Z1336⟩,⟨Z2154,Z6694,Z2154,Z2154⟩,⟨(R u64 Z3070 64),Z7527,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4977 u15 15) u79 79) u126 126),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R Z5808 u124 124),Z1500,Z1500⟩,⟨Z2353,Z6896,Z2353,Z2353⟩,Z3422⟩,⟨⟨Z911,Z5114,Z911,Z911⟩,⟨(R u65 Z1698 65),Z6106,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2611,Z7087,Z2611,Z2611⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4110 u15 15) u79 79) u124 124),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1191,Z5438,Z1191,Z1191⟩,⟨Z2001,Z6466,Z2001,Z2001⟩,⟨Z2878,(R Z7400 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4912 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1375,Z5675,Z1375,Z1375⟩,⟨Z2186,Z6743,Z2186,Z2186⟩,⟨(R u64 Z3221 64),Z7634,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R (R Z4999 u15 15) u79 79) u124 124),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u78 Z1534 78),(R Z5859 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2401,(R Z6935 u80 80),Z2401,Z2401⟩,Z3495⟩,⟨⟨(R Z969 u87 87),(R Z5180 u124 124),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1764 u100 100),Z6178,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2672,Z7115,Z2672,Z2672⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4248 u87 87) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1233 u87 87) u120 120),(R Z5519 u126 126),(R (R Z1233 u87 87) u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨Z2029,Z6526,Z2029,Z2029⟩,⟨(R u121 Z2943 121),(R Z7430 u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4934 u15 15) u79 79) u87 87) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1415,Z5709,Z1415,Z1415⟩,⟨Z2228,(R Z6788 u80 80),Z2228,Z2228⟩,⟨(R u64 Z3277 64),Z7685,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (R Z5026 u15 15) u79 79) u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5962,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨Z2444,Z6988,Z2444,Z2444⟩,Z3550⟩,⟨⟨(R u68 Z1008 68),(R Z5263 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1831 4),Z6246,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2723 53),Z7174,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3795,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z5308 u87 87) u120 120) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1838 4),Z6270,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z7191 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4360 u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R Z5557 u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2042,Z6553,Z2042,Z2042⟩,⟨(R u57 Z2948 57),(R Z7438 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z436,(R (R Z4939 u15 15) u79 79),Z436,Z436⟩,⟨Z1422,(R Z5744 u124 124),Z1422,Z1422⟩,⟨Z2239,Z6804,Z2239,Z2239⟩,⟨Z3323,Z7712,Z3323,Z3323⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R (R Z5033 u15 15) u79 79) u124 124),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1611,Z5982,Z1611,Z1611⟩,⟨(R u112 Z2491 112),Z7010,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3841,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,Z5368,Z1098,Z1098⟩,⟨Z1929,(R Z6342 u80 80),Z1929,Z1929⟩,⟨Z2753,Z7231,Z2753,Z2753⟩⟩,⟨⟨Z264,Z4600,Z264,Z264⟩,⟨Z1310,(R Z5596 u126 126),Z1310,Z1310⟩,⟨(R u121 Z2119 121),Z6646,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3003 57),(R Z7477 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z509,(R (R (R Z4962 u15 15) u79 79) u120 120),Z509,Z509⟩,⟨Z1471,Z5782,Z1471,Z1471⟩,⟨Z2318,Z6858,Z2318,Z2318⟩,Z3382⟩,⟨⟨Z885,(R (R Z5070 u87 87) u124 124),Z885,Z885⟩,⟨Z1633,Z6054,Z1633,Z1633⟩,⟨Z2581,(R Z7068 u80 80),Z2581,Z2581⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4060 u15 15) u79 79),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1128,(R Z5410 u126 126),Z1128,Z1128⟩,⟨Z1972,Z6422,Z1972,Z1972⟩,⟨(R u53 Z2809 53),Z7281,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4726 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1341,(R Z5644 u124 124),Z1341,Z1341⟩,⟨Z2166,Z6723,Z2166,Z2166⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7567,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4982 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1507,(R Z5829 u124 124),Z1507,Z1507⟩,⟨(R (R Z2374 u14 14) u48 48),Z6904,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,Z3430⟩,⟨⟨Z917,(R Z5124 u124 124),Z917,Z917⟩,⟨Z1729,Z6124,Z1729,Z1729⟩,⟨Z2639,Z7100,Z2639,Z2639⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4116 u15 15) u79 79) u126 126),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1202,(R Z5462 u126 126),Z1202,Z1202⟩,⟨Z2010,Z6482,Z2010,Z2010⟩,⟨(R u57 Z2929 57),(R Z7411 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z384 u80 80),(R (R (R Z4919 u15 15) u79 79) u126 126),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1389,(R Z5684 u124 124),Z1389,Z1389⟩,⟨Z2196,Z6753,Z2196,Z2196⟩,⟨(R Z3259 u128 128),Z7656,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z5009 u15 15) u79 79) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1548 u126 126),(R (R Z5864 u120 120) u126 126),(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6944 u80 80),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3505⟩,⟨⟨(R u4 Z980 4),(R Z5189 u120 120),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1788,Z6202,Z1788,Z1788⟩,⟨Z2683,Z7131,Z2683,Z2683⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3805,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1038 53),(R (R Z5312 u87 87) u126 126),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),(R Z6301 u80 80),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2738 117),(R Z7198 u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4412 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1271 121),(R Z5577 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2056 u48 48),Z6582,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2952 57),(R Z7447 u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4944 u15 15) u79 79),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1432,Z5753,Z1432,Z1432⟩,⟨Z2245,Z6822,Z2245,Z2245⟩,⟨Z3351,Z7748,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z5044 u15 15) u79 79) u124 124),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨(R u64 Z1615 64),Z6002,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z7032,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R Z5380 u126 126),Z1108,Z1108⟩,⟨Z1942,Z6362,Z1942,Z1942⟩,⟨(R u53 Z2757 53),Z7238,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4634 u120 120),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1316,(R Z5613 u120 120),Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z6662,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3036 121),Z7501,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4967 u15 15) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1485,(R (R Z5786 u124 124) u126 126),Z1485,Z1485⟩,⟨Z2336,Z6872,Z2336,Z2336⟩,Z3390⟩,⟨⟨Z890,Z5075,Z890,Z890⟩,⟨(R (R Z1655 u80 80) u128 128),Z6074,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2600,(R Z7076 u80 80),Z2600,Z2600⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4076 u15 15) u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1141,(R (R Z5415 u124 124) u126 126),Z1141,Z1141⟩,⟨Z1976,Z6442,Z1976,Z1976⟩,⟨(R u53 Z2821 53),Z7335,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4904 u15 15) u79 79) u87 87),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1358,(R Z5649 u120 120),Z1358,Z1358⟩,⟨Z2176,Z6727,Z2176,Z2176⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7586,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4988 u15 15) u79 79) u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1515,(R Z5834 u120 120),Z1515,Z1515⟩,⟨Z2379,Z6911,Z2379,Z2379⟩,Z3471⟩,⟨⟨Z941,(R Z5135 u124 124),Z941,Z941⟩,⟨Z1743,Z6142,Z1743,Z1743⟩,⟨Z2661,Z7108,Z2661,Z2661⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4183 u126 126),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1208,Z5494,Z1208,Z1208⟩,⟨Z2018,Z6494,Z2018,Z2018⟩,⟨(R u121 Z2934 121),(R Z7423 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4925 u15 15) u79 79) u87 87),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1393,(R Z5696 u126 126),Z1393,Z1393⟩,⟨Z2210,Z6767,Z2210,Z2210⟩,⟨(R u64 Z3265 64),Z7665,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z5016 u15 15) u79 79),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1566,(R Z5868 u126 126),Z1566,Z1566⟩,⟨(R u112 Z2430 112),Z6965,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3536⟩,⟨⟨(R u4 Z987 4),(R Z5209 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1815 u100 100),Z6218,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2696,Z7146,Z2696,Z2696⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1067 117),Z5339,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),(R Z6314 u80 80),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2744 117),Z7208,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4460 u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5583 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6610,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u57 Z2956 57),(R Z7461 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R (R Z4950 u15 15) u79 79) u126 126),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1444 u124 124),(R Z5764 u120 120),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2268 u48 48),Z6827,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3357,Z7797,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5048 u15 15) u79 79) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 Z1619 64),Z6018,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7042,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1116,(R Z5394 u124 124),Z1116,Z1116⟩,⟨Z1957,Z6382,Z1957,Z1957⟩,⟨(R u53 Z2761 53),Z7251,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4679 u120 120),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1328,(R Z5623 u126 126),Z1328,Z1328⟩,⟨Z2147,Z6678,Z2147,Z2147⟩,⟨(R u121 Z3040 121),Z7516,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4973 u15 15) u79 79),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1497,(R Z5794 u126 126),Z1497,Z1497⟩,⟨Z2346,(R Z6886 u80 80),Z2346,Z2346⟩,Z3417⟩,⟨⟨Z899,Z5101,Z899,Z899⟩,⟨(R u1 Z1663 1),Z6090,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2608,Z7082,Z2608,Z2608⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R (R Z4106 u15 15) u79 79) u120 120),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1182,Z5432,Z1182,Z1182⟩,⟨Z1986,Z6454,Z1986,Z1986⟩,⟨(R u117 Z2846 117),Z7386,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4909 u15 15) u79 79),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1372,(R Z5659 u120 120),Z1372,Z1372⟩,⟨Z2183,Z6736,Z2183,Z2183⟩,⟨(R u64 Z3174 64),Z7619,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4992 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1529 78),(R Z5855 u126 126),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6930,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,Z3489⟩,⟨⟨(R Z966 u87 87),(R Z5168 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z1760 u100 100),Z6162,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2667,Z7112,Z2667,Z2667⟩,Z3725⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),(R Z4236 u87 87),(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨(R (R Z1230 u87 87) u120 120),(R Z5507 u124 124),(R (R Z1230 u87 87) u120 120),(R (R Z1230 u87 87) u120 120)⟩,⟨Z2026,Z6510,Z2026,Z2026⟩,⟨(R u121 Z2939 121),(R Z7427 u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4929 u15 15) u79 79) u87 87),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1398,(R (R Z5703 u120 120) u126 126),Z1398,Z1398⟩,⟨Z2222,(R Z6783 u80 80),Z2222,Z2222⟩,⟨(R u64 Z3271 64),Z7675,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z5020 u15 15) u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1583,Z5923,Z1583,Z1583⟩,⟨Z2438,Z6978,Z2438,Z2438⟩,Z3546⟩,⟨⟨(R u68 Z1002 68),(R (R Z5245 u87 87) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),Z6238,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R (R Z2717 u100 100) u120 120) u124 124),Z7165,(R (R (R Z2717 u100 100) u120 120) u124 124),(R (R (R Z2717 u100 100) u120 120) u124 124)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1087,(R Z5350 u126 126),Z1087,Z1087⟩,⟨(R u117 Z1914 117),(R Z6330 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2749 117),Z7220,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4520,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1299,Z5588,Z1299,Z1299⟩,⟨(R u57 Z2095 57),Z6630,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7469 u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z482,(R (R Z4957 u15 15) u79 79),Z482,Z482⟩,⟨Z1450,(R Z5775 u120 120),Z1450,Z1450⟩,⟨(R (R Z2292 u100 100) u124 124),Z6835,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3375,Z7821,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5053 u15 15) u79 79) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1623,Z6038,Z1623,Z1623⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7051,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3881,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1124,(R Z5405 u124 124),Z1124,Z1124⟩,⟨Z1966,Z6406,Z1966,Z1966⟩,⟨(R u117 Z2789 117),Z7270,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4700 u124 124),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1337,(R Z5639 u120 120),Z1337,Z1337⟩,⟨Z2157,Z6702,Z2157,Z2157⟩,⟨(R u64 Z3071 64),Z7539,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4978 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1501,(R (R Z5811 u120 120) u124 124),Z1501,Z1501⟩,⟨Z2354,Z6898,Z2354,Z2354⟩,Z3424⟩,⟨⟨Z913,Z5115,Z913,Z913⟩,⟨(R u65 Z1700 65),(R Z6110 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z7088,Z2613,Z2613⟩,Z3684⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R (R Z4112 u15 15) u79 79) u124 124),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1192,(R Z5440 u124 124),Z1192,Z1192⟩,⟨Z2003,Z6470,Z2003,Z2003⟩,⟨(R u64 Z2879 64),(R Z7401 u80 80),(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4913 u15 15) u79 79),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1377,(R Z5676 u120 120),Z1377,Z1377⟩,⟨Z2187,Z6746,Z2187,Z2187⟩,⟨Z3237,Z7636,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5000 u15 15) u79 79) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1537,(R (R Z5860 u124 124) u126 126),Z1537,Z1537⟩,⟨Z2412,(R Z6936 u80 80),Z2412,Z2412⟩,Z3498⟩,⟨⟨Z970,(R Z5181 u126 126),Z970,Z970⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨Z2673,Z7116,Z2673,Z2673⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4252 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1234 u120 120),(R Z5529 u124 124),(R Z1234 u120 120),(R Z1234 u120 120)⟩,⟨Z2030,Z6538,Z2030,Z2030⟩,⟨(R u121 Z2944 121),(R Z7431 u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4935 u15 15) u79 79) u87 87) u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1418,(R Z5723 u126 126),Z1418,Z1418⟩,⟨Z2233,(R Z6789 u80 80),Z2233,Z2233⟩,⟨(R u64 Z3279 64),Z7690,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R (R Z5027 u15 15) u79 79) u126 126),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R Z1601 u87 87),Z5966,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R Z2453 u79 79),Z6990,(R Z2453 u79 79),(R Z2453 u79 79)⟩,Z3566⟩,⟨⟨(R u68 Z1010 68),(R (R Z5264 u87 87) u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),Z6250,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2724 53),Z7177,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,(R (R Z5309 u87 87) u120 120),Z1023,Z1023⟩,⟨Z1871,Z6286,Z1871,Z1871⟩,⟨(R u53 Z2735 53),(R Z7195 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4364 u126 126),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u121 Z1265 121),(R Z5564 u126 126),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2046,Z6554,Z2046,Z2046⟩,⟨(R u57 Z2949 57),(R Z7440 u80 80),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z440,(R (R Z4941 u15 15) u79 79),Z440,Z440⟩,⟨Z1423,(R Z5745 u126 126),Z1423,Z1423⟩,⟨Z2240,Z6812,Z2240,Z2240⟩,⟨Z3325,Z7719,Z3325,Z3325⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),(R (R (R Z5034 u15 15) u79 79) u126 126),(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1612,Z5986,Z1612,Z1612⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),Z7018,(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R Z5371 u126 126),Z1100,Z1100⟩,⟨Z1935,Z6350,Z1935,Z1935⟩,⟨(R u53 Z2754 53),Z7232,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4604,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1311,(R Z5605 u124 124),Z1311,Z1311⟩,⟨(R u121 Z2121 121),Z6653,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3013 57),(R Z7481 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4963 u15 15) u79 79) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1472,(R (R Z5783 u120 120) u124 124),Z1472,Z1472⟩,⟨Z2320,Z6861,Z2320,Z2320⟩,Z3384⟩,⟨⟨Z887,(R (R Z5071 u87 87) u126 126),Z887,Z887⟩,⟨Z1634,Z6058,Z1634,Z1634⟩,⟨Z2582,(R Z7070 u80 80),Z2582,Z2582⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4064 u15 15) u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1134,Z5411,Z1134,Z1134⟩,⟨Z1973,Z6426,Z1973,Z1973⟩,⟨(R u53 Z2810 53),(R Z7301 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4728 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1346,(R Z5645 u126 126),Z1346,Z1346⟩,⟨Z2173,Z6724,Z2173,Z2173⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7574,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4983 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1509,(R Z5830 u126 126),Z1509,Z1509⟩,⟨(R u112 Z2375 112),Z6905,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3445⟩,⟨⟨Z935,(R Z5125 u126 126),Z935,Z935⟩,⟨Z1734,Z6126,Z1734,Z1734⟩,⟨Z2649,Z7101,Z2649,Z2649⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4124 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1203,(R Z5469 u120 120),Z1203,Z1203⟩,⟨Z2012,Z6485,Z2012,Z2012⟩,⟨(R u121 Z2930 121),(R Z7412 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z387,(R (R (R Z4922 u15 15) u79 79) u87 87),Z387,Z387⟩,⟨Z1390,Z5693,Z1390,Z1390⟩,⟨Z2198,Z6758,Z2198,Z2198⟩,⟨(R Z3260 u128 128),Z7660,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5010 u15 15) u79 79) u126 126),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1553,(R Z5865 u120 120),Z1553,Z1553⟩,⟨(R (R Z2425 u15 15) u48 48),Z6953,(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3527⟩,⟨⟨(R u4 Z982 4),(R (R Z5190 u124 124) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,Z6206,Z1789,Z1789⟩,⟨Z2684,Z7135,Z2684,Z2684⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1056 117),Z5326,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1900 117),(R Z6302 u80 80),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2740 117),(R Z7200 u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4416 u126 126),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1274 121),(R Z5578 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2058 112),Z6594,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2953 57),(R Z7451 u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4947 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1441,(R Z5759 u126 126),Z1441,Z1441⟩,⟨(R Z2264 u48 48),Z6823,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3352,Z7756,Z3352,Z3352⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R (R Z5045 u15 15) u79 79) u126 126),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u64 Z1616 64),Z6006,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2507,Z7034,Z2507,Z2507⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,Z5381,Z1113,Z1113⟩,⟨Z1945,Z6366,Z1945,Z1945⟩,⟨(R u53 Z2758 53),Z7242,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z277,(R Z4636 u120 120),Z277,Z277⟩,⟨Z1320,(R Z5614 u124 124),Z1320,Z1320⟩,⟨(R u121 Z2128 121),Z6666,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3037 121),Z7502,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4968 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,(R Z5787 u124 124),Z1487,Z1487⟩,⟨Z2342,Z6876,Z2342,Z2342⟩,Z3412⟩,⟨⟨Z892,Z5076,Z892,Z892⟩,⟨(R (R Z1656 u80 80) u128 128),Z6078,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2602,(R Z7077 u80 80),Z2602,Z2602⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4084 u15 15) u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1146,(R Z5416 u124 124),Z1146,Z1146⟩,⟨Z1977,Z6449,Z1977,Z1977⟩,⟨(R u53 Z2822 53),Z7337,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4905 u15 15) u79 79),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1363,(R (R Z5650 u124 124) u126 126),Z1363,Z1363⟩,⟨Z2177,Z6731,Z2177,Z2177⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7598,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4989 u15 15) u79 79) u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,(R (R Z5835 u124 124) u126 126),Z1518,Z1518⟩,⟨(R u78 Z2381 78),Z6915,(R u78 Z2381 78),(R u78 Z2381 78)⟩,Z3472⟩,⟨⟨Z942,(R Z5136 u126 126),Z942,Z942⟩,⟨Z1744,Z6146,Z1744,Z1744⟩,⟨Z2662,Z7109,Z2662,Z2662⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4184 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1219,(R Z5495 u120 120),Z1219,Z1219⟩,⟨Z2021,Z6497,Z2021,Z2021⟩,⟨(R u121 Z2936 121),(R Z7424 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1394,(R Z5698 u120 120),Z1394,Z1394⟩,⟨Z2212,Z6773,Z2212,Z2212⟩,⟨(R u64 Z3266 64),Z7667,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5017 u15 15) u79 79) u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1568,(R (R (R Z5869 u120 120) u124 124) u126 126),Z1568,Z1568⟩,⟨(R u112 Z2432 112),Z6967,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3538⟩,⟨⟨(R u4 Z989 4),(R Z5234 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1816 u100 100),Z6222,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7152,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1069 117),Z5340,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),(R Z6318 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2745 117),Z7209,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4464 u126 126),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1280 121),(R (R Z5584 u124 124) u126 126),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6614,Z2083,Z2083⟩,⟨(R u121 Z2980 121),(R Z7462 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z476,(R (R Z4952 u15 15) u79 79),Z476,Z476⟩,⟨(R Z1445 u124 124),(R Z5765 u124 124),(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨(R u112 Z2269 112),Z6831,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3359,Z7801,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5049 u15 15) u79 79) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1620,Z6022,Z1620,Z1620⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7046,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1118,(R Z5395 u126 126),Z1118,Z1118⟩,⟨Z1961,Z6386,Z1961,Z1961⟩,⟨(R u53 Z2762 53),Z7255,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4680 u120 120),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1331,(R Z5628 u120 120),Z1331,Z1331⟩,⟨Z2149,Z6682,Z2149,Z2149⟩,⟨(R u64 Z3064 64),Z7520,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨Z546,(R (R (R Z4975 u15 15) u79 79) u120 120),Z546,Z546⟩,⟨Z1498,Z5802,Z1498,Z1498⟩,⟨Z2347,Z6889,Z2347,Z2347⟩,Z3418⟩,⟨⟨Z901,Z5102,Z901,Z901⟩,⟨(R u65 Z1689 65),Z6094,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,Z7083,Z2609,Z2609⟩,Z3680⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R (R Z4108 u15 15) u79 79) u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1184,Z5434,Z1184,Z1184⟩,⟨Z1995,Z6457,Z1995,Z1995⟩,⟨(R u64 Z2876 64),(R Z7398 u80 80),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4910 u15 15) u79 79),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1373,(R Z5660 u124 124),Z1373,Z1373⟩,⟨Z2184,Z6740,Z2184,Z2184⟩,⟨Z3183,Z7621,Z3183,Z3183⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4994 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1531,Z5856,Z1531,Z1531⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6932 u80 80),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3491⟩,⟨⟨Z967,Z5171,Z967,Z967⟩,⟨(R Z1761 u100 100),Z6170,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2668,Z7113,Z2668,Z2668⟩,Z3726⟩⟩,⟨⟨⟨Z175,(R (R Z4240 u87 87) u120 120),Z175,Z175⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5508 u126 126),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2027,Z6514,Z2027,Z2027⟩,⟨(R u121 Z2940 121),(R Z7428 u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4932 u15 15) u79 79) u87 87),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1401,(R Z5704 u120 120),Z1401,Z1401⟩,⟨Z2224,(R Z6786 u80 80),Z2224,Z2224⟩,⟨(R u64 Z3273 64),Z7676,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5024 u15 15) u79 79),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1586,Z5954,Z1586,Z1586⟩,⟨Z2439,Z6980,Z2439,Z2439⟩,Z3547⟩,⟨⟨(R u68 Z1004 68),(R Z5246 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),Z6242,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R Z2718 u100 100) u120 120) u124 124),Z7168,(R (R (R Z2718 u100 100) u120 120) u124 124),(R (R (R Z2718 u100 100) u120 120) u124 124)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,Z5351,Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R Z6333 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2750 117),Z7221,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4548 u126 126),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1300,Z5590,Z1300,Z1300⟩,⟨(R u121 Z2112 121),Z6634,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3000 57),(R Z7472 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z485 78),(R (R Z4958 u15 15) u79 79),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1453,(R Z5776 u124 124),Z1453,Z1453⟩,⟨Z2295,Z6837,Z2295,Z2295⟩,⟨Z3376,Z7835,Z3376,Z3376⟩⟩,⟨⟨Z859,(R (R (R (R Z5054 u15 15) u79 79) u124 124) u126 126),Z859,Z859⟩,⟨(R u64 Z1624 64),(R Z6042 u80 80),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7056,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3882,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,(R Z5406 u126 126),Z1125,Z1125⟩,⟨Z1968,Z6410,Z1968,Z1968⟩,⟨(R (R Z2805 u120 120) u126 126),Z7272,(R (R Z2805 u120 120) u126 126),(R (R Z2805 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4706,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1338,(R Z5640 u124 124),Z1338,Z1338⟩,⟨Z2159,Z6713,Z2159,Z2159⟩,⟨Z3072,Z7544,Z3072,Z3072⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4979 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1502,(R (R Z5812 u120 120) u126 126),Z1502,Z1502⟩,⟨Z2356,Z6899,Z2356,Z2356⟩,Z3425⟩,⟨⟨Z914,Z5117,Z914,Z914⟩,⟨Z1706,Z6114,Z1706,Z1706⟩,⟨Z2623,Z7089,Z2623,Z2623⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R Z4113 u15 15) u79 79) u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1197,Z5442,Z1197,Z1197⟩,⟨Z2004,Z6473,Z2004,Z2004⟩,⟨Z2882,(R Z7405 u80 80),Z2882,Z2882⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4916 u15 15) u79 79),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1378,(R Z5677 u124 124),Z1378,Z1378⟩,⟨Z2188,(R Z6749 u80 80),Z2188,Z2188⟩,⟨Z3256,Z7637,Z3256,Z3256⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z5002 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1538 78),(R Z5861 u124 124),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2413,(R Z6940 u80 80),Z2413,Z2413⟩,Z3500⟩,⟨⟨(R u4 Z973 4),(R Z5183 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1770,Z6185,Z1770,Z1770⟩,⟨Z2677,Z7119,Z2677,Z2677⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4272,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,(R Z5540 u126 126),Z1235,Z1235⟩,⟨Z2033,Z6542,Z2033,Z2033⟩,⟨(R u121 Z2945 121),(R Z7432 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1419,(R Z5728 u120 120),Z1419,Z1419⟩,⟨Z2236,(R Z6791 u80 80),Z2236,Z2236⟩,⟨(R u64 Z3282 64),Z7691,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5030 u15 15) u79 79),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R (R Z1603 u79 79) u87 87),(R Z5970 u80 80),(R (R Z1603 u79 79) u87 87),(R (R Z1603 u79 79) u87 87)⟩,⟨(R u112 Z2481 112),Z6995,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3568⟩,⟨⟨(R u68 Z1012 68),(R (R Z5281 u87 87) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),Z6254,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2725 53),Z7182,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3801,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u53 Z1027 53),(R (R (R Z5310 u87 87) u124 124) u126 126),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1874 53),(R Z6294 u80 80),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),(R Z7196 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4368,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u121 Z1268 121),(R Z5573 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2052 u48 48),Z6562,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2950 57),(R Z7442 u80 80),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4942 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1425,(R (R Z5748 u120 120) u126 126),Z1425,Z1425⟩,⟨Z2241,Z6813,Z2241,Z2241⟩,⟨Z3337,Z7721,Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5042 u15 15) u79 79),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u64 Z1613 64),Z5990,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z7023,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1103,Z5376,Z1103,Z1103⟩,⟨Z1937,Z6354,Z1937,Z1937⟩,⟨(R u53 Z2755 53),Z7234,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4608 u120 120),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1313,(R Z5606 u126 126),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z6654,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3014 57),(R Z7484 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4964 u15 15) u79 79) u126 126),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1473,(R (R Z5784 u120 120) u126 126),Z1473,Z1473⟩,⟨Z2321,Z6864,Z2321,Z2321⟩,Z3385⟩,⟨⟨Z888,(R Z5072 u87 87),Z888,Z888⟩,⟨Z1637,Z6062,Z1637,Z1637⟩,⟨Z2598,(R Z7071 u80 80),Z2598,Z2598⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4068 u15 15) u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1135,(R (R Z5412 u120 120) u124 124),Z1135,Z1135⟩,⟨Z1974,Z6430,Z1974,Z1974⟩,⟨(R u53 Z2818 53),(R Z7305 u80 80),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4730 u126 126),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1347,Z5646,Z1347,Z1347⟩,⟨Z2174,Z6725,Z2174,Z2174⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7576,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4986 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1511,(R (R Z5832 u120 120) u124 124),Z1511,Z1511⟩,⟨(R u112 Z2376 112),Z6906,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3469⟩,⟨⟨Z938,Z5126,Z938,Z938⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨Z2658,Z7105,Z2658,Z2658⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4135,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1205,Z5472,Z1205,Z1205⟩,⟨Z2013,Z6486,Z2013,Z2013⟩,⟨(R u121 Z2932 121),(R Z7417 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z5694 u120 120),Z1391,Z1391⟩,⟨Z2204,Z6759,Z2204,Z2204⟩,⟨(R Z3261 u128 128),Z7661,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z5012 u15 15) u79 79),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1558,(R (R Z5866 u124 124) u126 126),Z1558,Z1558⟩,⟨(R u112 Z2428 112),Z6957,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3528⟩,⟨⟨(R u4 Z984 4),(R Z5191 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1813 u100 100),Z6210,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2690,Z7139,Z2690,Z2690⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1058 117),Z5327,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1903 117),(R Z6306 u80 80),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2741 117),Z7204,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z225,Z4420,Z225,Z225⟩,⟨(R u121 Z1276 121),(R Z5579 u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2065 112),Z6602,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z2954 57),(R Z7455 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4948 u15 15) u79 79) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1442 u124 124),Z5762,(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨Z2266,Z6825,Z2266,Z2266⟩,⟨Z3353,Z7757,Z3353,Z3353⟩⟩,⟨⟨Z811,(R (R Z5046 u15 15) u79 79),Z811,Z811⟩,⟨Z1617,Z6010,Z1617,Z1617⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7038 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3873,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,(R Z5388 u126 126),Z1114,Z1114⟩,⟨Z1948,Z6370,Z1948,Z1948⟩,⟨(R u53 Z2759 53),Z7244,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z281,Z4674,Z281,Z281⟩,⟨Z1322,(R Z5615 u126 126),Z1322,Z1322⟩,⟨Z2131,Z6673,Z2131,Z2131⟩,⟨(R u121 Z3038 121),Z7506,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z543,(R (R Z4970 u15 15) u79 79),Z543,Z543⟩,⟨Z1495,(R Z5788 u126 126),Z1495,Z1495⟩,⟨Z2344,Z6879,Z2344,Z2344⟩,Z3413⟩,⟨⟨Z895,(R Z5086 u126 126),Z895,Z895⟩,⟨(R (R Z1657 u80 80) u128 128),Z6082,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2606,(R Z7078 u80 80),Z2606,Z2606⟩,Z3671⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4092 u15 15) u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1151,(R Z5417 u126 126),Z1151,Z1151⟩,⟨Z1982,Z6450,Z1982,Z1982⟩,⟨(R u117 Z2843 117),Z7341,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4906 u15 15) u79 79),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1364,(R Z5651 u124 124),Z1364,Z1364⟩,⟨Z2178,(R Z6733 u80 80),Z2178,Z2178⟩,⟨(R u64 Z3172 64),Z7599,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4990 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1527,(R Z5853 u120 120),Z1527,Z1527⟩,⟨(R u78 Z2383 78),Z6920,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3473⟩,⟨⟨Z958,(R Z5155 u126 126),Z958,Z958⟩,⟨Z1746,Z6150,Z1746,Z1746⟩,⟨Z2665,Z7110,Z2665,Z2665⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4192 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1222,(R (R Z5504 u120 120) u126 126),Z1222,Z1222⟩,⟨Z2024,Z6498,Z2024,Z2024⟩,⟨(R u121 Z2937 121),(R Z7425 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4927 u15 15) u79 79) u87 87),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1395,(R Z5699 u124 124),Z1395,Z1395⟩,⟨Z2215,(R Z6781 u80 80),Z2215,Z2215⟩,⟨(R u64 Z3268 64),Z7671,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5018 u15 15) u79 79) u124 124),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1571,(R (R Z5871 u120 120) u126 126),Z1571,Z1571⟩,⟨(R u112 Z2433 112),Z6974,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3539⟩,⟨⟨(R u4 Z990 4),(R (R Z5243 u87 87) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1817,Z6226,Z1817,Z1817⟩,⟨(R (R Z2715 u100 100) u120 120),Z7156,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1070 u87 87),Z5342,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u117 Z1911 117),(R Z6322 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2747 117),Z7211,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z251,Z4472,Z251,Z251⟩,⟨Z1282,(R Z5585 u124 124),Z1282,Z1282⟩,⟨(R u57 Z2086 57),Z6618,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2981 121),(R Z7466 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4953 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1446 u124 124),(R Z5766 u126 126),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2272,Z6833,Z2272,Z2272⟩,⟨Z3372,Z7806,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R (R Z5051 u15 15) u79 79) u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u64 Z1621 64),Z6030,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7047,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1119,Z5403,Z1119,Z1119⟩,⟨Z1962,Z6394,Z1962,Z1962⟩,⟨(R u117 Z2785 117),Z7259,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4684 u124 124),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1335,(R Z5630 u126 126),Z1335,Z1335⟩,⟨Z2151,Z6690,Z2151,Z2151⟩,⟨(R u64 Z3069 64),Z7525,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4976 u15 15) u79 79) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,(R Z5804 u124 124),Z1499,Z1499⟩,⟨Z2348,Z6895,Z2348,Z2348⟩,Z3420⟩,⟨⟨Z908,(R Z5113 u126 126),Z908,Z908⟩,⟨(R u65 Z1692 65),Z6102,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2610,Z7084,Z2610,Z2610⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4109 u15 15) u79 79) u124 124),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1186,Z5435,Z1186,Z1186⟩,⟨Z1998,Z6462,Z1998,Z1998⟩,⟨(R u64 Z2877 64),(R Z7399 u80 80),(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4911 u15 15) u79 79),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1374,(R Z5668 u120 120),Z1374,Z1374⟩,⟨Z2185,Z6742,Z2185,Z2185⟩,⟨Z3211,Z7633,Z3211,Z3211⟩⟩,⟨⟨Z599,(R (R (R Z4998 u15 15) u79 79) u120 120),Z599,Z599⟩,⟨(R u78 Z1532 78),(R (R Z5858 u120 120) u126 126),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u78 Z2392 78),(R Z6934 u80 80),(R u78 Z2392 78),(R u78 Z2392 78)⟩,Z3493⟩,⟨⟨(R Z968 u87 87),(R Z5179 u120 120),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R Z1762 u100 100),(R Z6174 u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2671,Z7114,Z2671,Z2671⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4244 u87 87) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5518 u124 124),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨Z2028,Z6518,Z2028,Z2028⟩,⟨(R u121 Z2942 121),(R Z7429 u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4933 u15 15) u79 79) u87 87) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1407,(R (R Z5705 u124 124) u126 126),Z1407,Z1407⟩,⟨Z2225,(R Z6787 u80 80),Z2225,Z2225⟩,⟨(R u64 Z3275 64),Z7683,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u78 Z697 78),(R (R (R Z5025 u15 15) u79 79) u120 120),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1592,Z5958,Z1592,Z1592⟩,⟨Z2441,Z6986,Z2441,Z2441⟩,Z3548⟩,⟨⟨(R u68 Z1006 68),(R (R Z5255 u87 87) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1828 4),Z6245,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2722 53),Z7170,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1090,(R Z5360 u124 124),Z1090,Z1090⟩,⟨Z1919,(R Z6334 u80 80),Z1919,Z1919⟩,⟨(R u117 Z2751 117),Z7227,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4556,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1302,(R Z5594 u120 120),Z1302,Z1302⟩,⟨(R u121 Z2115 121),Z6638,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3001 57),(R Z7475 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z490,(R (R Z4960 u15 15) u79 79),Z490,Z490⟩,⟨Z1455,(R Z5779 u120 120),Z1455,Z1455⟩,⟨Z2299,Z6842,Z2299,Z2299⟩,⟨Z3378,Z7838,Z3378,Z3378⟩⟩,⟨⟨Z864,(R (R (R Z5055 u15 15) u79 79) u124 124),Z864,Z864⟩,⟨(R u64 Z1625 64),Z6046,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2560,Z7062,Z2560,Z2560⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3891,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,(R Z5408 u120 120),Z1126,Z1126⟩,⟨Z1969,Z6414,Z1969,Z1969⟩,⟨Z2806,Z7276,Z2806,Z2806⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4708,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1339,Z5642,Z1339,Z1339⟩,⟨Z2163,(R Z6716 u80 80),Z2163,Z2163⟩,⟨Z3076,Z7548,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4980 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1504,(R Z5824 u120 120),Z1504,Z1504⟩,⟨Z2365,(R Z6902 u80 80),Z2365,Z2365⟩,Z3427⟩,⟨⟨Z915,Z5118,Z915,Z915⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2634,Z7093,Z2634,Z2634⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4114 u15 15) u79 79) u126 126),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1198,(R Z5451 u124 124),Z1198,Z1198⟩,⟨Z2005,Z6474,Z2005,Z2005⟩,⟨(R u57 Z2916 57),(R Z7406 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1384,Z5681,Z1384,Z1384⟩,⟨Z2189,Z6750,Z2189,Z2189⟩,⟨Z3257,Z7641,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5006 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1540 78),(R Z5862 u126 126),(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2415,(R Z6941 u80 80),Z2415,Z2415⟩,Z3501⟩,⟨⟨(R u4 Z976 4),Z5186,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1782,Z6186,Z1782,Z1782⟩,⟨Z2678,Z7122,Z2678,Z2678⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4304 u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),(R Z5547 u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2036,Z6546,Z2036,Z2036⟩,⟨Z2946,(R Z7434 u80 80),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4937 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1420,(R Z5729 u124 124),Z1420,Z1420⟩,⟨Z2237,Z6798,Z2237,Z2237⟩,⟨(R u64 (R Z3287 u48 48) 64),Z7695,(R u64 (R Z3287 u48 48) 64),(R u64 (R Z3287 u48 48) 64)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R (R Z5031 u15 15) u79 79),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R (R Z1604 u79 79) u87 87),Z5974,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨(R u112 Z2482 112),Z7003,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3570⟩,⟨⟨(R u68 Z1013 68),(R (R Z5288 u87 87) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1836 4),Z6262,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z7188 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25945 ok25945)
